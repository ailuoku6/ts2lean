import { validText } from '../core/text.js'
import type { ir } from '@scriptc/compiler'
import { flag, num, type Term, type Span, type Sort } from '../core/program.js'

export interface ScalarBody {
  fn: ir.IrFunction
  unions?: ir.IrUnionDef[]
  records?: ir.IrRecordShape[]
  site: (loc: ir.SrcLoc) => Span
}

// Describe the same Core input layout in an isolated translation unit.
// Source aliases are project-local and cannot be pasted into another module.
export function parameterType(sort: Sort): string | undefined {
  if (typeof sort === 'string') {
    switch (sort) {
      case 'Int':
        return 'bigint'
      case 'Number':
        return 'number'
      case 'Bool':
        return 'boolean'
      case 'Text':
        return 'string'
      default:
        return
    }
  }
  if (!('fields' in sort) || sort.tuple || sort.optional || sort.variants || sort.settlement) return
  if (sort.nullable) {
    const value = parameterType(sort.fields[1][1])
    if (value)
      return [
        value,
        ...sort.nullable.filter((t) => t !== 0).map((t) => (t === 1 ? 'null' : 'undefined')),
      ].join('|')
    return
  }
  const fields: string[] = []
  for (const [name, t] of sort.fields) {
    const type = typeof t === 'string' && parameterType(t)
    if (!type) return
    fields.push(JSON.stringify(name) + ':' + type)
  }
  return '{' + fields.join(',') + '}'
}

// scriptc's runtime library represents bigint operators as calls. Never give
// an unknown runtime operation the semantics of an uninterpreted pure value.
const integers = new Map([
  ['bigint.add', '+'],
  ['bigint.sub', '-'],
  ['bigint.mul', '*'],
  ['bigint.div', '/'],
  ['bigint.mod', '%'],
  ['bigint.eq', '==='],
])
const relations = ['<', '<=', '>', '>=']

function exactNumber(value: number): Term | undefined {
  let scale = 0
  while (scale < 52 && !Number.isInteger(value * 2 ** scale)) scale++
  const numerator = value * 2 ** scale
  if (Number.isSafeInteger(numerator))
    return { kind: 'literal', sort: 'Number', text: String(numerator), scale: scale || undefined }
}

// Only validated, closed scalar regions enter here. The environment maps
// scriptc local IDs to immutable Core values. An assignment creates a new
// strict binding even if the source value is subsequently overwritten.
export function scalarBody(
  { fn, site, unions, records }: ScalarBody,
  params: Term[],
  fresh: () => string,
  reject: (message: string, at: Span, limit?: boolean) => never,
  linearInputs = false,
): Term {
  type Env = Map<string, Term>
  const fail = (loc: ir.SrcLoc, why: string, limit = false): never => reject(why, site(loc), limit)
  const sort = (t: ir.IrType, loc: ir.SrcLoc): Sort => {
    switch (t.kind) {
      case 'bigint':
        return 'Int'
      case 'f64':
        return 'Number'
      case 'string':
        return 'Text'
      case 'bool':
        return 'Bool'
      default:
        return fail(loc, 'Unsupported scriptc scalar type ' + t.kind)
    }
  }
  function parameter(type: ir.IrType, expected: Sort): boolean {
    if (type.kind === 'union') {
      const arms = unions?.find((u) => u.id === type.unionId)?.arms
      if (
        !arms ||
        arms.filter((a) => a.kind !== 'nullT' && a.kind !== 'undefinedT').length !== 1 ||
        typeof expected === 'string' ||
        !('fields' in expected) ||
        !expected.nullable
      )
        return false
      // scriptc sorts arms by type, Core assigns fixed tags to null and undefined.
      const tags = arms.map((a) => (a.kind === 'nullT' ? 1 : a.kind === 'undefinedT' ? 2 : 0)).sort()
      return (
        tags.join() === expected.nullable.join() &&
        parameter(arms.find((a) => a.kind !== 'nullT' && a.kind !== 'undefinedT')!, expected.fields[1][1])
      )
    }
    if (type.kind === 'record') {
      const shape = records?.find((r) => r.id === type.shapeId)
      if (
        !shape ||
        typeof expected === 'string' ||
        !('fields' in expected) ||
        expected.nullable ||
        shape.fields.length !== expected.fields.length
      )
        return false
      return expected.fields.every(([name, t]) =>
        shape.fields.some((f) => f.name === name && !f.optional && sort(f.type, fn.loc) === t),
      )
    }
    return sort(type, fn.loc) === expected
  }
  let budget = 4096
  let reads = 0
  const take = (loc: ir.SrcLoc) => {
    if (--budget < 0) fail(loc, 'scriptc region expansion limit', true)
  }
  const initial: Env = new Map()
  if (fn.params.length !== params.length || fn.captures?.length) fail(fn.loc, 'Invalid scriptc signature')
  for (const [i, p] of fn.params.entries()) {
    if (!parameter(p.type, params[i].sort) || initial.has(p.localId))
      fail(fn.loc, 'Inconsistent scriptc parameter')
    initial.set(p.localId, params[i])
  }
  const binary = (op: string, a: Term, b: Term, loc: ir.SrcLoc): Term => {
    const arithmetic = ['+', '-', '*', '/', '%'].includes(op)
    if (
      a.sort !== b.sort ||
      !(['===', '!=='].includes(op) || (num(a.sort) && (arithmetic || relations.includes(op))))
    )
      fail(loc, 'Unsupported scriptc operation ' + op)
    return { kind: 'binary', op, a, b, sort: arithmetic ? a.sort : 'Bool', site: site(loc) }
  }
  const zero = (sort: Sort): Term => ({ kind: 'literal', text: sort === 'Text' ? '' : '0', sort })
  const truth = (v: Term, loc: ir.SrcLoc) => {
    if (v.sort === 'Bool') return v
    if (!num(v.sort) && v.sort !== 'Text') return fail(loc, 'Unsupported scriptc truth test')
    return binary('!==', v, zero(v.sort), loc)
  }
  const branch = (test: Term, yes: Term, no: Term, loc: ir.SrcLoc, split?: true): Term => {
    if (test.sort !== 'Bool' || yes.sort !== no.sort) fail(loc, 'Inconsistent scriptc branch')
    return { kind: 'if', test, yes, no, sort: yes.sort, site: site(loc), split }
  }
  function bind(arg: Term, next: (v: Term) => Term): Term {
    const name = fresh()
    const body = next({ kind: 'variable', text: name, sort: arg.sort })
    return { kind: 'let', name, arg, body, sort: body.sort }
  }
  function expr(x: ir.IrExpr, env: Env): Term {
    take(x.loc)
    const result = value(x, env)
    if (!parameter(x.type, result.sort)) fail(x.loc, 'Inconsistent scriptc result type')
    if (linearInputs && x.kind === 'varRef') return result
    return { ...result, site: site(x.loc) }
  }
  function value(x: ir.IrExpr, env: Env): Term {
    const go = (e: ir.IrExpr) => expr(e, env)
    const loc = x.loc
    if (
      linearInputs &&
      ![
        'varRef',
        'numLit',
        'strLit',
        'strEq',
        'boolLit',
        'ternary',
        'logical',
        'toBool',
        'bin',
        'unary',
        'libCall',
      ].includes(x.kind)
    )
      return fail(loc, 'Nonlinear scriptc expression')
    switch (x.kind) {
      case 'varRef':
        if (linearInputs && fn.params[reads++]?.localId !== x.localId)
          return fail(loc, 'Reordered scriptc input')
        return env.get(x.localId) ?? fail(loc, 'Unbound scriptc local')
      case 'numLit':
        return exactNumber(x.value) ?? fail(loc, 'Number literal outside exact model')
      case 'strLit':
        if (!validText(x.value))
          return fail(loc, 'Expected an unambiguous UTF-16 literal of at most 256 units')
        return { kind: 'literal', sort: 'Text', text: x.value }
      case 'strEq':
        return binary(x.negated ? '!==' : '===', go(x.left), go(x.right), loc)
      case 'recordGet': {
        const a = go(x.obj)
        if (
          typeof a.sort === 'string' ||
          !('fields' in a.sort) ||
          a.sort.nullable ||
          x.obj.type.kind !== 'record' ||
          x.obj.type.shapeId !== x.shapeId
        )
          return fail(loc, 'Invalid scriptc record')
        const i = a.sort.fields.findIndex(([name]) => name === x.field)
        if (i < 0) return fail(loc, 'Invalid scriptc field')
        return { kind: 'field', a, i, sort: a.sort.fields[i][1] }
      }
      case 'boolLit':
        return flag(x.value)
      case 'bin': {
        const { left, right, op } = x
        // A bigint comparison is cmp(a,b) OP 0, not an f64 computation.
        if (
          left.kind === 'libCall' &&
          left.fn === 'bigint.cmp' &&
          left.args.length === 2 &&
          right.kind === 'numLit' &&
          right.value === 0 &&
          relations.includes(op)
        )
          return binary(op, go(left.args[0]), go(left.args[1]), loc)
        return binary(op, go(left), go(right), loc)
      }
      case 'toBool':
        return truth(go(x.operand), loc)
      case 'unary': {
        const a = go(x.operand)
        if (x.op === '-') return binary('-', zero(a.sort), a, loc)
        if (x.op !== '!') return fail(loc, 'Unsupported scriptc unary ' + x.op)
        if (a.kind === 'binary' && a.op === '===') return { ...a, op: '!==' }
        return branch(truth(a, loc), flag(false), flag(true), loc)
      }
      case 'libCall': {
        const [a, b] = x.args
        if (x.fn === 'bigint.parse' && a?.kind === 'strLit' && x.args.length === 1) {
          if (a.value.length >= 1023) fail(loc, 'Integer literal too large', true)
          if (!/^(?:[0-9]+|0[xX][a-fA-F0-9]+|0[bB][01]+|0[oO][0-7]+)$/.test(a.value))
            return fail(loc, 'Invalid bigint literal')
          return { kind: 'literal', sort: 'Int', text: BigInt(a.value).toString() }
        }
        if (x.fn === 'bigint.neg' && x.args.length === 1) return binary('-', zero('Int'), go(a), loc)
        if (x.fn === 'bigint.truthy' && x.args.length === 1) return truth(go(a), loc)
        const op = integers.get(x.fn)
        if (op && x.args.length === 2) return binary(op, go(a), go(b), loc)
        return fail(loc, 'Unsupported scriptc runtime call ' + x.fn)
      }
      case 'nullish': {
        const chain = x.left.kind === 'optChain' ? x.left : undefined
        const receiver = chain?.receiver ?? x.left
        if (receiver.kind !== 'varRef') return fail(loc, 'Expected nullable input')
        const base = env.get(receiver.localId)
        const s = base?.sort
        if (!base || typeof s !== 'object' || !('fields' in s) || !s.nullable)
          return fail(loc, 'Missing nullable layout')
        const tag: Term = { kind: 'field', a: base, i: 0, sort: 'Int' }
        let payload: Term = { kind: 'field', a: base, i: 1, sort: s.fields[1][1] }
        if (chain) {
          const wrap = chain.body
          if (
            wrap.kind !== 'unionWrap' ||
            wrap.value.kind !== 'recordGet' ||
            wrap.value.obj.kind !== 'chainRecv' ||
            wrap.value.obj.id !== chain.id ||
            typeof payload.sort !== 'object' ||
            !('fields' in payload.sort)
          )
            return fail(loc, 'Unsupported scriptc optional chain')
          const get = wrap.value
          const i = payload.sort.fields.findIndex(([name]) => name === get.field)
          if (i < 0 || payload.sort.fields[i][1] !== sort(get.type, get.loc))
            return fail(loc, 'Invalid scriptc field projection')
          payload = { kind: 'field', a: payload, i, sort: payload.sort.fields[i][1], site: site(get.loc) }
        }
        return branch(binary('===', tag, zero('Int'), loc), payload, go(x.right), loc)
      }
      case 'ternary':
        return branch(go(x.cond), go(x.then), go(x.else_), loc)
      case 'logical': {
        const a = go(x.left)
        if (a.sort !== 'Bool')
          return bind(a, (v) =>
            x.op === '&&'
              ? branch(truth(v, loc), go(x.right), v, loc)
              : branch(truth(v, loc), v, go(x.right), loc),
          )
        if (x.op === '||') return branch(a, flag(true), go(x.right), loc)
        const result = branch(a, go(x.right), flag(false), loc)
        if (result.kind === 'if') result.conjunction = true
        return result
      }
      default:
        return fail(loc, 'Unsupported scriptc expression ' + x.kind)
    }
  }

  type Next = (env: Env) => Term
  function block(stmts: ir.IrStmt[], env: Env, next: Next, depth: number, stop?: Next): Term {
    if (depth > 256) return fail(fn.loc, 'scriptc block expansion limit', true)
    const [s, ...rest] = stmts
    if (!s) return next(env)
    take(s.loc)
    const resume: Next = (scope) => block(rest, scope, next, depth + 1, stop)
    const write = (id: string, v: Term, scope: Env, after: Next) =>
      bind(v, (ref) => after(new Map(scope).set(id, ref)))
    function evaluate(x: ir.IrExpr, after: (v: Term, state: Env) => Term): Term {
      if (x.kind === 'seqExpr' && !x.diverges && !x.generatorDelegate)
        return block(x.stmts, env, (scope) => after(expr(x.result, scope), scope), depth + 1)
      if (x.kind === 'incDec') {
        const old = env.get(x.localId)
        if (!old || old.sort !== 'Number') return fail(x.loc, 'Invalid scriptc update')
        const updated = binary(x.op, old, { kind: 'literal', text: '1', sort: 'Number' }, x.loc)
        return write(x.localId, updated, env, (scope) => after(x.prefix ? scope.get(x.localId)! : old, scope))
      }
      return after(expr(x, env), env)
    }
    switch (s.kind) {
      case 'return':
        if (!s.value || s.awaited) return fail(s.loc, 'Expected a synchronous scalar result')
        return evaluate(s.value, (v) => v)
      case 'varDecl':
      case 'assign': {
        const v = s.kind === 'assign' ? s.value : s.init
        if (!v || env.has(s.localId) !== (s.kind === 'assign')) return fail(s.loc, 'Invalid scriptc binding')
        return evaluate(v, (arg, scope) => write(s.localId, arg, scope, resume))
      }
      case 'exprStmt':
        return evaluate(s.expr, (v, scope) => bind(v, () => resume(scope)))
      case 'break':
        return stop && !s.label ? stop(env) : fail(s.loc, 'Unbound scriptc break')
      case 'switch': {
        return bind(expr(s.disc, env), (disc) => {
          const path = (index: number) =>
            index < 0
              ? resume(env)
              : block(
                  s.cases.slice(index).flatMap((c) => c.body),
                  env,
                  resume,
                  depth + 1,
                  resume,
                )
          const select = (i: number): Term => {
            if (i >= s.cases.length) return path(s.cases.findIndex((c) => !c.test))
            const test = s.cases[i].test
            if (!test) return select(i + 1)
            return branch(
              binary('===', disc, expr(test, env), test.loc),
              path(i),
              select(i + 1),
              test.loc,
              true,
            )
          }
          return select(0)
        })
      }
      case 'block':
        return block(s.body, env, resume, depth + 1, stop)
      case 'if':
        return branch(
          expr(s.cond, env),
          block(s.then, env, resume, depth + 1, stop),
          block(s.else_ ?? [], env, resume, depth + 1, stop),
          s.loc,
          true,
        )
      default:
        return fail(s.loc, 'Unsupported scriptc statement ' + s.kind)
    }
  }
  if (linearInputs && (fn.body.length !== 1 || fn.body[0].kind !== 'return'))
    fail(fn.loc, 'Expected one scriptc expression')
  const result = block(fn.body, initial, () => fail(fn.loc, 'Missing scriptc return'), 0)
  if (linearInputs && reads !== params.length) fail(fn.loc, 'Dropped scriptc input')
  if (result.sort !== sort(fn.returnType, fn.loc)) fail(fn.loc, 'Inconsistent scriptc return type')
  return result
}

// A store has already evaluated its receiver. Reduce only compiler-created
// copies in an isolated update, requiring exactly one numeric operation.
// This retains the register expression shape used by induction and TsCert.
export function updateValue(
  body: ScalarBody,
  old: Term,
  rhs: Term | undefined,
  reject: (message: string, at: Span) => never,
): Term {
  let serial = 0
  const ref = (text: string): Term => ({ kind: 'variable', sort: old.sort, text })
  const args = rhs ? [ref('old'), ref('rhs')] : [ref('old')]
  let value = scalarBody(body, args, () => 'temp' + serial++, reject)
  const aliases = new Map<string, Term>()
  const resolve = (x: Term) => (x.kind === 'variable' ? (aliases.get(x.text) ?? x) : x)
  const fail = () => reject('Invalid scriptc update', body.site(body.fn.loc))
  let operation: Extract<Term, { kind: 'binary' }> | undefined
  while (value.kind === 'let') {
    const { name, arg } = value
    if (arg.kind === 'binary') {
      if (operation) return fail()
      operation = arg
    } else if (arg.kind !== 'variable') return fail()
    aliases.set(name, resolve(arg))
    value = value.body
  }
  if (!operation || resolve(value) !== operation || !num(operation.sort) || operation.sort !== old.sort)
    return fail()
  const a = resolve(operation.a),
    b = resolve(operation.b)
  if (a.kind !== 'variable' || a.text !== 'old') return fail()
  if (
    rhs
      ? b.kind !== 'variable' || b.text !== 'rhs' || rhs.sort !== old.sort
      : b.kind !== 'literal' || b.text !== '1'
  )
    return fail()
  return { ...operation, a: old, b: rhs ?? b }
}
