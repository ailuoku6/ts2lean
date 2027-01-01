import { layouts } from './layout.js'
import {
  bindOnce,
  missingValue,
  equal,
  integer,
  nullable,
  semantics,
  unpack,
  math,
  requirePresent,
  optionalAccess,
} from './semantics.js'
import { bounded, dispatch, protect, complete, type Handlers, type Jumps } from './control.js'
import { validText } from '../src/protocol/text.js'
import type { ir } from '@scriptc/compiler'
import { flag, num, same, type Term, type Span, type Sort } from '../src/protocol/program.js'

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
  if ('list' in sort) {
    const item = parameterType(sort.list)
    return item && 'Array<' + item + '>'
  }
  if (!('fields' in sort) || sort.tuple || sort.variants || sort.settlement) return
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
    const type = parameterType(t)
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
  options: {
    unroll?: number
    safety?: boolean
    imports?: ((args: Term[], site: Span) => Term)[]
  } = {},
): Term {
  type Env = Map<string, Term>
  const fail = (loc: ir.SrcLoc, why: string, limit = false): never => reject(why, site(loc), limit)
  const { sort, tag, matches, empty, wrap } = layouts(records ?? [], unions ?? [], fail)
  const imports = new Map<string, (args: Term[], site: Span) => Term>()
  const chains = new Map<string, Term>()
  let budget = 4096
  let reads = 0
  const take = (loc: ir.SrcLoc) => {
    if (--budget < 0) fail(loc, 'scriptc region expansion limit', true)
  }
  const initial: Env = new Map()
  if (fn.params.length !== params.length + (options.imports?.length ?? 0) || fn.captures?.length)
    fail(fn.loc, 'Invalid scriptc signature')
  for (const [i, p] of fn.params.entries()) {
    if (initial.has(p.localId) || imports.has(p.localId)) fail(fn.loc, 'Duplicate scriptc input')
    if (i >= params.length) {
      if (p.type.kind !== 'func' || p.type.rest || p.type.argumentsAll || p.type.argumentsPresence)
        return fail(fn.loc, 'Invalid scriptc function import')
      imports.set(p.localId, options.imports![i - params.length])
      continue
    }
    if (!matches(p.type, params[i].sort, fn.loc)) fail(fn.loc, 'Inconsistent scriptc parameter')
    initial.set(p.localId, params[i])
  }
  const binary = (op: string, a: Term, b: Term, loc: ir.SrcLoc): Term => {
    const arithmetic = ['+', '-', '*', '/', '%'].includes(op)
    if (
      typeof a.sort !== 'string' ||
      a.sort !== b.sort ||
      !(['===', '!=='].includes(op) || (num(a.sort) && (arithmetic || relations.includes(op))))
    )
      fail(loc, 'Unsupported scriptc operation ' + op)
    return { kind: 'binary', op, a, b, sort: arithmetic ? a.sort : 'Bool', site: site(loc) }
  }
  const zero = (sort: Sort): Term => ({ kind: 'literal', text: sort === 'Text' ? '' : '0', sort })
  const branch = (test: Term, yes: Term, no: Term, loc: ir.SrcLoc, split?: true): Term => {
    if (test.sort !== 'Bool' || !same(yes.sort, no.sort)) fail(loc, 'Inconsistent scriptc branch')
    return { kind: 'if', test, yes, no, sort: yes.sort, site: site(loc), split }
  }
  const bind = bindOnce(fresh)
  const model = (loc: ir.SrcLoc) =>
    semantics(
      bind,
      (test, yes, no) => branch(test, yes, no, loc),
      (why) => fail(loc, why),
    )
  function expr(x: ir.IrExpr, env: Env): Term {
    take(x.loc)
    const result = value(x, env)
    if (!matches(x.type, result.sort, x.loc)) fail(x.loc, 'Inconsistent scriptc result type')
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
      case 'seqExpr': {
        // A folded typeof still carries the evaluation of its operand.
        // Only discard results here. A nested write needs a threaded store.
        if (x.diverges || x.generatorDelegate) return fail(loc, 'Unsupported scriptc sequence')
        const effects = x.stmts.map((s) =>
          s.kind === 'exprStmt' ? go(s.expr) : fail(s.loc, 'Nested scriptc write'),
        )
        return effects.reduceRight((body, arg) => bind(arg, () => body), go(x.result))
      }
      case 'recordLit': {
        const layout = sort(x.type, loc)
        if (
          x.nullProto ||
          x.fields.some((f) => f.overflow) ||
          x.type.kind !== 'record' ||
          typeof layout === 'string' ||
          !('fields' in layout) ||
          layout.fields.length !== x.fields.length
        )
          return fail(loc, 'Invalid scriptc record construction')
        // Preserve initializer order. Shape IDs may be shared by records
        // whose fields occur in different source orders.
        const fields: [string, Sort][] = []
        const values = x.fields.map(({ name, value }) => {
          const v = go(value)
          if (
            name === '__proto__' ||
            fields.some(([k]) => k === name) ||
            !layout.fields.some(([k, t]) => k === name && same(t, v.sort))
          )
            return fail(loc, 'Invalid scriptc initializer')
          fields.push([name, v.sort])
          return v
        })
        return { kind: 'record', sort: { fields }, values }
      }
      case 'callValue': {
        const apply = x.callee.kind === 'varRef' && imports.get(x.callee.localId)
        if (
          !apply ||
          x.receiver ||
          x.untyped ||
          x.callee.type.kind !== 'func' ||
          x.callee.type.params.length !== x.args.length
        )
          return fail(loc, 'Unbound scriptc call')
        const sig = x.callee.type
        const args = x.args.map(go)
        if (!args.every((v, i) => matches(sig.params[i], v.sort, loc)))
          return fail(loc, 'Invalid scriptc call arguments')
        const result = apply(args, site(loc))
        if (!matches(sig.ret, result.sort, loc)) return fail(loc, 'Invalid scriptc call result')
        return result
      }
      case 'strIntrinsic':
      case 'arrIntrinsic': {
        if (x.method !== 'length' || x.args.length)
          return fail(loc, 'Unsupported scriptc intrinsic ' + x.method)
        const a = go(x.receiver)
        if (x.kind === 'strIntrinsic' ? a.sort !== 'Text' : !(typeof a.sort === 'object' && 'list' in a.sort))
          return fail(loc, 'Expected text or array')
        return { kind: 'length', a, sort: 'Number' }
      }
      case 'strConcat': {
        const a = go(x.left),
          b = go(x.right)
        if (a.sort !== 'Text' || b.sort !== 'Text' || b.kind !== 'literal')
          return fail(loc, 'Expected a fixed literal suffix')
        return { kind: 'binary', op: 'concat', a, b, sort: 'Text' }
      }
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
        return model(loc).truth(go(x.operand))
      case 'unary': {
        const a = go(x.operand)
        if (x.op === '-') return binary('-', zero(a.sort), a, loc)
        if (x.op !== '!') return fail(loc, 'Unsupported scriptc unary ' + x.op)
        if (a.kind === 'binary' && a.op === '===') return { ...a, op: '!==' }
        return branch(model(loc).truth(a), flag(false), flag(true), loc)
      }
      case 'libCall': {
        if (x.fn === 'math.abs' || x.fn === 'math.min' || x.fn === 'math.max') {
          return math(
            x.fn === 'math.abs' ? 'abs' : x.fn === 'math.min' ? 'min' : 'max',
            x.args.map(go),
            (why) => fail(loc, why),
          )
        }
        const [a, b] = x.args
        if (x.fn === 'bigint.parse' && a?.kind === 'strLit' && x.args.length === 1) {
          if (a.value.length >= 1023) fail(loc, 'Integer literal too large', true)
          if (!/^(?:[0-9]+|0[xX][a-fA-F0-9]+|0[bB][01]+|0[oO][0-7]+)$/.test(a.value))
            return fail(loc, 'Invalid bigint literal')
          return { kind: 'literal', sort: 'Int', text: BigInt(a.value).toString() }
        }
        if (x.fn === 'bigint.neg' && x.args.length === 1) return binary('-', zero('Int'), go(a), loc)
        if (x.fn === 'bigint.truthy' && x.args.length === 1) return model(loc).truth(go(a))
        const op = integers.get(x.fn)
        if (op && x.args.length === 2) return binary(op, go(a), go(b), loc)
        return fail(loc, 'Unsupported scriptc runtime call ' + x.fn)
      }
      case 'unionIsTag':
      case 'unionNarrow': {
        if (x.value.type.kind !== 'union' || x.value.type.unionId !== x.unionId)
          return fail(loc, 'Invalid scriptc tag source')
        const index = tag(x.unionId, x.tag, loc),
          value = go(x.value)
        if (x.kind === 'unionIsTag') return equal(unpack(value).tag, integer(index), x.negated)
        if (index !== 0) return fail(loc, 'Expected non-unit scriptc arm')
        return requirePresent(
          bind,
          value,
          site(loc),
          typeof unpack(value).payload.sort === 'object' ? 'NULL_DEREFERENCE' : 'NULLISH_OPERAND',
        )
      }
      case 'unionWrap': {
        if (x.type.kind !== 'union' || x.type.unionId !== x.unionId) return fail(loc, 'Invalid scriptc union')
        const index = tag(x.unionId, x.tag, loc)
        if (index && (x.value.kind !== 'unitLit' || x.value.unit !== (index === 1 ? 'null' : 'undefined')))
          return fail(loc, 'Invalid scriptc unit')
        return wrap(x.type, index, loc, index === 0 ? go(x.value) : undefined)
      }
      case 'unionEq': {
        if (
          x.sameValue ||
          x.left.type.kind !== 'union' ||
          x.right.type.kind !== 'union' ||
          x.left.type.unionId !== x.unionId ||
          x.right.type.unionId !== x.unionId
        )
          return fail(loc, 'Unsupported scriptc equality')
        return model(loc).compare(go(x.left), go(x.right), x.negated)
      }
      case 'optChain': {
        const receiver = go(x.receiver)
        if (!nullable(receiver.sort) || chains.has(x.id))
          return fail(loc, 'Invalid scriptc optional receiver')
        return optionalAccess(
          bind,
          receiver,
          (payload) => {
            chains.set(x.id, payload)
            try {
              return go(x.body)
            } finally {
              chains.delete(x.id)
            }
          },
          (result) => {
            const absent = wrap(x.type, 2, loc)
            if (!same(result, absent.sort)) return fail(loc, 'Inconsistent scriptc optional access')
            return absent
          },
        )
      }
      case 'chainRecv':
        return chains.get(x.id) ?? fail(loc, 'Unbound scriptc optional receiver')
      case 'nullish':
      case 'orDefault': {
        const a = go(x.left)
        if (!nullable(a.sort) || (x.kind === 'orDefault' && x.retag))
          return fail(loc, 'Unsupported scriptc default')
        return model(loc).coalesce(a, go(x.right), x.kind === 'orDefault')
      }
      case 'ternary':
        return branch(go(x.cond), go(x.then), go(x.else_), loc)
      case 'logical':
        return model(loc).logical(x.op, go(x.left), go(x.right))
      default:
        return fail(loc, 'Unsupported scriptc expression ' + x.kind)
    }
  }

  type Next = (env: Env) => Term
  type Control = Handlers<Env, ir.SrcLoc>
  const uncaught = (loc: ir.SrcLoc): Term => {
    const result = sort(fn.returnType, fn.loc)
    if (options.safety) return empty(result, loc)
    return {
      kind: 'assert',
      code: 'NO_NORMAL_RETURN',
      site: site(loc),
      condition: flag(false),
      body: empty(result, loc),
      sort: result,
    }
  }
  function block(
    stmts: ir.IrStmt[],
    env: Env,
    next: Next,
    depth: number,
    jumps?: Jumps<Env>,
    handlers: Control = {},
  ): Term {
    if (depth > 256) return fail(fn.loc, 'scriptc block expansion limit', true)
    const [s, ...rest] = stmts
    if (!s) return next(env)
    take(s.loc)
    const resume: Next = (scope) => block(rest, scope, next, depth + 1, jumps, handlers)
    const inner = (body: ir.IrStmt[], scope: Env, after: Next, exit = jumps, control = handlers) =>
      block(body, scope, after, depth + 1, exit, control)
    const write = (id: string, v: Term, scope: Env, after: Next) =>
      bind(v, (ref) => after(new Map(scope).set(id, ref)))
    function evaluate(x: ir.IrExpr, after: (v: Term, state: Env) => Term): Term {
      if (x.kind === 'seqExpr' && !x.diverges && !x.generatorDelegate)
        return inner(x.stmts, env, (scope) => after(expr(x.result, scope), scope))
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
        return evaluate(s.value, (v, state) => complete(v, state, s.loc, handlers, bind))
      case 'varDecl':
      case 'assign': {
        const v = s.kind === 'assign' ? s.value : s.init
        if (!v || imports.has(s.localId) || env.has(s.localId) !== (s.kind === 'assign'))
          return fail(s.loc, 'Invalid scriptc binding')
        return evaluate(v, (arg, scope) => {
          if (s.kind === 'assign' && !same(env.get(s.localId)!.sort, arg.sort))
            return fail(s.loc, 'Inconsistent scriptc assignment')
          return write(s.localId, arg, scope, resume)
        })
      }
      case 'exprStmt':
        return evaluate(s.expr, (v, scope) => bind(v, () => resume(scope)))
      case 'break':
      case 'continue': {
        const jump = s.kind === 'break' ? jumps?.stop : jumps?.next
        return jump && !s.label ? jump(env) : fail(s.loc, 'Unbound scriptc jump')
      }
      case 'throw': {
        // A boxed JS unit can be thrown even though it has no standalone
        // payload in the typed instruction set.
        const value = s.value.kind === 'dynFrom' ? s.value.value : s.value
        const thrown =
          value.kind === 'unitLit'
            ? missingValue(value.unit === 'null' ? 1 : 2, 'Int', (why) => fail(value.loc, why))
            : expr(value, env)
        return bind(thrown, (ref) => handlers.raised?.(env, ref, s.loc) ?? uncaught(s.loc))
      }
      case 'tryCatch': {
        if (s.suppressFinallyErrors || s.dropFinallyErrors || s.catchLocalId)
          return fail(s.loc, 'Unsupported scriptc handler')
        return protect(
          env,
          resume,
          handlers,
          jumps,
          uncaught,
          (state, next, exit, h) => inner(s.tryBody, state, next, exit, h),
          s.finallyBody ? (state, next) => inner(s.finallyBody!, state, next) : undefined,
          s.catchBody ? (state, next, exit, h) => inner(s.catchBody!, state, next, exit, h) : undefined,
        )
      }
      case 'while':
      case 'for': {
        if (options.unroll === undefined) return fail(s.loc, 'Use an explicit unrolling budget')
        const limit = options.unroll
        const loop = (initial: Env) =>
          bounded(
            env,
            initial,
            limit,
            site(s.loc),
            resume,
            (state) => {
              take(s.loc)
              return s.cond ? expr(s.cond, state) : flag(true)
            },
            (state, _, next, exit) => inner(s.body, state, next, exit),
            (test, yes, no) => branch(test, yes, no, s.loc),
            s.kind === 'for' && s.update ? (state, next) => inner([s.update!], state, next) : undefined,
          )
        return s.kind === 'for' && s.init ? inner([s.init], env, loop) : loop(env)
      }
      case 'switch': {
        return bind(expr(s.disc, env), (disc) => {
          return dispatch(
            s.cases,
            (c) => c.body,
            (c) => !c.test,
            env,
            resume,
            jumps,
            (body, stop, exit) => inner(body, env, stop, exit),
            (c) => (c.test ? binary('===', disc, expr(c.test, env), c.test.loc) : undefined),
            (c, test, yes, no) => branch(test, yes, no, c.test!.loc, true),
          )
        })
      }
      case 'block':
        return inner(s.body, env, resume)
      case 'if':
        return branch(
          expr(s.cond, env),
          inner(s.then, env, resume),
          inner(s.else_ ?? [], env, resume),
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
  if (!matches(fn.returnType, result.sort, fn.loc)) fail(fn.loc, 'Inconsistent scriptc return type')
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
