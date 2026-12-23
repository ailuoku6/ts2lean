import * as ts from 'typescript/unstable/ast'
import type { Checker } from 'typescript/unstable/sync'
import type { Target, Tag, Variable } from './types.js'
import { Failure, intrinsic, keyOf, requireModel as need } from './project.js'
import { literalId, parameters, symbol } from './values.js'

// Structured terms use generated names. No annotation text, identifiers,
// arbitrary tactics or Lean from a dependency are copied into the output.
type Term = { sort: string; code: string }
type Env = Map<string, Term>
const term = (sort: string, code: string): Term => ({ sort, code })
const prop = (code: string) => term('Prop', code)
const atom = (t: string) => ['Int', 'Text', 'Nat'].includes(t)
const list = (t: string) => 'List ' + t
const operators = new Map(
  Object.entries({
    '+': '+',
    '-': '-',
    '*': '*',
    '===': '=',
    '!==': '≠',
    '<': '<',
    '>': '>',
    '<=': '≤',
    '>=': '≥',
    '&&': '∧',
    '||': '∨',
  }),
)
const solution = 'first | rfl | assumption | omega | grind | (simp_all <;> grind)'
const conjunction = (xs: string[]) => (xs.length ? '(' + xs.join(' ∧ ') + ')' : 'True')
type Call = (n: ts.CallExpression, args: Term[]) => Term

export interface Deduction {
  declarations: string[]
  theoremNames: string[]
  models: string[]
  vars: Variable[]
  dependencies: string[]
  core: boolean
  program?: import('./certify.js').Definition[]
}
function codeType(sort: string): string {
  if (sort === 'Text') return 'Int'
  if (sort === 'Set') return '(Int → Prop)'
  if (sort === 'Map' || sort === 'Table') return '(Int → Option Int)'
  if (sort.startsWith('List ')) return '(List ' + codeType(sort.slice(5)) + ')'
  return sort
}
function as(t: Term, sort: string, n: ts.Node) {
  need(t.sort === sort, n, 'Expected ' + sort + ', got ' + t.sort)
  return t.code
}
function builtin(checker: Checker, id: ts.Identifier) {
  const ds = symbol(checker, id)?.declarations
  return ds?.length && ds.every((d) => /\/lib\.[^/]+\.d\.ts$/.test(d.path))
}
function sortOf(
  t: ts.TypeNode | undefined,
  generic: string | undefined,
  checker: Checker,
  n: ts.Node,
): string {
  need(t, n, 'Use an explicit modeled input type')
  if (ts.isTypeOperatorNode(t) && t.operator === ts.SyntaxKind.ReadonlyKeyword)
    return sortOf(t.type, generic, checker, n)
  if (t.kind === ts.SyntaxKind.BigIntKeyword) return 'Int'
  if (t.kind === ts.SyntaxKind.StringKeyword) return 'Text'
  if (ts.isArrayTypeNode(t)) return list(sortOf(t.elementType, generic, checker, n))
  if (ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName)) {
    const name = t.typeName.text
    if (name === generic) return 'A'
    if (builtin(checker, t.typeName)) {
      const args = t.typeArguments?.map((x) => sortOf(x, generic, checker, n))
      if (args?.length === 1 && ['Array', 'ReadonlyArray'].includes(name)) return list(args[0])
      if (args?.join() === 'Int' && ['Set', 'ReadonlySet'].includes(name)) return 'Set'
      if (args?.join() === 'Int,Int' && ['Map', 'ReadonlyMap'].includes(name)) return 'Map'
      if (name === 'Record' && args?.join() === 'Text,Int') return 'Table'
    }
  }
  throw new Failure(n, 'UNSUPPORTED_TYPE', 'No structural model for this type')
}

function evaluator(checker: Checker, call?: Call) {
  let budget = 2048,
    serial = 0
  function expr(n: ts.Node, env: Env, spec?: Checker): Term {
    const out = translate(n, env, spec)
    need(out.code.length <= 65536, n, 'Structural term too large', 'EXPANSION_LIMIT')
    return out
  }
  function translate(n: ts.Node, env: Env, spec?: Checker): Term {
    need(--budget >= 0, n, 'Structural expression limit', 'EXPANSION_LIMIT')
    const go = (x: ts.Node) => expr(x, env, spec)
    if (ts.isParenthesizedExpression(n) || ts.isNonNullExpression(n) || ts.isSatisfiesExpression(n))
      return go(n.expression)
    if (ts.isIdentifier(n)) {
      const v = env.get(n.text)
      need(v, n, 'Unbound structural expression')
      return v
    }
    if (ts.isStringLiteral(n)) return term('Text', '(' + literalId(n.text, n) + ' : Int)')
    if (ts.isBigIntLiteral(n)) {
      need(n.text.length <= 1024, n, 'Integer literal too large', 'EXPANSION_LIMIT')
      return term('Int', '(' + BigInt(n.text.replaceAll('_', '').slice(0, -1)) + ' : Int)')
    }
    if (ts.isNumericLiteral(n)) {
      const k = Number(n.text.replaceAll('_', ''))
      need(Number.isSafeInteger(k) && k >= 0, n, 'Expected literal length')
      return term('Nat', '(' + k + ' : Nat)')
    }
    if (n.kind === ts.SyntaxKind.TrueKeyword || n.kind === ts.SyntaxKind.FalseKeyword)
      return prop(n.kind === ts.SyntaxKind.TrueKeyword ? 'True' : 'False')
    if (ts.isPrefixUnaryExpression(n)) {
      const a = go(n.operand)
      if (n.operator === ts.SyntaxKind.ExclamationToken) return prop('(¬ ' + as(a, 'Prop', n) + ')')
      need(n.operator === ts.SyntaxKind.MinusToken, n, 'Expected negation')
      return term('Int', '(-' + as(a, 'Int', n) + ')')
    }
    if (ts.isBinaryExpression(n)) {
      const op = operators.get(n.operatorToken.getText())
      need(op, n, 'Unsupported structural operator')
      const a = go(n.left),
        b = go(n.right)
      if (op === '∧' || op === '∨')
        return prop('(' + as(a, 'Prop', n) + ' ' + op + ' ' + as(b, 'Prop', n) + ')')
      const eq = op === '=' || op === '≠'
      if (eq && (a.sort === 'Optional' || b.sort === 'Optional')) {
        const [opt, v] = a.sort === 'Optional' ? [a, b] : [b, a]
        return prop('(' + opt.code + ' ' + op + ' some ' + as(v, 'Int', n) + ')')
      }
      need(atom(a.sort) && (a.sort !== 'Text' || eq), n, 'Scalar comparison required')
      const arithmetic = ['+', '-', '*'].includes(op)
      need(!arithmetic || a.sort === 'Int', n, 'Arithmetic requires bigint')
      return term(arithmetic ? 'Int' : 'Prop', '(' + a.code + ' ' + op + ' ' + as(b, a.sort, n) + ')')
    }
    if (ts.isConditionalExpression(n)) {
      const test = as(go(n.condition), 'Prop', n),
        a = go(n.whenTrue),
        b = go(n.whenFalse)
      return term(a.sort, '(if ' + test + ' then ' + a.code + ' else ' + as(b, a.sort, n) + ')')
    }
    if (ts.isPropertyAccessExpression(n)) {
      need(!(n.flags & ts.NodeFlags.OptionalChain), n, 'No optional calls in structural proofs')
      if (ts.isIdentifier(n.expression)) {
        const field = env.get(n.expression.text + '.' + n.name.text)
        if (field) return field
      }
      const a = go(n.expression)
      need(n.name.text === 'length' && a.sort.startsWith('List '), n, 'Expected list length')
      return term('Nat', '(List.length ' + a.code + ')')
    }
    if (ts.isElementAccessExpression(n)) {
      const table = as(go(n.expression), 'Table', n)
      return term('Optional', '(' + table + ' ' + as(go(n.argumentExpression), 'Text', n) + ')')
    }
    if (ts.isObjectLiteralExpression(n)) {
      const [base, field] = n.properties
      need(
        n.properties.length === 2 &&
          ts.isSpreadAssignment(base) &&
          ts.isPropertyAssignment(field) &&
          ts.isComputedPropertyName(field.name),
        n,
        'Use a record copy with one computed update',
      )
      const x = as(go(base.expression), 'Table', n),
        k = as(go(field.name.expression), 'Text', n),
        v = as(go(field.initializer), 'Int', n)
      return term('Table', `(fun z : Int => if z = ${k} then some ${v} else ${x} z)`)
    }
    if (ts.isNewExpression(n)) {
      need(
        !spec &&
          ts.isIdentifier(n.expression) &&
          builtin(checker, n.expression) &&
          ['Map', 'Set'].includes(n.expression.text) &&
          n.arguments?.length === 1,
        n,
        'Use a native Map or Set copy',
      )
      const sort = n.expression.text
      return term(sort, as(go(n.arguments[0]), sort, n))
    }
    if (ts.isCallExpression(n)) {
      need(!(n.flags & ts.NodeFlags.OptionalChain), n, 'No optional calls')
      const callee = n.expression,
        args = n.arguments
      let name: string, base: Term, params: readonly ts.Expression[]
      if (ts.isIdentifier(callee) && spec && intrinsic(callee, spec)) {
        name = callee.text
        need(args.length === 2, n, 'Expected a binary predicate')
        const a = go(args[0])
        if (name === 'implies' || name === 'iff')
          return prop(
            '(' + as(a, 'Prop', n) + (name === 'iff' ? ' ↔ ' : ' → ') + as(go(args[1]), 'Prop', n) + ')',
          )
        need(
          a.sort.startsWith('List ') ||
            a.sort === 'Set' ||
            (name === 'equal' && ['A', 'Int', 'Text', 'Map', 'Table'].includes(a.sort)),
          n,
          'Expected compatible mathematical values',
        )
        if (name === 'equal' || name === 'subset') {
          const b = as(go(args[1]), a.sort, n)
          if (name === 'subset' && a.sort === 'Set') return prop(`(∀ z : Int, ${a.code} z → ${b} z)`)
          return prop(name === 'equal' ? `(${a.code} = ${b})` : `(∀ z ∈ ${a.code}, z ∈ ${b})`)
        }
        need(['forall', 'exists'].includes(name), n, 'Unknown collection contract')
        if (a.sort === 'Set') {
          const cb = args[1]
          need(
            ts.isArrowFunction(cb) && !ts.isBlock(cb.body) && parameters(cb).length === 1,
            n,
            'Use a pure set predicate',
          )
          const z = '_z' + serial++
          const body = as(
            expr(cb.body, new Map(env).set(parameters(cb)[0], term('Int', z)), spec),
            'Prop',
            cb,
          )
          return prop(
            name === 'forall'
              ? `(∀ ${z} : Int, ${a.code} ${z} → ${body})`
              : `(∃ ${z} : Int, ${a.code} ${z} ∧ ${body})`,
          )
        }
        base = a
        params = args.slice(1)
      } else if (ts.isPropertyAccessExpression(callee)) {
        name = callee.name.text
        need(!['forall', 'exists'].includes(name), n, 'Use standalone quantifier contracts')
        base = go(callee.expression)
        params = args
      } else {
        need(!spec && call, n, 'Use a verified top-level lemma')
        return call(n, args.map(go))
      }
      if (base.sort === 'Map' || base.sort === 'Set') {
        need(params.length === 1, n, 'Expected one key')
        const key = as(go(params[0]), 'Int', n)
        if (name === 'get' && base.sort === 'Map') return term('Optional', `(${base.code} ${key})`)
        need(name === 'has', n, 'Expected membership query')
        return prop(base.sort === 'Map' ? `(${base.code} ${key} ≠ none)` : `(${base.code} ${key})`)
      }
      const cb = params[0]
      need(
        base.sort.startsWith('List ') &&
          cb &&
          ts.isArrowFunction(cb) &&
          !cb.modifiers?.length &&
          !ts.isBlock(cb.body),
        n,
        'Expected a list and a pure arrow',
      )
      const element = base.sort.slice(5)
      const names = parameters(cb),
        scope = new Map(env)
      const variable = '_z' + serial++
      if (name === 'reduce') {
        need(
          params.length === 2 && names.length === 2 && element === 'Int',
          n,
          'Use bigint reduce with initial value',
        )
        const init = as(go(params[1]), 'Int', n)
        scope.set(names[0], term('Int', variable + 'a'))
        scope.set(names[1], term(element, variable))
        const result = as(expr(cb.body, scope, spec), 'Int', n)
        return term(
          'Int',
          `(List.foldl (fun ${variable}a ${variable} : Int => ${result}) ${init} ${base.code})`,
        )
      }
      need(params.length === 1 && names.length === 1, n, 'Expected a one-argument callback')
      scope.set(names[0], term(element, variable))
      const v = expr(cb.body, scope, spec)
      const binder = variable + ' : ' + codeType(element)
      if (name === 'map') {
        need(['Int', 'Text', 'A'].includes(v.sort), n, 'Expected a scalar map')
        return term(list(v.sort), `(List.map (fun ${binder} => ${v.code}) ${base.code})`)
      }
      const condition = as(v, 'Prop', n)
      if (name === 'filter')
        return term(base.sort, `(List.filter (fun ${binder} => decide ${condition}) ${base.code})`)
      need(['every', 'some', 'forall', 'exists'].includes(name), n, 'Unsupported array method')
      return prop(
        `(${['every', 'forall'].includes(name) ? '∀' : '∃'} ${variable} ∈ ${base.code}, ${condition})`,
      )
    }
    throw new Failure(n, 'UNSUPPORTED_EXPRESSION', 'Unmodeled structural expression')
  }
  return expr
}

type Fn = ts.FunctionDeclaration & { body: ts.Block }
function implementation(t: Target): Fn {
  need(!t.invalid, t.fn, t.invalid ?? 'Invalid contract', 'INVALID_CONTRACT')
  need(!t.error && ts.isFunctionDeclaration(t.fn) && t.fn.body, t.fn, t.error ?? 'Missing implementation')
  parameters(t.fn, false, true)
  need(
    t.tags.some((x) => x.tag === 'prove'),
    t.fn,
    'Missing @prove',
    'INVALID_CONTRACT',
  )
  for (const tag of t.tags) {
    need(
      ['requires', 'prove', 'invariant', 'decreases', 'assert', 'pure', 'lemma'].includes(tag.tag),
      tag.node,
      'Unsupported combination of structural proof strategies',
    )
    if (tag.tag === 'pure' || tag.tag === 'lemma')
      need(!tag.text, tag.node, 'Marker tag must have no argument')
  }
  return t.fn as Fn
}
function binder(tag: Tag, env: Env) {
  const arrow = tag.expr!
  need(
    ts.isArrowFunction(arrow) &&
      !arrow.typeParameters?.length &&
      !arrow.modifiers?.length &&
      !arrow.type &&
      arrow.parameters.length === 1 &&
      !arrow.parameters[0].type &&
      !ts.isBlock(arrow.body),
    tag.node,
    'Expected a plain postcondition arrow',
    'INVALID_CONTRACT',
  )
  const [name] = parameters(arrow)
  need(!env.has(name), tag.node, 'Postcondition shadows input', 'INVALID_CONTRACT')
  return { name, body: arrow.body }
}
type Eval = ReturnType<typeof evaluator>
function formula(tags: Tag[], env: Env, expr: Eval, result?: Term) {
  return conjunction(
    tags
      .filter((t) => t.tag === (result ? 'prove' : 'requires'))
      .map((t) => {
        if (!result) return as(expr(t.expr!, env, t.checker), 'Prop', t.node)
        const { name, body } = binder(t, env)
        return as(expr(body, new Map(env).set(name, result), t.checker), 'Prop', t.node)
      }),
  )
}

function inputsOf(fn: Fn, checker: Checker) {
  const type = fn.typeParameters?.[0]
  need(
    !type || (fn.typeParameters?.length === 1 && !type.constraint && !type.defaultType),
    fn,
    'Use one unconstrained type parameter',
  )
  const env: Env = new Map()
  const binds = parameters(fn, false, true).map((name, i) => {
    const sort = sortOf(fn.parameters[i].type, type?.name.text, checker, fn.parameters[i])
    need(
      ['A', 'Int', 'Text', 'Map', 'Set', 'Table', 'List Int', 'List Text', 'List A'].includes(sort),
      fn.parameters[i],
      'Expected scalar or flat collection',
    )
    env.set(name, term(sort, '_x' + i))
    return '(_x' + i + ' : ' + codeType(sort) + ')'
  })
  return { env, bind: (type ? '(A : Type) ' : '') + binds.join(' ') }
}

function single(fn: Fn, env: Env, expr: Eval) {
  const scope = new Map(env),
    fresh = new Set<string>()
  for (const st of fn.body.statements) {
    if (ts.isVariableStatement(st)) {
      const l = st.declarationList,
        d = l.declarations[0]
      need(
        l.declarations.length === 1 &&
          l.flags & ts.NodeFlags.Const &&
          ts.isIdentifier(d.name) &&
          !scope.has(d.name.text) &&
          d.initializer,
        st,
        'Use single const declarations without shadowing',
      )
      const v = expr(d.initializer, scope)
      if (['Set', 'Map'].includes(v.sort)) {
        need(ts.isNewExpression(d.initializer), st, 'Use a fresh copy for collection writes')
        fresh.add(d.name.text)
      }
      scope.set(d.name.text, v)
    } else if (ts.isExpressionStatement(st) && ts.isCallExpression(st.expression)) {
      const call = st.expression,
        c = call.expression
      need(
        ts.isPropertyAccessExpression(c) &&
          ts.isIdentifier(c.expression) &&
          fresh.has(c.expression.text) &&
          !(call.flags & ts.NodeFlags.OptionalChain),
        st,
        'Only update a fresh collection',
      )
      const name = c.expression.text,
        base = scope.get(name)!,
        args = call.arguments
      const set = base.sort === 'Set',
        remove = c.name.text === 'delete'
      need(
        (remove || c.name.text === (set ? 'add' : 'set')) && args.length === (set || remove ? 1 : 2),
        st,
        'Use add, set or delete',
      )
      const key = as(expr(args[0], scope), 'Int', st)
      const value = set
        ? remove
          ? 'False'
          : 'True'
        : remove
          ? 'none'
          : 'some ' + as(expr(args[1], scope), 'Int', st)
      scope.set(name, term(base.sort, `(fun z : Int => if z = ${key} then ${value} else ${base.code} z)`))
    } else {
      need(
        ts.isReturnStatement(st) && st.expression && st === fn.body.statements.at(-1),
        st,
        'Expected a terminal return',
      )
      return expr(st.expression, scope)
    }
  }
  throw new Failure(fn, 'UNSUPPORTED_CONTROL_FLOW', 'Missing return')
}

function theorem(d: Deduction, name: string, claim: string, proof: string) {
  d.declarations.push(
    `theorem ${name} ${claim} := by\n  ${proof.replaceAll('\n', '\n  ')}\n#print axioms ${name}`,
  )
  d.theoremNames.push(name)
}
function recordInputs(d: Deduction, env: Env) {
  d.vars = Array.from(env, ([name, t]) => ({ name, kind: t.sort }))
}
function feasible(d: Deduction, name: string, env: Env, pre: string) {
  if (pre === 'True') return

  const args = [...env.values()].map((t) => t.code)
  theorem(
    d,
    name + '_feasible',
    ': ' + (args.length ? '∃ ' + args.join(' ') + ' : Int, ' : '') + pre,
    args.length
      ? 'first | exact ⟨' +
          args.map(() => 0).join(', ') +
          ', by decide⟩ | exact ⟨' +
          args.map(() => 1).join(', ') +
          ', by decide⟩ | omega'
      : 'decide',
  )
}

// Acyclic proof graph. A caller uses a checked opaque summary. The dependency
// implementation and its pre/post proof are regenerated once per target.
function modular(root: Target, checker: Checker, lemmas: Map<string, Target>, d: Deduction) {
  const seen = new Map<string, { id: string; arity: number }>(),
    visiting = new Set<string>()
  function translate(t: Target): { id: string; arity: number } {
    const key = keyOf(t.fn),
      prev = seen.get(key)
    if (prev) return prev
    const fn = implementation(t)
    need(
      !visiting.has(key) && visiting.size < 24 && seen.size < 100,
      fn,
      'Recursive or excessive lemma dependencies',
    )
    visiting.add(key)
    need(
      !fn.typeParameters?.length &&
        t.tags.every((x) => ['lemma', 'pure', 'requires', 'prove'].includes(x.tag)),
      fn,
      'Use bigint lemma contracts',
    )
    const { env, bind } = inputsOf(fn, checker)
    need(
      [...env.values()].every((v) => v.sort === 'Int'),
      fn,
      'Lemma parameters must be bigint',
    )
    const uses: string[] = [],
      expr = evaluator(checker, (n, args) => {
        need(ts.isIdentifier(n.expression), n, 'Use a named lemma')
        const decl = symbol(checker, n.expression)?.valueDeclaration?.resolve()
        const dep = decl && lemmas.get(keyOf(decl))
        need(dep, n, 'A modular call needs a source implementation with @lemma')
        const child = translate(dep)
        need(args.length === child.arity, n, 'Lemma arity mismatch')
        const terms = args.map((a) => as(a, 'Int', n)).join(' ')
        const k = uses.length
        uses.push(
          `have fact${k} := ${child.id}_spec ${terms} (by first | trivial | assumption | omega | grind)`,
        )
        return term('Int', `(${child.id} ${terms})`)
      })
    const pre = formula(t.tags, env, expr),
      value = as(single(fn, env, expr), 'Int', fn)
    const id = 'f' + seen.size
    const refs = [...env.values()].map((v) => v.code).join(' ')
    const post = formula(t.tags, env, expr, term('Int', '(' + id + ' ' + refs + ')'))
    feasible(d, id, env, pre)
    d.declarations.push(`def ${id} ${bind} : Int := ${value}`)
    theorem(
      d,
      id + '_spec',
      `${bind} (_h : ${pre}) : ${post}`,
      [...uses, 'try unfold ' + id, solution].join('\n'),
    )
    d.declarations.push('attribute [irreducible] ' + id)
    if (t === root) recordInputs(d, env)
    else d.dependencies.push(key)
    visiting.delete(key)
    const out = { id, arity: env.size }
    seen.set(key, out)
    return out
  }
  translate(root)
  d.models.push(
    'Source-linked bigint lemmas. Each distinct dependency is checked in this Lean unit before use. Preconditions are obligations at every call.',
  )
}

function lists(t: Target, checker: Checker, d: Deduction) {
  const fn = implementation(t),
    { env, bind } = inputsOf(fn, checker)
  need(
    t.tags.every((x) => ['prove', 'pure', 'requires'].includes(x.tag)),
    fn,
    'Unsupported collection proof tags',
  )
  const expr = evaluator(checker)
  recordInputs(d, env)
  const result = single(fn, env, expr)
  const pre = formula(t.tags, env, expr)
  let context = bind
  if (pre !== 'True') {
    need(
      !fn.typeParameters?.length && env.size,
      fn,
      'Use concrete parameter types for collection preconditions',
    )
    const entries = [...env.values()]
    const witnesses = entries.map((t) =>
      t.sort.startsWith('List ')
        ? '[]'
        : t.sort === 'Set'
          ? 'fun _ => False'
          : t.sort === 'Table' || t.sort === 'Map'
            ? 'fun _ => none'
            : '0',
    )
    theorem(
      d,
      'inputs_feasible',
      ': ∃ ' + bind + ', ' + pre,
      'refine ⟨' +
        witnesses.map((w) => '(' + w + ')').join(', ') +
        ', ?_⟩\nfirst | decide | (simp <;> grind) | grind',
    )
    context += ' (_h : ' + pre + ')'
  }
  const xs = [...env.values()].find((v) => v.sort.startsWith('List '))
  for (const tag of t.tags.filter((t) => t.tag === 'prove')) {
    const post = formula([tag], env, expr, result)
    const proof = ['first', '| rfl', '| apply List.length_filter_le', '| (simp <;> grind)', '| grind']
    if (result.code.startsWith('(List.foldl ')) {
      const invariant = formula([tag], env, expr, term('Int', '_acc'))
      d.core = true
      proof.push(
        '| (apply TsCore.foldInvariant (fun _acc : Int => ' +
          invariant +
          ') <;> intros <;> first | omega | grind)',
      )
    }
    if (xs) proof.push('| (induction ' + xs.code + ' <;> simp_all <;> grind)')
    theorem(d, 'goal' + d.theoremNames.length, context + ' : ' + post, proof.join('\n'))
  }
  d.models.push(
    'All finite dense lists. Generic elements are parametric. Map/Set and Record model lookup and membership extensionally, with own data, no prototypes, standard constructors and no iteration order. Preconditions require a separate inhabitance proof.',
  )
}

function loop(t: Target, checker: Checker, d: Deduction) {
  const fn = implementation(t),
    { env, bind } = inputsOf(fn, checker)
  need(!t.tags.some((x) => x.tag === 'lemma'), fn, 'A loop cannot also be a modular lemma')
  need(
    !fn.typeParameters?.length && [...env.values()].every((v) => v.sort === 'Int'),
    fn,
    'Loop registers must be bigint',
  )
  recordInputs(d, env)
  const expr = evaluator(checker),
    pre = formula(t.tags, env, expr)
  feasible(d, 'loop', env, pre)
  const scope = new Map(env),
    locals: string[] = [],
    initial: string[] = []
  const stmts = fn.body.statements
  const head = stmts.at(-2),
    ret = stmts.at(-1)
  need(
    head && ts.isWhileStatement(head) && ret && ts.isReturnStatement(ret) && ret.expression,
    fn,
    'Place the annotated while before the final return',
  )
  for (const st of stmts.slice(0, -2)) {
    need(
      ts.isVariableStatement(st) && st.declarationList.flags & ts.NodeFlags.Let,
      st,
      'Use initialized bigint registers before the loop',
    )
    for (const decl of st.declarationList.declarations) {
      need(
        ts.isIdentifier(decl.name) && decl.initializer && !scope.has(decl.name.text),
        decl,
        'Expected a fresh register',
      )
      const v = as(expr(decl.initializer, scope), 'Int', decl)
      initial.push(v)
      locals.push(decl.name.text)
      scope.set(decl.name.text, term('Int', v))
    }
  }
  need(locals.length && locals.length <= 12, fn, 'Use 1..12 loop registers')
  const state = locals.map(() => 'Int').join(' × ')
  const tuple = (items: string[]) => '(' + items.join(', ') + ')'
  locals.forEach((x, i) =>
    scope.set(x, term('Int', '_s' + '.2'.repeat(i) + (i === locals.length - 1 ? '' : '.1'))),
  )
  const lambda = (v: string) => '(fun _s : ' + state + ' => ' + v + ')'
  const tags = (name: string) => t.tags.filter((t) => t.tag === name)
  const inv = tags('invariant'),
    rank = tags('decreases')
  need(
    inv.length &&
      rank.length === 1 &&
      [...rank, ...inv].every((x) => x.node.parent.parent === head) &&
      tags('assert').every((x) => x.node.parent.parent === ret),
    head,
    'Put @invariant and @decreases on while and @assert before return',
  )
  const test = as(expr(head.expression, scope), 'Prop', head)
  const invariant = conjunction(inv.map((i) => as(expr(i.expr!, scope, i.checker), 'Prop', i.node)))
  const measure = as(expr(rank[0].expr!, scope, rank[0].checker), 'Int', rank[0].node)
  let remaining = 128
  function command(st: ts.Statement): string {
    need(--remaining >= 0, st, 'Loop body too large', 'EXPANSION_LIMIT')
    if (ts.isBlock(st)) {
      need(st.statements.length > 0, st, 'Empty loop block')
      return st.statements.map(command).reduceRight((rest, a) => '(.seq ' + a + ' ' + rest + ')')
    }
    if (ts.isIfStatement(st)) {
      const guard = lambda(as(expr(st.expression, scope), 'Prop', st))
      const yes = command(st.thenStatement)
      const no = st.elseStatement ? command(st.elseStatement) : '(.assign id)'
      return '(.branch ' + guard + ' ' + yes + ' ' + no + ')'
    }
    need(ts.isExpressionStatement(st), st, 'Expected a conditional or register update')
    const n = st.expression
    const binary = ts.isBinaryExpression(n)
    need(binary || ts.isPostfixUnaryExpression(n) || ts.isPrefixUnaryExpression(n), st, 'Expected assignment')
    const left = binary ? n.left : n.operand,
      op = binary ? n.operatorToken.getText() : ts.tokenToString(n.operator)
    need(
      ts.isIdentifier(left) && locals.includes(left.text) && op && ['=', '++', '--', '+=', '-='].includes(op),
      st,
      'Only update local registers',
    )
    const rhs = binary ? as(expr(n.right, scope), 'Int', n) : '(1 : Int)'
    const next = op === '=' ? rhs : '(' + scope.get(left.text)!.code + ' ' + op[0] + ' ' + rhs + ')'
    return '(.assign ' + lambda(tuple(locals.map((x) => (x === left.text ? next : scope.get(x)!.code)))) + ')'
  }
  const body = command(head.statement)
  let cmd =
    '(.loop ' +
    lambda(test) +
    ' ' +
    lambda(invariant) +
    ' ' +
    lambda('(' + measure + ').toNat') +
    ' ' +
    body +
    ')'
  for (const a of tags('assert'))
    cmd = '(.seq ' + cmd + ' (.guard ' + lambda(as(expr(a.expr!, scope, a.checker), 'Prop', a.node)) + '))'
  const post = formula(t.tags, env, expr, expr(ret.expression, scope))
  theorem(
    d,
    'total',
    `${bind} (_h : ${pre}) : ∃ t, TsCore.Runs ${cmd} ${tuple(initial)} t ∧ ${lambda(post)} t`,
    'apply TsCore.sound\nsimp only [TsCore.wp]\nfirst | omega | grind',
  )
  d.core = true
  d.models.push(
    'Total correctness for the generated bigint register machine. Lean checks initialization, preservation, strict descent of Int.toNat, exit assertions and postconditions via TsCore.sound.',
  )
}

function tree(t: Target, checker: Checker, d: Deduction) {
  const fn = implementation(t),
    p = fn.parameters[0]
  need(
    !fn.typeParameters?.length &&
      fn.parameters.length === 1 &&
      p.type &&
      ts.isTypeReferenceNode(p.type) &&
      ts.isIdentifier(p.name) &&
      fn.type?.kind === ts.SyntaxKind.BigIntKeyword &&
      t.tags.every((x) => ['prove', 'pure'].includes(x.tag)),
    fn,
    'Expected a total bigint fold over a recursive union',
  )
  const alias = symbol(checker, p.type.typeName)?.declarations?.[0].resolve()
  need(
    alias &&
      ts.isTypeAliasDeclaration(alias) &&
      !alias.typeParameters?.length &&
      ts.isUnionTypeNode(alias.type) &&
      alias.type.types.length === 2,
    fn,
    'Use two tagged record variants',
  )
  const [cond, other] = fn.body.statements
  need(
    fn.body.statements.length === 2 &&
      ts.isIfStatement(cond) &&
      !cond.elseStatement &&
      ts.isBinaryExpression(cond.expression) &&
      ts.isReturnStatement(other) &&
      other.expression,
    fn,
    'Expected a tag test followed by two direct returns',
  )
  const test = cond.expression,
    first = cond.thenStatement
  need(
    ts.isReturnStatement(first) &&
      first.expression &&
      ts.isPropertyAccessExpression(test.left) &&
      ts.isIdentifier(test.left.expression) &&
      test.left.expression.text === p.name.text &&
      test.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken &&
      ts.isStringLiteral(test.right),
    fn,
    'Test the discriminant directly',
  )
  const tag = test.left.name.text,
    key = test.right.text,
    arg = p.name.text
  const labels = new Set<string>(),
    constructors: string[] = [],
    rules: string[] = []
  let hasBase = false,
    hasStep = false
  for (const [i, variant] of alias.type.types.entries()) {
    need(ts.isTypeLiteralNode(variant), variant, 'Expected record variant')
    const env: Env = new Map(),
      fields: string[] = [],
      args: string[] = []
    let label: string | undefined
    for (const f of variant.members) {
      need(
        ts.isPropertySignatureDeclaration(f) &&
          ts.isIdentifier(f.name) &&
          f.type &&
          !f.getText().includes('?'),
        f,
        'Use required plain fields',
      )
      if (f.name.text === tag) {
        need(ts.isLiteralTypeNode(f.type) && ts.isStringLiteral(f.type.literal), f, 'Expected a string tag')
        literalId(f.type.literal.text, f)
        label = f.type.literal.text
      } else {
        const scalar = f.type.kind === ts.SyntaxKind.BigIntKeyword
        need(
          scalar ||
            (ts.isTypeReferenceNode(f.type) &&
              symbol(checker, f.type.typeName)?.declarations?.[0].resolve() === alias),
          f,
          'Use bigint payloads and direct children',
        )
        const variable = '_a' + fields.length
        args.push(variable)
        fields.push(scalar ? 'Int' : 'Tree')
        env.set(arg + '.' + f.name.text, term(scalar ? 'Int' : 'Tree', variable))
      }
    }
    need(label !== undefined && !labels.has(label), variant, 'Missing or duplicate tag')
    labels.add(label)
    if (fields.includes('Tree')) hasStep = true
    else hasBase = true
    const expr = evaluator(checker, (n, values) => {
      need(
        ts.isIdentifier(n.expression) &&
          symbol(checker, n.expression)?.valueDeclaration?.resolve() === fn &&
          values.length === 1,
        n,
        'Expected a direct structural call',
      )
      return term('Int', '(fold ' + as(values[0], 'Tree', n) + ')')
    })
    const v = as(expr(label === key ? first.expression : other.expression, env), 'Int', fn)
    constructors.push('  | c' + i + ' : ' + [...fields, 'Tree'].join(' → '))
    rules.push('  | .c' + i + ' ' + args.join(' ') + ' => ' + v)
  }
  need(hasBase && hasStep && labels.has(key), fn, 'Expected a recursive type with an inhabited base case')
  d.declarations.push(
    'inductive Tree where\n' + constructors.join('\n') + '\n\ndef fold : Tree → Int\n' + rules.join('\n'),
  )
  const env: Env = new Map([[arg, term('Tree', 'x')]])
  recordInputs(d, env)
  const post = formula(t.tags, env, evaluator(checker), term('Int', '(fold x)'))
  theorem(
    d,
    'structural',
    '(x : Tree) : ' + post,
    'induction x <;> simp only [fold] <;> first | omega | grind | assumption',
  )
  d.models.push(
    'Finite acyclic recursive records with two discriminated variants. Lean checks structural recursion and induction over all tree depths, ignoring physical stack limits.',
  )
}

export function deduce(t: Target, checker: Checker, lemmas: Map<string, Target>): Deduction | undefined {
  if (t.invalid || t.error || !ts.isFunctionDeclaration(t.fn) || !t.fn.body) return
  const fn = t.fn
  const has = (...names: string[]) => t.tags.some((x) => names.includes(x.tag))
  let modularCall = false,
    collectionCall = false,
    recursive = false,
    quantified = false
  for (const tag of t.tags) {
    function spec(n: ts.Node) {
      if (
        ts.isCallExpression(n) &&
        ts.isIdentifier(n.expression) &&
        ['forall', 'exists', 'subset', 'equal'].includes(n.expression.text) &&
        intrinsic(n.expression, tag.checker!)
      )
        quantified = true
      n.forEachChild(spec)
    }
    if (tag.expr) spec(tag.expr)
  }
  function scan(n: ts.Node) {
    if (ts.isCallExpression(n)) {
      if (ts.isIdentifier(n.expression)) {
        const decl = symbol(checker, n.expression)?.valueDeclaration?.resolve()
        if (decl && lemmas.has(keyOf(decl))) modularCall = true
        if (decl === fn) recursive = true
      } else if (
        ts.isPropertyAccessExpression(n.expression) &&
        ['filter', 'map', 'some', 'every', 'reduce'].includes(n.expression.name.text)
      )
        collectionCall = true
    }
    n.forEachChild(scan)
  }
  scan(fn.body!)
  const typed = fn.parameters.some(
    (p) =>
      p.type &&
      ts.isTypeReferenceNode(p.type) &&
      ts.isIdentifier(p.type.typeName) &&
      ['Map', 'Set', 'ReadonlyMap', 'ReadonlySet', 'Record'].includes(p.type.typeName.text),
  )
  const structural =
    recursive &&
    fn.parameters.some(
      (p) =>
        p.type &&
        ts.isTypeReferenceNode(p.type) &&
        symbol(checker, p.type.typeName)?.declarations?.some((x) => {
          const a = x.resolve()
          return a && ts.isTypeAliasDeclaration(a) && ts.isUnionTypeNode(a.type)
        }),
    )
  const unbounded =
    fn.parameters.some((p) => p.type && checker.isArrayType(checker.getTypeAtLocation(p)!)) &&
    !has('requires') &&
    collectionCall
  const d: Deduction = {
    declarations: [],
    theoremNames: [],
    models: [],
    vars: [],
    dependencies: [],
    core: false,
  }
  if (has('invariant', 'decreases')) loop(t, checker, d)
  else if (has('lemma') || modularCall) modular(t, checker, lemmas, d)
  else if (structural) tree(t, checker, d)
  else if (fn.typeParameters?.length || typed || unbounded || quantified) lists(t, checker, d)
  else return
  need(d.declarations.join('').length < 500000, fn, 'Structural proof size exceeded', 'EXPANSION_LIMIT')
  return d
}
