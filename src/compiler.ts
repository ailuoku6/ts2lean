import { selections } from './symbolic-rules.js'
import type { Checker, Symbol, CompilerOptions } from 'typescript/unstable/sync'
import { recurrence, summarize } from './recursion.js'
import { stateVector, specialize } from './induction.js'
import type { Induction, Kind, Model, Target, Check, State, IR, Value, FunctionNode, Event } from './types.js'
import type { Source, Options } from './public-types.js'
import * as ts from 'typescript/unstable/ast'
import { frames } from './frames.js'
import { contractParameter, intrinsic, at, Failure, requireModel as need } from './project.js'
import {
  sameScalar,
  textId,
  align,
  scalar,
  numeric,
  inputs,
  parameters,
  absent,
  merge,
  present,
  truth,
  symbol,
} from './values.js'
import { capacity, unreachable } from './memory.js'
import { jsxArguments } from './objects.js'
import { expressions } from './expressions.js'
import { int, safe, zero, yes, no, and, neg, eq, ite, or, implies } from './logic.js'

const builtin = (s: Symbol | undefined) =>
  s?.declarations?.length && s.declarations.every((d) => /\/lib\.[^/]+\.d\.ts$/.test(d.path))
export function compile(
  target: Target,
  checker: Checker,
  kind: Kind = 'business',
  unroll?: number,
  options: Options = {},
  compilerOptions: CompilerOptions = {},
): Model {
  const { fn, tags } = target
  if (target.error) throw new Failure(fn, 'UNSUPPORTED_TARGET', target.error)
  if (target.invalid) throw new Failure(fn, 'INVALID_CONTRACT', target.invalid)
  need(ts.isFunctionDeclaration(fn) && fn.body, fn, 'Expected a function body')
  need(
    kind !== 'business' || !tags.some((t) => ['invariant', 'decreases', 'lemma'].includes(t.tag)),
    fn,
    'Expected a structured proof for this annotation',
  )
  // Only a leading, total length guard can narrow an array before evaluating
  // the remaining preconditions. No implicit restriction on array lengths.
  const bounds = new Set<string>()
  const inputLimit = selections.has(target) ? 64 : 32
  const lengths = new Map<string, number>()
  const requires = tags.filter((t) => t.tag === 'requires')
  for (const tag of requires) {
    const n = tag.expr!
    if (
      !ts.isBinaryExpression(n) ||
      ![ts.SyntaxKind.EqualsEqualsEqualsToken, ts.SyntaxKind.LessThanEqualsToken].includes(
        n.operatorToken.kind,
      ) ||
      !ts.isPropertyAccessExpression(n.left) ||
      n.left.name.text !== 'length' ||
      !ts.isIdentifier(n.left.expression) ||
      !ts.isNumericLiteral(n.right)
    )
      break
    const length = Number(n.right.text)
    if (!Number.isInteger(length) || length > inputLimit) break
    if (lengths.has(n.left.expression.text)) break
    if (n.operatorToken.kind === ts.SyntaxKind.LessThanEqualsToken) bounds.add(n.left.expression.text)
    lengths.set(n.left.expression.text, length)
  }
  const { vars, env, domain: inputDomain } = inputs(fn, checker, lengths, bounds, inputLimit)
  const frame = kind === 'business' ? frames(fn, env, vars, tags) : undefined
  let domain = and(inputDomain, frame?.domain ?? yes)
  const range = selections.get(target)?.domain
  if (range) {
    need(!tags.some((t) => t.tag === 'initial'), fn, 'Use explicit state guards for induction')
    for (const [i, v] of vars.entries())
      if (v.kind === 'number')
        domain = and(domain, ['<=', int(range[0]), ['var', i]], ['<=', ['var', i], int(range[1])])
  }
  const asyncTarget = !!fn.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)
  const promises = asyncTarget || [...env.values()].some((v) => v.kind === 'promise')
  need(
    !frame || (!promises && !tags.some((x) => x.tag === 'initial')),
    fn,
    'Frames require synchronous non-inductive targets',
  )
  let nextCell = 0
  const callbacks = new Map<number, Extract<Value, { kind: 'closure' }>>()
  const checks: Check[] = [],
    models = [
      'Typed inputs. number inputs are safe integers. Exact binary fractions require safe scaled numerators. bigint has ideal unbounded storage.',
      'Records have exactly the declared data fields except optional properties. No accessors, proxies, prototype lookup or outside mutation.',
      'Class bindings, prototypes and standard built-ins are stable. Modules have completed initialization. Static helper bindings refer to their declared implementations. No external mutation during synchronous execution.',
    ]
  if ([...env.values()].some((v) => v.kind === 'array'))
    models.push('Standard immutable dense arrays. Unbounded arrays expose length only.')
  if (unroll !== undefined)
    models.push(
      'Loop iterations and recursive re-entry bounded by ' + unroll + '. Lean must exclude every cutoff.',
    )
  if (frame) models.push(frame.description)
  if (kind === 'heapReachability') {
    const tracked = env.get(options.targetObject!)
    need(
      !promises && tracked?.kind === 'record' && tracked.tag === zero,
      fn,
      'Heap checks require a non-null record parameter and synchronous execution',
    )
    tracked.target = yes
    models.push(
      'At exit the input ' +
        options.targetObject +
        ' must be absent from the returned/thrown graph and live timer captures. Inputs are disjoint trees. Caller, module and host roots outside this invocation are excluded.',
    )
  }
  if (kind === 'capacity')
    models.push(
      'Peak simultaneous handles owned by this invocation must not exceed ' +
        options.maxLive +
        '. Each modeled acquisition counts as one unit.',
    )
  if (promises)
    models.push(
      'Native promises eventually settle once. Arbitrary fulfillment or rejection. Stable data and pure callbacks across suspension. Async postconditions require fulfillment. No event loop timing or liveness proof.',
    )
  if (vars.some((v) => v.kind === 'string'))
    models.push(
      'UTF-16 identity and length. Arbitrary input lengths overapproximated for universal goals. Witnesses use decoded strings.',
    )
  let phase: 'pre' | 'post' = 'pre'
  let annotation: Source | undefined
  let pre: IR = yes,
    budget = 4096,
    nextHandle = 0
  let induction: Induction | undefined
  const recurrences: Model['recurrences'] = []
  const stack: FunctionNode[] = []
  let cellCall: FunctionNode | undefined
  function step(n: ts.Node) {
    need(--budget >= 0, n, 'Expansion budget exceeded', 'EXPANSION_LIMIT')
  }
  function check(s: State, condition: IR, node: ts.Node, code: string) {
    checks.push({
      phase,
      code,
      source: annotation ?? at(node),
      goal: implies(induction?.invariant ?? yes, implies(s.path, condition)),
    })
  }
  const expr = expressions(check, call, step, (jsx, s) => {
    const factory = compilerOptions.jsxFactory
    const file = jsx.getSourceFile()
    need(
      compilerOptions.jsx === 3 && factory && !s.env.has(factory) && !/@jsx/i.test(file.text),
      jsx,
      'Use a classic JSX project with an explicit, unshadowed top-level factory',
    )
    const declarations = file.statements.filter(
      (d): d is ts.FunctionDeclaration => ts.isFunctionDeclaration(d) && d.name?.text === factory && !!d.body,
    )
    need(declarations.length === 1, jsx, 'Expected the factory implementation in this file')
    const args = jsxArguments(jsx, s, expr)
    models.push(
      'Classic JSX with a stable, locally declared pure factory ' +
        factory +
        '. Intrinsic tags and expression attributes only.',
    )
    return invoke(jsx, s, declarations[0], new Map(), args)
  })
  const initial: State = {
    heap: new Map(),
    cells: new Map(),
    store: new Map(),
    mutable: new Set(),
    env,
    checker,
    path: yes,
    completion: 'normal' as const,
    events: [],
  }
  const begins = tags.filter((t) => t.tag === 'initial')
  for (const tag of begins.length ? [] : requires) {
    annotation = at(tag.node)
    const value = expr(tag.expr!, { ...initial, checker: tag.checker!, path: pre })
    need(value.kind === 'boolean', tag.node, '@requires must return boolean', 'INVALID_CONTRACT')
    check({ ...initial, path: pre }, present(value), tag.node, 'NULLISH_BOOLEAN')
    pre = and(pre, value.x)
  }
  const invariants = requires
  const stateName = parameters(fn, true)[0],
    shape = env.get(stateName)
  if (kind === 'business' && begins.length) {
    need(!promises, fn, 'Induction requires a synchronous transition')
    need(!vars.some((v) => v.kind === 'utf16Length'), fn, 'Use a finite event alphabet for string induction')
    need(
      begins.length === 1 && invariants.length > 0 && shape,
      fn,
      'Induction needs a state parameter and at least one state-only @requires',
      'INVALID_CONTRACT',
    )
    const start = begins[0]
    annotation = at(start.node)
    const value = expr(start.expr!, { ...initial, env: new Map(), checker: start.checker! })
    const vector = stateVector(shape, value, start.node)
    need(vector.length > 0, fn, 'Empty state')
    // Literal state refinements are obligations on the initializer and
    // every successor. A type assertion alone cannot establish membership.
    let invariant = yes
    for (const [i, v] of vars.slice(0, vector.length).entries()) {
      need(
        ['number', 'bigint', 'boolean', 'string'].includes(v.kind),
        fn,
        'Induction requires a stable state encoding',
      )
      const choices = v.literals ?? v.values
      if (choices && (v.kind !== 'boolean' || choices.length === 1)) {
        invariant = and(invariant, choices.map((x) => eq(['var', i], int(x))).reduce(or))
      }
    }
    for (const t of invariants) {
      annotation = at(t.node)
      const others = new Set(parameters(fn, true).slice(1))
      function ensureStateOnly(n: ts.Node) {
        if (
          ts.isIdentifier(n) &&
          others.has(n.text) &&
          !(ts.isPropertyAccessExpression(n.parent) && n.parent.name === n)
        )
          throw new Failure(n, 'INVALID_CONTRACT', 'Inductive @requires may only use the state parameter')
        n.forEachChild(ensureStateOnly)
      }
      ensureStateOnly(t.expr!)
      const predicate = expr(t.expr!, {
        ...initial,
        env: new Map([[stateName, shape]]),
        checker: t.checker!,
        path: invariant,
      })
      need(predicate.kind === 'boolean', t.node, 'Expected a state predicate', 'INVALID_CONTRACT')
      check({ ...initial, path: invariant }, present(predicate), t.node, 'NULLISH_BOOLEAN')
      invariant = and(invariant, predicate.x)
    }
    const base = checks.length
    checks.push({
      code: 'INVALID_INITIAL_STATE',
      phase: 'pre',
      source: at(start.node),
      goal: specialize(invariant, vector, start.node),
    })
    induction = { arity: vector.length, invariant, initial: vector, base, steps: [] }
    models.push(
      'Induction over every finite history of the total transition. Step witnesses are invariant states, not necessarily reachable.',
    )
  }
  annotation = undefined
  phase = 'post'
  const preCount = checks.length
  const entry = clone(initial, pre)
  // Keep an entry snapshot for postconditions. A single flat input is
  // sufficient to rule out untracked aliases through other parameters.
  const objects = [...env.entries()].filter(([, v]) => v.kind === 'record' || v.kind === 'array')
  if (frame) {
    for (const [name, root] of frame.roots) entry.env.set(name, root)
  } else if (kind === 'business' && !promises && !induction && objects.length === 1) {
    const [key, record] = objects[0]
    if (
      record.kind === 'record' &&
      record.tag === zero &&
      !record.sparse &&
      [...record.fields.values()].every((v) => v.x)
    ) {
      entry.env.set(key, { ...record, fields: new Map(record.fields), writableInput: true })
    }
  }
  const direct = unroll === undefined && kind === 'business' ? recurrence(fn, checker, step) : undefined
  need(
    !direct || !tags.some((t) => t.tag === 'assert'),
    fn,
    'Use explicit loop contracts or unroll when checking assertions',
  )
  const paths = direct
    ? [{ ...entry, completion: 'return' as const, value: instantiate(direct, [...env.values()], fn) }]
    : block(fn.body.statements, [entry])
  need(paths.length > 0, fn, 'No final paths', 'EMPTY_PROOF')
  for (const path of paths) {
    let s = path
    if (asyncTarget && path.completion === 'normal') s = { ...path, completion: 'return', value: absent(2) }
    if (s.completion === 'return' && s.value?.kind === 'promise') {
      need(asyncTarget, fn, 'Use an async target to check fulfillment')
      if (kind === 'business') {
        check(s, s.value.ok, fn, 'PROMISE_REJECTION')
        s = { ...s, path: and(s.path, s.value.ok), value: s.value.payload }
      }
    }
    if (kind === 'heapReachability' || kind === 'capacity') {
      const goal =
        kind === 'capacity' ? capacity(s.events, options.maxLive!) : unreachable(s, callbacks, fn, step)
      checks.push({
        phase,
        code: kind === 'capacity' ? 'CAPACITY_EXCEEDED' : 'OBJECT_RETAINED',
        source: at(fn),
        events: s.events,
        exit: s.completion,
        goal: implies(s.path, goal),
      })
    } else if (kind === 'resourceLifecycle') {
      const live = new Map()
      for (const event of s.events) {
        if (event.event === 'acquire') live.set(event.id, event.source)
        else live.delete(event.id)
      }
      const leak = live.values().next().value
      checks.push({
        phase,
        code: leak ? 'RESOURCE_LEAK' : 'RESOURCE_LIFECYCLE',
        source: leak ?? at(fn),
        events: s.events,
        exit: s.completion,
        goal: implies(s.path, ['released', s.events]),
      })
    } else if (kind === 'business') {
      check(s, s.completion === 'return' ? yes : no, fn, 'NO_NORMAL_RETURN')
      if (s.completion !== 'return') continue
      if (induction && shape) {
        const next = stateVector(shape, s.value!, fn)
        induction.steps.push({ path: s.path, next, goal: checks.length })
        checks.push({
          code: 'INVARIANT_STEP',
          phase,
          source: at(fn),
          goal: [
            'implies',
            induction.invariant,
            ['implies', s.path, specialize(induction.invariant, next, fn)],
          ],
        })
      }
      for (const tag of tags.filter((t) => t.tag === 'prove')) {
        const arrow = tag.expr!
        need(
          ts.isArrowFunction(arrow) &&
            !arrow.modifiers?.length &&
            !arrow.typeParameters?.length &&
            !arrow.type &&
            arrow.parameters.length === 1 &&
            ts.isIdentifier(arrow.parameters[0].name) &&
            !arrow.parameters[0].type &&
            !arrow.parameters[0].initializer &&
            !arrow.parameters[0].dotDotDotToken &&
            !arrow.parameters[0].questionToken &&
            !ts.isBlock(arrow.body),
          tag.node,
          'Use @prove output => booleanExpression',
          'INVALID_CONTRACT',
        )
        const binder = arrow.parameters[0].name.text
        need(!env.has(binder), tag.node, 'Result binding shadows an input parameter', 'INVALID_CONTRACT')
        const local = new Map(env)
        local.set(binder, s.value!)
        annotation = at(tag.node)
        const value = expr(arrow.body, { ...s, env: local, checker: tag.checker! })
        need(value.kind === 'boolean', tag.node, '@prove must return boolean', 'INVALID_CONTRACT')
        check(s, and(present(value), value.x), tag.node, 'CONTRACT_FAILED')
        annotation = undefined
      }
    }
  }
  if (kind === 'business')
    need(
      tags.some((t) => t.tag === 'prove'),
      fn,
      'Missing @prove',
      'INVALID_CONTRACT',
    )
  // Safety passes still validate the complete body. nullSafety also checks numeric
  // well-definedness, so passing cannot conceal a preceding arithmetic fault.
  if (kind === 'nullSafety' && checks.length === preCount)
    check({ ...initial, path: pre }, yes, fn, 'NULL_SAFETY')
  // The symbolic DAG is serialized as a tree. Bound its expanded size before
  // searching or printing, including repeated uses of the same local value.
  let remaining = 64000
  function measure(node: IR | Event[], depth = 0) {
    need(--remaining >= 0 && depth < 256, fn, 'Formula expansion budget exceeded', 'EXPANSION_LIMIT')
    for (const arg of node) if (Array.isArray(arg)) measure(arg as IR, depth + 1)
  }
  measure(domain)
  measure(pre)
  for (const { goal } of checks) measure(goal)
  if (induction) {
    for (const term of [...induction.initial, ...induction.steps.flatMap((s) => s.next)]) measure(term)
  }
  for (const r of recurrences) {
    measure(r.summary)
    for (const g of r.safety) measure(g)
    for (const c of r.cases) {
      measure(c.guard)
      if (Array.isArray(c.result)) measure(c.result)
      else {
        if (c.result.add) measure(c.result.add)
        for (const a of c.result.args) measure(a)
      }
    }
  }
  return { vars, domain, pre, checks, models, kind, induction, recurrences }

  function clone(s: State, condition: IR = yes): State {
    return {
      ...s,
      heap: new Map(s.heap),
      store: new Map(s.store),
      cells: new Map(s.cells),
      env: new Map(s.env),
      mutable: new Set(s.mutable),
      path: and(s.path, condition),
      events: [...s.events],
    }
  }
  function instantiate(r: Model['recurrences'][number], args: Value[], n: ts.Node) {
    need(args.length === r.arity, n, 'Tail call arity mismatch')
    const xs = args.map((a) => {
      need(a.kind === 'bigint' && a.tag === zero, n, 'Tail calls require non-null bigint arguments')
      return a.x
    })
    recurrences.push(r)
    models.push(
      'Unbounded recursion or loop. Lean checks a finite evaluation for all bigint arguments in the ideal unbounded stack model.',
    )
    return scalar(r.boolean ? 'boolean' : 'bigint', specialize(r.summary, xs, n))
  }
  function loopSummary(loop: ts.WhileStatement, ret: ts.Expression, s: State): State {
    const args = [...s.env.values()]
    need(
      args.length <= 32 && args.every((v) => v.kind === 'bigint' && v.tag === zero),
      loop,
      'Use --unroll for loops outside the bigint model',
      'UNSUPPORTED_CONTROL_FLOW',
    )
    const p = clone(s)
    const names = [...s.env.keys()]
    names.forEach((k, i) => p.env.set(k, scalar('bigint', ['var', i])))
    p.path = yes
    // Only total bigint operations on local registers in this lowering.
    // Restrict syntax before delegating to the normal symbolic evaluator.
    function validate(n: ts.Node) {
      if (ts.isIdentifier(n)) need(p.env.has(n.text), n, 'Loop summary requires local registers')
      if (ts.isBinaryExpression(n))
        need(!['/', '%'].includes(n.operatorToken.getText()), n, 'Use --unroll for partial operations')
      need(
        !ts.isCallExpression(n) &&
          !ts.isJsxElement(n) &&
          !ts.isJsxSelfClosingElement(n) &&
          !ts.isNewExpression(n) &&
          !ts.isArrowFunction(n) &&
          !ts.isPropertyAccessExpression(n) &&
          !ts.isElementAccessExpression(n) &&
          !ts.isNumericLiteral(n) &&
          !ts.isVariableStatement(n) &&
          !ts.isAsExpression(n) &&
          !ts.isTypeAssertion(n),
        n,
        'Use --unroll for other loop forms',
      )
      n.forEachChild(validate)
    }
    validate(loop)
    validate(ret)
    const start = checks.length
    const guard = truth(expr(loop.expression, p), loop.expression)
    const output = expr(ret, p)
    need(output.kind === 'bigint' && output.tag === zero, ret, 'Expected a bigint loop result')
    const body = ts.isBlock(loop.statement) ? loop.statement.statements : [loop.statement]
    for (const stmt of body) {
      need(ts.isExpressionStatement(stmt), stmt, 'Use --unroll for branching loops')
      update(stmt.expression, p)
    }
    const next = names.map((k) => p.env.get(k)!.x!)
    // No checks from the abstract registers may leak into the caller.
    const safety = checks.splice(start).map((c) => c.goal)
    need(!induction, loop, 'Use --unroll for loops inside state transitions')
    const r = summarize(
      [
        { guard, result: { args: next } },
        { guard: neg(guard), result: output.x },
      ],
      args.length,
      false,
      safety,
      loop,
    )
    return { ...s, completion: 'return', value: instantiate(r, args, loop) }
  }
  function block(statements: readonly ts.Statement[], states: State[]): State[] {
    for (const st of statements) {
      need(states.length <= 128, st, 'Too many control-flow paths', 'EXPANSION_LIMIT')
      if (!stack.length && kind === 'business') {
        for (const tag of tags.filter((t) => t.tag === 'assert' && t.node.parent.parent === st)) {
          annotation = at(tag.node)
          for (const path of states)
            if (path.completion === 'normal') {
              const v = expr(tag.expr!, { ...path, checker: tag.checker! })
              need(v.kind === 'boolean', st, 'Expected a boolean assertion')
              check(path, and(present(v), v.x), st, 'ASSERT_FAILED')
            }
          annotation = undefined
        }
      }
      const tail = statements.at(-1)
      if (
        unroll === undefined &&
        kind === 'business' &&
        ts.isWhileStatement(st) &&
        ts.isBlock(st.parent) &&
        (ts.isFunctionDeclaration(st.parent.parent) || ts.isArrowFunction(st.parent.parent)) &&
        st === statements.at(-2) &&
        tail &&
        ts.isReturnStatement(tail) &&
        tail.expression
      ) {
        need(!tags.some((t) => t.tag === 'assert'), st, 'Supply a loop invariant and rank for assertions')
        return states.map((s) => (s.completion === 'normal' ? loopSummary(st, tail.expression!, s) : s))
      }
      states = states.flatMap((s) => (s.completion === 'normal' ? statement(st, s) : [s]))
    }
    return states
  }
  function leaveScope(outer: State, p: State): State {
    const env = new Map(outer.env)
    for (const k of outer.mutable) env.set(k, p.env.get(k)!)
    return { ...p, env, cells: new Map(outer.cells), mutable: new Set(outer.mutable) }
  }
  function declare(n: ts.VariableDeclarationList, s: State) {
    need(n.flags & (ts.NodeFlags.Const | ts.NodeFlags.Let), n, 'Use const or let')
    for (const d of n.declarations) {
      need(ts.isIdentifier(d.name) && d.initializer, d, 'Use initialized identifier declarations')
      need(!s.env.has(d.name.text), d, 'Shadowed bindings are not supported')
      const value = expr(d.initializer, s)
      s.env.set(d.name.text, value)
      if (n.flags & ts.NodeFlags.Let) {
        s.mutable.add(d.name.text)
        s.cells!.set(d.name.text, ++nextCell)
        s.store!.set(nextCell, value)
      }
    }
  }
  // Standalone lexical calls can update shared cells. Project each exit back
  // by cell identity, never by a possibly shadowing caller name.
  function effectCall(n: ts.CallExpression, s: State, cb: Closure): State[] {
    need(
      !n.questionDotToken && !stack.length && !annotation && !promises && !induction,
      n,
      'Expected a direct synchronous cell update',
    )
    const names = parameters(cb.fn)
    need(
      n.arguments.length === names.length && cb.fn.body && ts.isBlock(cb.fn.body),
      n,
      'Expected a block callback',
    )
    const entry = clone(s)
    entry.env = captures(cb, s, n)
    entry.cells = new Map(cb.cells)
    entry.mutable = new Set(entry.cells.keys())
    names.forEach((name, i) => {
      entry.env.set(name, expr(n.arguments[i], s))
      entry.mutable.delete(name)
      entry.cells!.delete(name)
    })
    cellCall = cb.fn
    stack.push(cb.fn)
    const paths = block(cb.fn.body.statements, [entry])
    stack.pop()
    cellCall = undefined
    return paths.map((p) => {
      const exit = leaveScope(s, p)
      for (const [name, id] of s.cells ?? []) exit.env.set(name, p.store!.get(id)!)
      if (exit.completion === 'return') {
        exit.completion = 'normal'
        exit.value = undefined
      }
      return exit
    })
  }
  function update(n: ts.Expression, s: State) {
    const unary = ts.isPostfixUnaryExpression(n) || ts.isPrefixUnaryExpression(n)
    const op = unary
      ? ts.tokenToString(n.operator)
      : ts.isBinaryExpression(n)
        ? n.operatorToken.getText()
        : ''
    const left = unary ? n.operand : ts.isBinaryExpression(n) ? n.left : undefined
    if (!left || !op || !['++', '--', '+=', '-=', '='].includes(op)) {
      expr(n, s)
      return
    }
    let prev: Value
    let write: (value: Value) => void
    if (ts.isPropertyAccessExpression(left)) {
      const obj = expr(left.expression, s)
      need(
        obj.kind === 'record' &&
          (obj.fresh || obj.writableInput) &&
          !promises &&
          !annotation &&
          (!stack.length || (stack.length === 1 && stack[0] === cellCall)) &&
          !induction &&
          !obj.sparse &&
          obj.tag === zero,
        n,
        'Only direct writes to fresh plain records are modeled',
      )
      if (obj.writableInput && !frame)
        models.push(
          'The only object input is a writable flat record. Postcondition parameters denote entry snapshots. The returned value observes the exit store.',
        )
      const key = left.name.text
      const fields = new Map(s.heap?.get(obj.fields) ?? obj.fields)
      need(fields.has(key), n, 'Expected existing field')
      prev = fields.get(key)!
      if (frame && obj.writableInput) check(s, frame.allowed(obj.address!, key), n, 'FRAME_VIOLATION')
      write = (v) => {
        if (frame && obj.writableInput) return frame.write(s, obj.address!, key, v, n)
        fields.set(key, v)
        s.heap!.set(obj.fields, fields)
      }
      models.push(
        'Local record writes share storage across direct aliases. Each control-flow path has its own store.',
      )
    } else {
      need(ts.isIdentifier(left) && s.mutable.has(left.text), n, 'Only local let bindings can be updated')
      prev = s.env.get(left.text)!
      write = (v) => {
        s.env.set(left.text, v)
        s.store!.set(s.cells!.get(left.text)!, v)
      }
    }
    need(numeric(prev), n, 'Only numeric local updates are modeled')
    const right = ts.isBinaryExpression(n) ? expr(n.right, s) : scalar(prev.kind, int(1))
    need(numeric(right) && right.kind === prev.kind, n, 'Expected matching numbers')
    check(s, and(present(prev), present(right)), n, 'NULLISH_OPERAND')
    if (op === '=') {
      write(right)
      return
    }
    const [a, b, scale] = align(prev, right)
    const value: IR = [op.startsWith('+') ? '+' : '-', a, b]
    if (prev.kind === 'number') check(s, safe(value), n, 'UNSAFE_INTEGER')
    write({ ...scalar(prev.kind, value), scale })
  }
  function statement(n: ts.Statement, s: State): State[] {
    step(n)
    if (ts.isBlock(n)) {
      return block(n.statements, [clone(s)]).map((p) => leaveScope(s, p))
    }
    if (ts.isForOfStatement(n)) {
      const decl = n.initializer
      need(
        !n.awaitModifier &&
          ts.isVariableDeclarationList(decl) &&
          decl.flags & ts.NodeFlags.Const &&
          decl.declarations.length === 1,
        n,
        'Use for (const item of array)',
      )
      const name = decl.declarations[0].name
      need(ts.isIdentifier(name) && !s.env.has(name.text), n, 'Expected a fresh loop binding')
      const sequence = expr(n.expression, s)
      need(
        sequence.kind === 'array' && !sequence.opaque,
        n,
        'Iteration needs a tuple or an explicit length bound',
      )
      check(s, present(sequence), n, 'NULL_DEREFERENCE')
      let states = [s]
      const exits: State[] = []
      for (const [index, item] of sequence.items.entries()) {
        need(states.length <= 128, n, 'Too many loop paths', 'EXPANSION_LIMIT')
        states = states.flatMap((p) => {
          if (p.completion !== 'normal') return [p]
          const live: IR = sequence.size ? ['<', int(index), sequence.size] : yes
          if (sequence.size) exits.push(clone(p, neg(live)))
          const inner = clone(p, live)
          inner.env.set(name.text, item)
          return statement(n.statement, inner).flatMap((q) => {
            const after = leaveScope(p, q)
            if (q.completion === 'break') {
              exits.push({ ...after, completion: 'normal' })
              return []
            }
            if (after.completion === 'continue') after.completion = 'normal'
            return [after]
          })
        })
      }
      return [...states, ...exits]
    }
    if (ts.isWhileStatement(n) || ts.isForStatement(n)) {
      need(unroll !== undefined, n, 'Use --unroll N to prove the loop exits', 'UNSUPPORTED_CONTROL_FLOW')
      const loop = clone(s)
      if (ts.isForStatement(n) && n.initializer) {
        need(ts.isVariableDeclarationList(n.initializer), n, 'Expected loop-local initializer')
        declare(n.initializer, loop)
      }
      const out: State[] = []
      let active = [loop]
      for (let i = 0; i <= unroll; i++) {
        const next: State[] = []
        for (const p of active) {
          const test = ts.isWhileStatement(n) ? n.expression : n.condition
          const enter = test ? truth(expr(test, p), test) : yes
          out.push(leaveScope(s, clone(p, neg(enter))))
          if (i === unroll) {
            check(p, neg(enter), n, 'UNROLL_LIMIT')
            continue
          }
          for (const q of statement(n.statement, clone(p, enter))) {
            if (q.completion === 'continue') q.completion = 'normal'
            if (q.completion === 'break') {
              out.push(leaveScope(s, { ...q, completion: 'normal' }))
              continue
            }
            if (q.completion !== 'normal') out.push(leaveScope(s, q))
            else {
              if (ts.isForStatement(n) && n.incrementor) update(n.incrementor, q)
              next.push(q)
            }
          }
          need(next.length + out.length <= 128, n, 'Too many loop paths', 'EXPANSION_LIMIT')
        }
        active = next
      }
      return out
    }
    if (ts.isBreakStatement(n) || ts.isContinueStatement(n)) {
      need(!n.label, n, 'Labeled control flow is not modeled')
      return [{ ...s, completion: ts.isBreakStatement(n) ? 'break' : 'continue' }]
    }
    if (ts.isSwitchStatement(n)) {
      const value = expr(n.expression, s)
      const clauses = n.caseBlock.clauses
      let unmatched = yes
      const guards = clauses.map((c) => {
        if (ts.isDefaultClause(c)) return undefined
        const test = sameScalar(value, expr(c.expression, clone(s, unmatched)), c)
        const guard = and(unmatched, test)
        unmatched = and(unmatched, neg(test))
        return guard
      })
      const out: State[] = []
      if (!guards.includes(undefined)) out.push(clone(s, unmatched))
      for (const [i, g] of guards.entries()) {
        const body = clauses.slice(i).flatMap((c) => [...c.statements])
        for (const q of block(body, [clone(s, g ?? unmatched)])) {
          out.push(leaveScope(s, q.completion === 'break' ? { ...q, completion: 'normal' } : q))
        }
        need(out.length <= 128, n, 'Too many switch paths', 'EXPANSION_LIMIT')
      }
      return out
    }
    if (ts.isFunctionDeclaration(n)) {
      need(n.name && n.body && !s.env.has(n.name.text), n, 'Expected named local function')
      s.env.set(n.name.text, { kind: 'closure', fn: n, captures: new Map(s.env), cells: new Map(s.cells) })
      return [s]
    }
    if (ts.isVariableStatement(n)) {
      const d = n.declarationList.declarations[0]
      if (d?.initializer && ts.isAwaitExpression(d.initializer)) {
        need(
          n.declarationList.declarations.length === 1 &&
            ts.isIdentifier(d.name) &&
            !s.env.has(d.name.text) &&
            n.declarationList.flags & ts.NodeFlags.Const,
          n,
          'Use one const binding for await',
        )
        const [ok, bad] = settle(d.initializer, s)
        ok.env.set(d.name.text, ok.value!)
        ok.value = undefined
        return [ok, bad]
      }
      declare(n.declarationList, s)
      return [s]
    }
    if (ts.isReturnStatement(n)) {
      if (n.expression && ts.isAwaitExpression(n.expression)) {
        const [ok, bad] = settle(n.expression, s)
        ok.completion = 'return'
        return [ok, bad]
      }
      const value = n.expression ? expr(n.expression, s) : absent(2)
      need(
        value.kind !== 'handle' &&
          (value.kind !== 'closure' ||
            (!stack.length && !promises && (kind === 'business' || kind === 'heapReachability'))),
        n,
        'Escaping handles and closures are not modeled',
        'UNSUPPORTED_ESCAPE',
      )
      return [{ ...s, completion: 'return', value }]
    }
    if (ts.isThrowStatement(n)) {
      const value = expr(n.expression, s)
      need(
        value.kind !== 'handle' && value.kind !== 'closure',
        n,
        'Escaping values are not modeled',
        'UNSUPPORTED_ESCAPE',
      )
      return [{ ...s, completion: 'throw', value }]
    }
    if (ts.isIfStatement(n)) {
      const test = truth(expr(n.expression, s), n.expression)
      return [
        ...statement(n.thenStatement, clone(s, test)),
        ...(n.elseStatement ? statement(n.elseStatement, clone(s, neg(test))) : [clone(s, neg(test))]),
      ]
    }
    if (ts.isTryStatement(n)) {
      let first = statement(n.tryBlock, clone(s))
      const caught = n.catchClause
      if (caught) {
        const binding = caught.variableDeclaration?.name
        first = first.flatMap((p) => {
          if (p.completion !== 'throw') return [p]
          const entry = clone(p)
          entry.completion = 'normal'
          entry.value = undefined
          if (binding) {
            need(
              ts.isIdentifier(binding) && !entry.env.has(binding.text) && p.value,
              caught,
              'Use a binding-free catch for unknown rejection reasons',
            )
            entry.env.set(binding.text, p.value)
          }
          return statement(caught.block, entry).map((q) => leaveScope(p, q))
        })
      }
      if (!n.finallyBlock) return first
      return first.flatMap((previous) => {
        const clean = { ...previous, completion: 'normal' as const, value: undefined }
        return statement(n.finallyBlock!, clean).map((after) =>
          after.completion === 'normal'
            ? { ...after, completion: previous.completion, value: previous.value }
            : after,
        )
      })
    }
    if (ts.isExpressionStatement(n)) {
      if (ts.isAwaitExpression(n.expression)) {
        const [ok, bad] = settle(n.expression, s)
        ok.value = undefined
        return [ok, bad]
      }
      if (ts.isCallExpression(n.expression) && ts.isIdentifier(n.expression.expression)) {
        const cb = s.env.get(n.expression.expression.text)
        if (
          cb?.kind === 'closure' &&
          cb.fn.body &&
          ts.isBlock(cb.fn.body) &&
          !stack.length &&
          !promises &&
          !induction &&
          !annotation
        )
          return effectCall(n.expression, s, cb)
      }
      update(n.expression, s) // A discarded timer remains in the owner trace.
      return [s]
    }
    if (ts.isEmptyStatement(n)) return [s]
    throw new Failure(n, 'UNSUPPORTED_CONTROL_FLOW', 'Unmodeled statement ' + n.getText().slice(0, 100))
  }
  // Rejection is a throw at the await point. Returning a promise directly
  // instead adopts its outcome only after surrounding finally blocks run.
  function settle(n: ts.AwaitExpression, s: State): [State, State] {
    need(asyncTarget && !stack.length && !annotation, n, 'Await requires an async target')
    const value = expr(n.expression, s)
    need(value.kind === 'promise', n, 'Expected a modeled promise')
    return [
      { ...clone(s, value.ok), value: value.payload },
      { ...clone(s, neg(value.ok)), completion: 'throw', value: undefined },
    ]
  }
  function call(n: ts.CallExpression, s: State): Value {
    need(!(n.flags & ts.NodeFlags.OptionalChain), n, 'Optional calls are not modeled')
    if (ts.isPropertyAccessExpression(n.expression)) return method(n, n.expression, s)
    if (annotation && ts.isIdentifier(n.expression) && intrinsic(n.expression, s.checker)) {
      const name = n.expression.text,
        [a, b] = n.arguments
      if (name === 'old') {
        need(a, n, 'Expected one old() argument')
        const root = ts.isPropertyAccessExpression(a) ? a.expression : a
        need(
          n.arguments.length === 1 &&
            ts.isIdentifier(root) &&
            env.has(root.text) &&
            contractParameter(root, s.checker),
          n,
          'Use old(input) or old(input.field)',
        )
        return expr(a, { ...s, env })
      }
      need(
        (name === 'implies' || name === 'iff') && n.arguments.length === 2,
        n,
        'Unsupported specification operator',
      )
      const left = expr(a, s)
      need(left.kind === 'boolean', n, 'Expected boolean premise')
      check(s, present(left), n, 'NULLISH_BOOLEAN')
      const path = name === 'implies' ? clone(s, left.x) : s
      const right = expr(b, path)
      need(right.kind === 'boolean', n, 'Expected boolean conclusion')
      check(path, present(right), n, 'NULLISH_BOOLEAN')
      return scalar(
        'boolean',
        name === 'implies'
          ? implies(left.x, right.x)
          : and(implies(left.x, right.x), implies(right.x, left.x)),
      )
    }
    const args = n.arguments.map((a) => {
      // Callback closure creation is pure. Never execute target JavaScript.
      return expr(a, s)
    })
    if (ts.isIdentifier(n.expression)) {
      const name = n.expression.text,
        sym = symbol(s.checker, n.expression)
      const registered = Object.entries(options.resources ?? {}).find((pair) => pair.includes(name))
      if (registered) {
        need(!promises, n, 'External protocols require a synchronous owner')
        const d = sym?.valueDeclaration?.resolve()
        need(
          !annotation &&
            !stack.length &&
            !s.env.has(name) &&
            d &&
            ts.isFunctionDeclaration(d) &&
            d.name?.text === name &&
            d.getSourceFile().fileName === n.getSourceFile().fileName &&
            !d.body &&
            ts.isSourceFile(d.parent) &&
            !d.getSourceFile().isDeclarationFile &&
            d.modifiers?.some((m) => m.kind === ts.SyntaxKind.DeclareKeyword) &&
            sym?.declarations?.length === 1,
          n,
          'Use a unique ambient function declaration in a project source file',
        )
        need(
          ts.isVariableDeclaration(n.parent) || ts.isExpressionStatement(n.parent),
          n,
          'Use standalone resource calls',
        )
        const [acquire, release] = registered
        models.push(
          'Assumed external protocol ' +
            acquire +
            ' / ' +
            release +
            '. Acquisition succeeds synchronously with a fresh opaque handle. Release cannot throw, retains no data and is idempotent. No other effects.',
        )
        if (name === acquire) {
          need(!args.length, n, 'External acquisition requires zero arguments')
          const id = ++nextHandle
          s.events.push({ event: 'acquire', id, source: at(n) })
          return { kind: 'handle', tag: zero, id, release }
        }
        need(
          args.length === 1 && args[0].kind === 'handle' && args[0].release === release,
          n,
          'Expected a handle of the matching protocol',
        )
        s.events.push({ event: 'release', id: args[0].id, source: at(n) })
        return absent(2)
      }
      if (
        ['setInterval', 'clearInterval', 'setTimeout', 'clearTimeout'].includes(name) &&
        builtin(sym) &&
        !s.env.has(name)
      ) {
        need(
          kind !== 'business' && !stack.length && !promises,
          n,
          'Only synchronous local timer ownership is modeled',
          'UNSUPPORTED_EFFECT',
        )
        need(
          ts.isVariableDeclaration(n.parent) || ts.isExpressionStatement(n.parent),
          n,
          'Use standalone timer operations',
        )
        need(phase !== 'pre' && !annotation, n, 'Contract expressions must be pure')
        models.push(
          'DOM timers succeed atomically. Synchronous owner ends at return or throw. Callbacks run later. Clearing a timer removes that handle.',
        )
        if (name === 'setInterval' || name === 'setTimeout') {
          need(
            args.length === 2 &&
              args[0].kind === 'closure' &&
              args[1].kind === 'number' &&
              args[1].tag === zero,
            n,
            'Expected setInterval(() => {}, integerDelay)',
          )
          const cb = args[0].fn
          if (kind === 'nullSafety')
            need(
              cb.body && ts.isBlock(cb.body) && !cb.body.statements.length,
              n,
              'Timer callback null safety requires a scheduling model',
              'UNSUPPORTED_CALLBACK',
            )
          need(
            cb.parameters.length === 0 && !cb.modifiers?.length,
            n,
            'Expected a zero-argument synchronous callback',
            'UNSUPPORTED_CALLBACK',
          )
          const id = ++nextHandle
          s.events.push({ event: 'acquire', id, source: at(n) })
          callbacks.set(id, args[0])
          return { kind: 'handle', id, tag: zero, release: '#timer' }
        }
        need(
          args.length === 1 && args[0].kind === 'handle' && args[0].release === '#timer',
          n,
          'Expected a known timer handle',
        )
        s.events.push({ event: 'release', id: args[0].id, source: at(n) })
        return absent(2)
      }
    }
    let targetFn: FunctionNode, local: Map<string, Value>
    if (ts.isIdentifier(n.expression) && s.env.get(n.expression.text)?.kind === 'closure') {
      const closure = s.env.get(n.expression.text)!
      need(closure.kind === 'closure', n, 'Expected closure')
      targetFn = closure.fn
      local = captures(closure, s, n, s.deferred)
    } else if (ts.isParenthesizedExpression(n.expression) && ts.isArrowFunction(n.expression.expression)) {
      targetFn = n.expression.expression
      local = new Map(s.env)
    } else {
      need(
        ts.isIdentifier(n.expression) && !s.env.has(n.expression.text),
        n,
        'Expected a direct call to a named function',
        'UNSUPPORTED_CALL',
      )
      const sym = symbol(s.checker, n.expression)
      const d = sym?.valueDeclaration?.resolve()
      if (
        d &&
        ts.isVariableDeclaration(d) &&
        ts.isSourceFile(d.parent.parent.parent) &&
        d.parent.flags & ts.NodeFlags.Const &&
        d.initializer &&
        ts.isArrowFunction(d.initializer) &&
        !d.getSourceFile().isDeclarationFile
      ) {
        return invoke(n, s, d.initializer, new Map(), args)
      }
      need(
        d &&
          ts.isFunctionDeclaration(d) &&
          ts.isSourceFile(d.parent) &&
          d.body &&
          !d.getSourceFile().isDeclarationFile,
        n,
        'Call requires a static function implementation or local immutable closure',
        'UNSUPPORTED_CALL',
      )
      need(
        !annotation || !(d.getSourceFile().fileName === fn.getSourceFile().fileName && d.pos === fn.pos),
        n,
        'Recursive or self-referential target',
        'UNSUPPORTED_RECURSION',
      )
      targetFn = d
      local = new Map()
    }
    return invoke(n, s, targetFn, local, args)
  }
  function method(n: ts.CallExpression, access: ts.PropertyAccessExpression, s: State): Value {
    const receiver = access.expression,
      name = access.name.text
    if (ts.isIdentifier(receiver) && !s.env.has(receiver.text) && builtin(symbol(s.checker, receiver))) {
      if (receiver.text === 'Promise' && (name === 'all' || name === 'allSettled')) {
        const list = n.arguments[0]
        need(
          asyncTarget &&
            !annotation &&
            n.arguments.length === 1 &&
            ts.isArrayLiteralExpression(list) &&
            list.elements.length <= 32,
          n,
          'Use Promise.all with a short explicit list',
        )
        let ok = yes
        const items = list.elements.map((e) => {
          const item = expr(e, s)
          if (name === 'allSettled') {
            need(item.kind === 'promise', e, 'Expected a promise input')
            const status = merge(
              item.ok,
              { ...scalar('string', int(textId('fulfilled'))), size: int(9) },
              { ...scalar('string', int(textId('rejected'))), size: int(8) },
              e,
            )
            const value = merge(item.ok, item.payload, absent(2), e)
            return {
              kind: 'record' as const,
              tag: zero,
              fields: new Map<string, Value>([
                ['status', status],
                ['value', value],
              ]),
              sparse: true,
              partial: true,
            }
          }
          if (item.kind === 'promise') {
            ok = and(ok, item.ok)
            return item.payload
          }
          need(item.kind !== 'handle' && item.kind !== 'closure', e, 'Expected plain data')
          return item
        })
        return { kind: 'promise', ok, tag: zero, payload: { kind: 'array', tag: zero, items } }
      }
      const args = n.arguments.map((a) => expr(a, s))
      if (receiver.text === 'Promise' && ['resolve', 'reject'].includes(name)) {
        need(asyncTarget && args.length <= 1 && !annotation, n, 'Expected simple Promise construction')
        const payload = args[0] ?? absent(2)
        need(payload.kind !== 'closure' && payload.kind !== 'handle', n, 'Unsupported Promise payload')
        if (name === 'resolve' && payload.kind === 'promise') return payload
        return {
          kind: 'promise',
          tag: zero,
          ok: name === 'resolve' ? yes : no,
          payload: name === 'resolve' ? payload : absent(2),
        }
      }
      need(
        receiver.text === 'Math' && args.length > 0 && ['min', 'max', 'abs'].includes(name),
        n,
        'Unsupported built-in call',
      )
      const nums = args.map((a) => {
        need(a.kind === 'number', n, 'Expected number')
        check(s, present(a), n, 'NULLISH_OPERAND')
        return a
      })
      if (name === 'abs') {
        need(nums.length === 1, n, 'Expected one number')
        const a = nums[0]
        return { ...a, x: ite(['<', a.x, zero], ['-', zero, a.x], a.x) }
      }
      return nums.slice(1).reduce<Value>((a, b) => {
        need(a.kind === 'number', n, 'Expected number')
        const [l, r] = align(a, b)
        return merge([name === 'max' ? '>' : '<', l, r], a, b, n)
      }, nums[0])
    }
    const base = expr(receiver, s)
    const args = n.arguments.map((a) => expr(a, s))
    if (base.kind === 'record' && base.methods?.has(name)) {
      check(s, present(base), n, 'NULL_DEREFERENCE')
      return invoke(n, s, base.methods.get(name)!, new Map([['this', base]]), args)
    }
    function callback(index: number, values: Value[], path: IR, delayed = false) {
      const cb = args[index]
      need(
        cb?.kind === 'closure' && cb.fn.parameters.length <= values.length,
        n,
        'Expected a pure callback with supported arity',
      )
      const result = invoke(
        n,
        { ...clone(s, path), deferred: delayed || s.deferred },
        cb.fn,
        captures(cb, s, n, delayed || s.deferred),
        values.slice(0, cb.fn.parameters.length),
      )
      need(result.kind !== 'promise', n, 'Nested callback promises are not modeled')
      return result
    }
    if (base.kind === 'promise') {
      need(
        asyncTarget &&
          !annotation &&
          !stack.length &&
          ((name === 'then' && (args.length === 1 || args.length === 2)) ||
            (name === 'catch' && args.length === 1)),
        n,
        'Expected then or catch on a modeled promise',
      )
      const fulfilled = name === 'catch' ? base.payload : callback(0, [base.payload], base.ok, true)
      const recover = name === 'catch' || args.length === 2
      const payload = recover
        ? merge(base.ok, fulfilled, callback(args.length - 1, [], neg(base.ok), true), n)
        : fulfilled
      return { kind: 'promise', tag: zero, ok: recover ? yes : base.ok, payload }
    }
    need(
      base.kind === 'array' && !base.opaque && ['map', 'filter', 'reduce', 'some', 'every'].includes(name),
      n,
      'Expected a standard array method',
    )
    need(args.length === (name === 'reduce' ? 2 : 1), n, 'Use one callback and an initial value for reduce')
    check(s, present(base), n, 'NULL_DEREFERENCE')
    let result = args[1],
      count = zero,
      answer = name === 'every' ? yes : no
    const items: Value[] = []
    for (const [i, item] of base.items.entries()) {
      const index = scalar('number', int(i))
      const live: IR = base.size ? ['<', index.x, base.size] : yes
      const params = [item, index, base]
      if (name === 'reduce') {
        const next = callback(0, [result, ...params], live)
        result = live === yes ? next : merge(live, next, result, n)
      } else if (name === 'map') items.push(callback(0, params, live))
      else {
        const active = name === 'some' ? neg(answer) : name === 'every' ? answer : yes
        const keep = and(live, truth(callback(0, params, and(active, live)), n))
        if (name === 'some') answer = or(answer, keep)
        else if (name === 'every') answer = and(answer, or(neg(live), keep))
        else {
          // Insert each kept element at the previous prefix count. Unused
          // trailing slots can only be observed after a bounds obligation.
          for (let j = 0; j < i; j++) items[j] = merge(and(keep, eq(count, int(j))), item, items[j], n)
          items.push(item)
          count = ['+', count, ite(keep, int(1), zero)]
        }
      }
    }
    if (name === 'reduce') return result
    if (name === 'some' || name === 'every') return scalar('boolean', answer)
    return { kind: 'array', tag: zero, items, size: name === 'filter' ? count : base.size }
  }
  type Closure = Extract<Value, { kind: 'closure' }>
  function captures(cb: Closure, s: State, n: ts.Node, delayed = false) {
    const local = new Map(cb.captures)
    for (const [name, cell] of cb.cells ?? []) {
      const current = s.store?.get(cell)
      need(current, n, 'Missing captured storage')
      if (delayed) {
        function checkCapture(node: ts.Node) {
          need(
            !ts.isIdentifier(node) || node.text !== name,
            node,
            'Deferred callback may read a mutable cell',
          )
          node.forEachChild(checkCapture)
        }
        checkCapture(cb.fn.body!)
      }
      local.set(name, current)
    }
    return local
  }
  function invoke(
    n: ts.Node,
    s: State,
    targetFn: FunctionNode,
    local: Map<string, Value>,
    args: Value[],
  ): Value {
    if (
      unroll === undefined &&
      ts.isFunctionDeclaration(targetFn) &&
      ts.isSourceFile(targetFn.parent) &&
      kind === 'business'
    ) {
      const r = recurrence(targetFn, s.checker, step)
      if (r) return instantiate(r, args, n)
    }
    const same = (d: FunctionNode) =>
      d.pos === targetFn.pos && d.getSourceFile().fileName === targetFn.getSourceFile().fileName
    const depth = stack.filter(same).length + (same(fn as ts.FunctionDeclaration) ? 1 : 0)
    if (depth > 0) {
      need(unroll !== undefined, n, 'Recursive calls require --unroll N', 'UNSUPPORTED_RECURSION')
      if (depth > unroll) {
        check(s, no, n, 'UNROLL_LIMIT')
        // This placeholder is unreachable in a successful proof. A cutoff must
        // be discharged before any dependent result can be accepted.
        const type = targetFn.type?.kind
        if (type === ts.SyntaxKind.BooleanKeyword) return scalar('boolean', no)
        need(
          type === ts.SyntaxKind.NumberKeyword || type === ts.SyntaxKind.BigIntKeyword,
          n,
          'Recursive functions require an explicit scalar return type',
        )
        return scalar(type === ts.SyntaxKind.NumberKeyword ? 'number' : 'bigint', zero)
      }
    }
    need(stack.length < 64, n, 'Call expansion too deep', 'EXPANSION_LIMIT')
    const params = parameters(targetFn, false, true)
    need(params.length === args.length, n, 'Call arity must match parameters')
    need(
      args.every((a) => a.kind !== 'handle'),
      n,
      'Resource ownership transfer is not modeled',
    )
    params.forEach((p, i) => local.set(p, args[i]))
    const invoked = {
      ...s,
      cells: new Map<string, number>(),
      store: new Map(s.store),
      mutable: new Set<string>(),
      env: local,
      completion: 'normal' as const,
      events: [],
    }
    stack.push(targetFn)
    let value: Value
    need(targetFn.body, n, 'Expected implementation body')
    if (!ts.isBlock(targetFn.body)) value = expr(targetFn.body, invoked)
    else {
      const paths = block(targetFn.body.statements, [invoked])
      need(
        paths.length > 0 && paths.every((p) => p.completion === 'return' && p.events.length === 0),
        n,
        'Helper function must return normally on every path',
      )
      value = paths.at(-1)!.value!
      for (let i = paths.length - 2; i >= 0; i--) value = merge(paths[i].path, paths[i].value!, value, n)
    }
    stack.pop()
    need(value.kind !== 'closure' && value.kind !== 'handle', n, 'Escaping function values are not modeled')
    return value
  }
}
