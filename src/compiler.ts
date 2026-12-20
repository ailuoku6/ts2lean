import type { Checker, Symbol } from 'typescript/unstable/sync'
import type { Kind, Model, Target, Check, State, IR, Value, FunctionNode, Event } from './types.js'
import type { Source } from './public-types.js'
import * as ts from 'typescript/unstable/ast'
import { at, Failure, requireModel as need } from './project.js'
import { inputs, parameters, absent, merge, present, truth, symbol } from './values.js'
import { expressions } from './expressions.js'
import { zero, yes, no, and, neg, implies } from './logic.js'

const builtin = (s: Symbol | undefined) =>
  s?.declarations?.length && s.declarations.every((d) => /\/lib\.[^/]+\.d\.ts$/.test(d.path))
export function compile(target: Target, checker: Checker, kind: Kind = 'business'): Model {
  const { fn, tags } = target
  if (target.error) throw new Failure(fn, 'UNSUPPORTED_TARGET', target.error)
  if (target.invalid) throw new Failure(fn, 'INVALID_CONTRACT', target.invalid)
  need(ts.isFunctionDeclaration(fn) && fn.body, fn, 'Expected a function body')
  const { vars, env, domain } = inputs(fn, checker)
  const checks: Check[] = [],
    models = [
      'Typed inputs. number is a finite safe integer. bigint has ideal unbounded storage.',
      'Records are immutable plain data without accessors, proxies, prototype lookup or observable identity.',
      'Modules have completed initialization. Static helper bindings refer to their declared implementations. No external mutation during synchronous execution.',
    ]
  let phase: 'pre' | 'post' = 'pre'
  let annotation: Source | undefined
  let pre: IR = yes,
    budget = 4096,
    nextHandle = 0
  const stack: FunctionNode[] = []
  function step(n: ts.Node) {
    need(--budget >= 0, n, 'Expansion budget exceeded', 'EXPANSION_LIMIT')
  }
  function check(s: State, condition: IR, node: ts.Node, code: string) {
    checks.push({ phase, code, source: annotation ?? at(node), goal: implies(s.path, condition) })
  }
  const expr = expressions(check, call, step)
  const initial: State = { env, checker, path: yes, completion: 'normal' as const, events: [] }
  for (const tag of tags.filter((t) => t.tag === 'requires')) {
    annotation = at(tag.node)
    const value = expr(tag.expr!, { ...initial, checker: tag.checker!, path: pre })
    need(value.kind === 'boolean', tag.node, '@requires must return boolean', 'INVALID_CONTRACT')
    check({ ...initial, path: pre }, present(value), tag.node, 'NULLISH_BOOLEAN')
    pre = and(pre, value.x)
  }
  annotation = undefined
  phase = 'post'
  const preCount = checks.length
  const paths = block(fn.body.statements, [clone(initial, pre)])
  need(paths.length > 0, fn, 'No final paths', 'EMPTY_PROOF')
  for (const s of paths) {
    if (kind === 'resourceLifecycle') {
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
  return { vars, domain, pre, checks, models, kind }

  function clone(s: State, condition: IR = yes): State {
    return { ...s, env: new Map(s.env), path: and(s.path, condition), events: [...s.events] }
  }
  function block(statements: readonly ts.Statement[], states: State[]): State[] {
    for (const st of statements) {
      need(states.length <= 128, st, 'Too many control-flow paths', 'EXPANSION_LIMIT')
      states = states.flatMap((s) => (s.completion === 'normal' ? statement(st, s) : [s]))
    }
    return states
  }
  function statement(n: ts.Statement, s: State): State[] {
    step(n)
    if (ts.isBlock(n)) {
      const outer = new Map(s.env)
      const paths = block(n.statements, [clone(s)])
      // No assignment syntax is accepted. Block declarations cannot escape.
      return paths.map((p) => ({ ...p, env: outer }))
    }
    if (ts.isVariableStatement(n)) {
      need(n.declarationList.flags & (ts.NodeFlags.Const | ts.NodeFlags.Let), n, 'Use const or let')
      for (const d of n.declarationList.declarations) {
        need(ts.isIdentifier(d.name) && d.initializer, d, 'Use initialized identifier declarations')
        need(!s.env.has(d.name.text), d, 'Shadowed bindings are not supported')
        const value = expr(d.initializer, s)
        s.env.set(d.name.text, value)
      }
      return [s]
    }
    if (ts.isReturnStatement(n)) {
      const value = n.expression ? expr(n.expression, s) : absent(2)
      need(
        value.kind !== 'handle' && value.kind !== 'closure',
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
      need(!n.catchClause, n, 'catch is not modeled')
      const first = statement(n.tryBlock, clone(s))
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
      expr(n.expression, s) // A discarded timer remains in the owner trace.
      return [s]
    }
    if (ts.isEmptyStatement(n)) return [s]
    throw new Failure(n, 'UNSUPPORTED_CONTROL_FLOW', 'Unmodeled statement ' + n.getText().slice(0, 100))
  }
  function call(n: ts.CallExpression, s: State): Value {
    need(!n.questionDotToken, n, 'Optional calls are not modeled')
    const args = n.arguments.map((a) => {
      // Callback closure creation is pure. Never execute target JavaScript.
      return expr(a, s)
    })
    if (ts.isIdentifier(n.expression)) {
      const name = n.expression.text,
        sym = symbol(s.checker, n.expression)
      if (['setInterval', 'clearInterval'].includes(name) && builtin(sym)) {
        need(
          kind !== 'business' && !stack.length,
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
          'Standard DOM setInterval succeeds atomically. Synchronous owner ends at return or throw. Callbacks run outside this scope. clearInterval removes that handle.',
        )
        if (name === 'setInterval') {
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
              ts.isBlock(cb.body) && !cb.body.statements.length,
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
          return { kind: 'handle', id, tag: zero }
        }
        need(args.length === 1 && args[0].kind === 'handle', n, 'clearInterval must receive a known handle')
        s.events.push({ event: 'release', id: args[0].id, source: at(n) })
        return absent(2)
      }
    }
    let targetFn: FunctionNode, local: Map<string, Value>
    if (ts.isIdentifier(n.expression) && s.env.get(n.expression.text)?.kind === 'closure') {
      const closure = s.env.get(n.expression.text)!
      need(closure.kind === 'closure', n, 'Expected closure')
      targetFn = closure.fn
      local = new Map(closure.captures)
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
        !(d.getSourceFile().fileName === fn.getSourceFile().fileName && d.pos === fn.pos),
        n,
        'Recursive or self-referential target',
        'UNSUPPORTED_RECURSION',
      )
      targetFn = d
      local = new Map()
    }
    need(
      !stack.includes(targetFn) && stack.length < 16,
      n,
      'Recursive calls need inductive semantics',
      'UNSUPPORTED_RECURSION',
    )
    const params = parameters(targetFn)
    need(params.length === args.length, n, 'Call arity must match parameters')
    need(
      args.every((a) => a.kind !== 'handle'),
      n,
      'Resource ownership transfer is not modeled',
    )
    params.forEach((p, i) => local.set(p, args[i]))
    const invoked = { ...s, env: local, completion: 'normal' as const, events: [] }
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
