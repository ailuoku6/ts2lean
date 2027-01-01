import * as ts from 'typescript/unstable/ast'
import type { Checker } from 'typescript/unstable/sync'
import type { Term, Trace } from '../src/protocol/program.js'
import { requireModel as need } from './project.js'
import { span, symbol } from './bind.js'
import { standard } from './builtins.js'

type Env = Map<string, Term>
type Handle = { id: number; release: string }
type State = { handles: Map<ts.Node, Handle>; refs: Map<ts.Node, boolean>; events: Trace['events'] }
type Exit = Trace['exit']
type Resume = (s: State, exit: Exit, retains: boolean) => Term

// Project an immutable, local ownership graph. Branches copy the trace
// prefix. No unknown call, write or callback capture can disappear here.
export function ownership(
  fn: ts.FunctionDeclaration,
  checker: Checker,
  env: Env,
  expr: (x: ts.Expression, s: Env, c: Checker) => Term,
  protocols: Record<string, string>,
  target?: string,
) {
  const init: State = { handles: new Map(), refs: new Map(), events: [] }
  const source = span(fn)
  let budget = 1024,
    serial = 0
  for (const p of fn.parameters) init.refs.set(p, p.name.getText() === target)
  if (target) {
    const type = env.get(target)?.sort
    need(
      typeof type === 'object' && 'fields' in type && !type.nullable,
      fn,
      'Expected a non-null data record',
    )
  }
  const declaration = (x: ts.Identifier) => symbol(checker, x)?.valueDeclaration?.resolve()
  function retains(x: ts.Expression, s: State): boolean {
    if (ts.isIdentifier(x)) {
      const d = declaration(x)
      need(d && s.refs.has(d), x, 'Unresolved or late reference')
      return s.refs.get(d)!
    }
    if (ts.isParenthesizedExpression(x)) return retains(x.expression, s)
    if (ts.isObjectLiteralExpression(x))
      return x.properties
        .map((p) => {
          if (ts.isSpreadAssignment(p)) {
            need(
              ts.isIdentifier(p.expression) && p.expression.text === target && retains(p.expression, s),
              p,
              'Expected a shallow copy of the input',
            )
            return false
          }
          need(
            (ts.isPropertyAssignment(p) || ts.isShorthandPropertyAssignment(p)) &&
              ts.isIdentifier(p.name) &&
              p.name.text !== '__proto__',
            p,
            'Expected a data field',
          )
          return retains(ts.isPropertyAssignment(p) ? p.initializer : p.name, s)
        })
        .includes(true)
    if (ts.isArrayLiteralExpression(x)) return x.elements.map((v) => retains(v, s)).includes(true)
    const v = expr(x, env, checker)
    need(
      typeof v.sort === 'string' && (v.kind === 'literal' || (v.kind === 'field' && v.a.kind === 'variable')),
      x,
      'Unmodeled reference or effect',
    )
    return false
  }
  function capture(cb: ts.ArrowFunction, s: State) {
    if (!target) return false
    if (ts.isBlock(cb.body) && !cb.body.statements.length) return false
    let x = cb.body
    while (ts.isPropertyAccessExpression(x)) x = x.expression
    need(ts.isIdentifier(x), x, 'Unmodeled callback capture')
    return retains(x, s)
  }
  function call(x: ts.CallExpression, s: State, acquire: boolean) {
    const id = x.expression
    need(
      ts.isIdentifier(id) && !x.questionDotToken && !x.typeArguments,
      x,
      'Expected direct ownership operation',
    )
    const name = id.text,
      d = declaration(id)
    const timer = ['setInterval', 'setTimeout', 'clearInterval', 'clearTimeout'].includes(name)
    if (timer) need(standard(checker, id), x, 'Expected a standard timer')
    else
      need(
        d && ts.isFunctionDeclaration(d) && !d.body && d.parent === fn.parent && d.name?.text === name,
        x,
        'Expected a declared external protocol',
      )
    const release = timer
      ? name.startsWith('set')
        ? '#timer'
        : undefined
      : Object.hasOwn(protocols, name)
        ? protocols[name]
        : undefined
    const site = span(x)
    if (release) {
      let captured = false
      if (timer) {
        const [cb, delay] = x.arguments
        need(
          x.arguments.length === 2 &&
            ts.isArrowFunction(cb) &&
            !cb.modifiers?.length &&
            !cb.parameters.length &&
            ts.isNumericLiteral(delay) &&
            Number.isSafeInteger(Number(delay.text)),
          x,
          'Expected a timer callback and an integer delay',
        )
        captured = capture(cb, s)
      } else need(!x.arguments.length, x, 'Expected a nullary acquisition')
      const handle = { id: ++serial, release }
      s.events.push({ event: 'acquire', id: handle.id, source: site, captured })
      return handle
    }
    const arg = x.arguments[0]
    need(!acquire && x.arguments.length === 1 && ts.isIdentifier(arg), x, 'Expected one handle')
    const handle = s.handles.get(declaration(arg)!)
    need(handle && handle.release === (timer ? '#timer' : name), x, 'Wrong release operation')
    s.events.push({ event: 'release', id: handle.id, source: site })
  }
  const body = (x: ts.Statement) => (ts.isBlock(x) ? x.statements : [x])
  function run(stmts: readonly ts.Statement[], s: State, resume: Resume): Term {
    need(--budget >= 0, fn, 'Ownership expansion limit', 'EXPANSION_LIMIT')
    const [st, ...rest] = stmts
    if (!st) return resume(s, 'normal', false)
    const next: Resume = (state, exit, v) =>
      exit === 'normal' ? run(rest, state, resume) : resume(state, exit, v)
    if (ts.isBlock(st)) return run(st.statements, s, next)
    if (ts.isEmptyStatement(st)) return run(rest, s, resume)
    if (ts.isVariableStatement(st)) {
      need(
        st.declarationList.flags & ts.NodeFlags.Const && !(st.declarationList.flags & ts.NodeFlags.Using),
        st,
        'Expected immutable handle',
      )
      for (const d of st.declarationList.declarations) {
        const x = d.initializer
        need(ts.isIdentifier(d.name) && x, d, 'Expected initialized local')
        const handle = ts.isCallExpression(x)
          ? call(x, s, true)
          : ts.isIdentifier(x)
            ? s.handles.get(declaration(x)!)
            : undefined
        if (handle) s.handles.set(d, handle)
        else s.refs.set(d, retains(x, s))
      }
    } else if (ts.isExpressionStatement(st) && ts.isCallExpression(st.expression))
      call(st.expression, s, false)
    else if (ts.isIfStatement(st)) {
      const test = expr(st.expression, env, checker)
      need(test.sort === 'Bool', st, 'Expected boolean guard')
      const copy = () => ({ handles: new Map(s.handles), refs: new Map(s.refs), events: s.events.slice() })
      return {
        kind: 'if',
        test,
        yes: run(body(st.thenStatement), copy(), next),
        no: run(st.elseStatement ? body(st.elseStatement) : [], copy(), next),
        split: true,
        sort: 'Bool',
        site: span(st),
      }
    } else if (ts.isTryStatement(st)) {
      const cleanup = st.finallyBlock?.statements
      const handler = st.catchClause
      const leave: Resume = (state, exit, v) =>
        cleanup
          ? run(cleanup, state, (q, k, w) => (k === 'normal' ? next(q, exit, v) : next(q, k, w)))
          : next(state, exit, v)
      return run(st.tryBlock.statements, s, (state, exit, v) => {
        if (exit !== 'throw' || !handler) return leave(state, exit, v)
        const d = handler.variableDeclaration
        if (d) {
          need(ts.isIdentifier(d.name), d, 'Expected plain catch variable')
          state.refs.set(d, v)
        }
        return run(handler.block.statements, state, leave)
      })
    } else if (ts.isReturnStatement(st) || ts.isThrowStatement(st)) {
      if (st.expression && ts.isConditionalExpression(st.expression)) {
        const x = st.expression
        const test = expr(x.condition, env, checker)
        need(test.sort === 'Bool', x, 'Expected boolean exit guard')
        const exit = ts.isReturnStatement(st) ? 'return' : 'throw'
        const arm = (value: ts.Expression) =>
          resume(
            { handles: new Map(s.handles), refs: new Map(s.refs), events: s.events.slice() },
            exit,
            retains(value, s),
          )
        return {
          kind: 'if',
          test,
          yes: arm(x.whenTrue),
          no: arm(x.whenFalse),
          split: true,
          sort: 'Bool',
          site: span(st),
        }
      }
      return resume(
        s,
        ts.isReturnStatement(st) ? 'return' : 'throw',
        !!st.expression && retains(st.expression, s),
      )
    } else need(false, st, 'Unsupported ownership statement')
    return run(rest, s, resume)
  }
  return run(fn.body!.statements, init, (s, exit, retains) => ({
    kind: 'trace',
    site: source,
    sort: 'Bool',
    trace: { events: s.events, exit, retains },
  }))
}
