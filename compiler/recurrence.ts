import * as ts from 'typescript/unstable/ast'
import type { Checker } from 'typescript/unstable/sync'
import { flag, type Term, type Sort, type Iteration } from '../src/protocol/program.js'
import { symbol, span } from './bind.js'
import { requireModel as need } from './project.js'

// Normalize a guarded self-call to one simultaneous register update.
// An additive fold gets a fresh accumulator. This transformation only
// applies to total, pure bigint expressions, enforced by the proof plan.
export function tailCall(
  fn: ts.FunctionDeclaration,
  checker: Checker,
  args: Sort[],
  names: string[],
  expr: (n: ts.Expression, env: Map<string, Term>, checker: Checker) => Term,
) {
  if (
    !fn.body ||
    !args.length ||
    args.length > 11 ||
    !args.every((s) => s === 'Int') ||
    !fn.type ||
    ![ts.SyntaxKind.BigIntKeyword, ts.SyntaxKind.BooleanKeyword].includes(fn.type.kind)
  )
    return
  const [first, last] = fn.body.statements
  const ret = (n: ts.Statement | undefined) => {
    if (n && ts.isBlock(n) && n.statements.length === 1) n = n.statements[0]
    return n && ts.isReturnStatement(n) ? n.expression : undefined
  }
  let test: ts.Expression, stop: ts.Expression | undefined, next: ts.Expression | undefined
  if (
    first &&
    ts.isReturnStatement(first) &&
    first.expression &&
    ts.isConditionalExpression(first.expression) &&
    fn.body.statements.length === 1
  ) {
    test = first.expression.condition
    stop = first.expression.whenTrue
    next = first.expression.whenFalse
  } else if (first && ts.isIfStatement(first) && !first.elseStatement && fn.body.statements.length === 2) {
    test = first.expression
    stop = ret(first.thenStatement)
    next = ret(last)
  } else return
  if (!stop || !next) return
  const add =
    ts.isBinaryExpression(next) && next.operatorToken.kind === ts.SyntaxKind.PlusToken ? next : undefined
  const call = add ? add.right : next
  if (
    !ts.isCallExpression(call) ||
    !ts.isIdentifier(call.expression) ||
    symbol(checker, call.expression)?.valueDeclaration?.resolve() !== fn
  )
    return
  need(
    !call.questionDotToken && !call.typeArguments && call.arguments.length === args.length,
    call,
    'Expected direct tail recursion',
  )
  const initial = args.map((sort, i): Term => ({ kind: 'variable', text: 'x' + i, sort }))
  if (add) initial.push({ kind: 'literal', sort: 'Int', text: '0' })
  const sort: Sort = initial.length === 1 ? 'Int' : { fields: initial.map((_, i) => ['r' + i, 'Int']) }
  const pack = (values: Term[]): Term => (values.length === 1 ? values[0] : { kind: 'record', sort, values })
  const state: Term = { kind: 'variable', sort, text: 'state' }
  const at = (i: number): Term => (initial.length === 1 ? state : { kind: 'field', sort: 'Int', a: state, i })
  const env = new Map(names.map((name, i) => [name, at(i)]))
  const go = (e: ts.Expression) => expr(e, env, checker)
  const testTerm = go(test)
  const updates = call.arguments.map(go)
  let exit = go(stop)
  need(
    testTerm.sort === 'Bool' &&
      updates.every((v) => v.sort === 'Int') &&
      exit.sort === (fn.type.kind === ts.SyntaxKind.BigIntKeyword ? 'Int' : 'Bool'),
    fn,
    'Invalid recurrence types',
  )
  if (add) {
    const value = go(add.left)
    need(value.sort === 'Int' && exit.sort === 'Int', add, 'Expected additive bigint fold')
    const plus = (b: Term): Term => ({ kind: 'binary', sort: 'Int', op: '+', a: at(args.length), b })
    updates.push(plus(value))
    exit = exit.kind === 'literal' && exit.text === '0' ? at(args.length) : plus(exit)
  }
  const iteration: Iteration = {
    kind: 'tail',
    infer: true,
    start: pack(initial),
    step: pack(updates),
    guard: { kind: 'if', sort: 'Bool', test: testTerm, yes: flag(false), no: flag(true), site: span(test) },
  }
  return { exit, iteration }
}
