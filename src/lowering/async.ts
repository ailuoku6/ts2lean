import * as ts from 'typescript/unstable/ast'
import type { Checker } from 'typescript/unstable/sync'
import { same, flag, type Sort, type Term } from '../core/program.js'
import { requireModel as need } from '../project.js'
import { parameters, span } from './bind.js'
import { absent } from './data.js'
import { standard } from './builtins.js'

type Scope = Map<string, Term>
type Success = (value: Term) => Term
type Failure = (sort: Sort) => Term
interface Context {
  resume: (state: Scope) => Term
  complete: Success
  reject: (failure: Term, awaited: boolean) => Term
  resolved: WeakSet<Term>
  deferred: (body: () => Term) => Term
  checker: Checker
  scope: Scope
  expr: (n: ts.Expression, s: Scope, c: Checker) => Term
  named: (t: Term, d: ts.Node) => Term
  strict: (value: Term, k: Success) => Term
  fresh: () => string
  block: (stmts: readonly ts.Statement[], scope: Scope) => Term
}
function dummy(sort: Sort, n: ts.Node): Term {
  need(typeof sort === 'string', n, 'Expected a scalar settled result')
  return { kind: 'literal', text: sort === 'Bool' ? 'false' : sort === 'Text' ? '' : '0', sort }
}

// Only stable, already-settled inputs are modeled. Handlers are inlined on
// their own edge. Evaluation of the list itself precedes any suspension.
export function asyncStep(first: ts.Statement, ctx: Context): Term | undefined {
  const { checker: c, scope, expr, named, strict, fresh, block, resume, complete, reject, resolved } = ctx
  const binding =
    ts.isVariableStatement(first) &&
    first.declarationList.flags & ts.NodeFlags.Const &&
    !(first.declarationList.flags & ts.NodeFlags.Using) &&
    first.declarationList.declarations.length === 1
      ? first.declarationList.declarations[0]
      : undefined
  const discard = ts.isExpressionStatement(first) && ts.isAwaitExpression(first.expression)
  const value = binding
    ? binding.initializer
    : ts.isReturnStatement(first) || discard
      ? first.expression
      : undefined
  if (!value) return
  const awaited = ts.isAwaitExpression(value)
  const n = awaited ? value.expression : value
  function resolvedValue(x: ts.Expression) {
    if (!ts.isIdentifier(x)) return
    const term = scope.get(x.text)
    return term && resolved.has(term) ? term : undefined
  }
  const save = (binding: ts.VariableDeclaration, v: Term, alias = false) => {
    need(
      ts.isIdentifier(binding.name) && !scope.has(binding.name.text),
      binding,
      'Expected fresh await result',
    )
    const key = binding.name.text
    return strict(v, (ref) => {
      if (alias) resolved.add(ref)
      return resume(new Map(scope).set(key, named(ref, binding)))
    })
  }
  if (!awaited && binding) {
    if (
      ts.isCallExpression(n) &&
      ts.isPropertyAccessExpression(n.expression) &&
      n.expression.name.text === 'resolve' &&
      standard(c, n.expression.name) &&
      ts.isIdentifier(n.expression.expression) &&
      n.expression.expression.text === 'Promise' &&
      standard(c, n.expression.expression) &&
      !(n.flags & ts.NodeFlags.OptionalChain) &&
      n.arguments.length === 1
    ) {
      const arg = expr(n.arguments[0], scope, c)
      return save(binding, arg, typeof arg.sort === 'string')
    }
    return
  }
  if (!awaited && !resolvedValue(n)) {
    if (ts.isIdentifier(n)) {
      const s = scope.get(n.text)?.sort
      if (!s || typeof s === 'string' || !('promise' in s)) return
    } else if (
      !ts.isCallExpression(n) ||
      !ts.isPropertyAccessExpression(n.expression) ||
      !['resolve', 'reject', 'then', 'catch', 'all', 'allSettled'].includes(n.expression.name.text)
    )
      return
  }
  const fail: Failure = (sort) =>
    reject(
      {
        kind: 'assert',
        condition: flag(false),
        code: 'PROMISE_REJECTION',
        body: dummy(sort, n),
        sort,
        site: span(n),
      },
      awaited,
    )
  const done: Success = (v) =>
    discard ? strict(v, () => resume(scope)) : binding ? save(binding, v) : complete(v)
  const callback = (node: ts.Expression, x?: Term) => {
    need(
      ts.isArrowFunction(node) && parameters(node).length <= (x ? 1 : 0),
      node,
      'Expected a synchronous scalar callback',
    )
    const local = new Map(scope)
    const p = node.parameters[0]
    if (p && x) local.set(p.name.getText(), named(x, p))
    const v = ctx.deferred(() =>
      ts.isBlock(node.body) ? block(node.body.statements, local) : expr(node.body, local, c),
    )
    need(typeof v.sort === 'string', node, 'Cannot assimilate a callback result')
    return v
  }
  function settle(a: Term, yes: Success, no: Failure): Term {
    need(typeof a.sort === 'object' && 'promise' in a.sort, n, 'Expected a settled Promise')
    const name = fresh()
    const success = yes({ kind: 'variable', text: name, sort: a.sort.promise })
    const failed = no(success.sort)
    need(same(success.sort, failed.sort), n, 'Settlement arms require matching types')
    return { kind: 'settle', a, name, yes: success, no: failed, sort: success.sort, site: span(n) }
  }
  function chain(x: ts.Expression, ok: Success, err: Failure): Term {
    const fulfilled = resolvedValue(x)
    if (fulfilled) return ok(fulfilled)
    if (ts.isCallExpression(x) && ts.isPropertyAccessExpression(x.expression)) {
      const method = x.expression
      const op = method.name.text
      need(
        standard(c, method.name) && !(x.flags & ts.NodeFlags.OptionalChain),
        x,
        'Expected a standard Promise method',
      )
      if (op === 'then' || op === 'catch') {
        need(
          x.arguments.length === 1 || (op === 'then' && x.arguments.length === 2),
          x,
          'Unsupported Promise callback arity',
        )
        const success = op === 'then' ? x.arguments[0] : undefined
        const failed = x.arguments[op === 'then' ? 1 : 0]
        return chain(
          method.expression,
          success ? (v) => strict(callback(success, v), ok) : ok,
          failed ? () => strict(callback(failed), ok) : err,
        )
      }
      need(
        ts.isIdentifier(method.expression) &&
          method.expression.text === 'Promise' &&
          standard(c, method.expression) &&
          (x.arguments.length === 1 || (!x.arguments.length && (op === 'resolve' || op === 'reject'))),
        x,
        'Expected native Promise operation',
      )
      const arg = x.arguments[0]
      if (op === 'resolve') {
        const a = arg ? (resolvedValue(arg) ?? expr(arg, scope, c)) : absent(2, 'Int', x)
        return typeof a.sort === 'object' && 'promise' in a.sort ? settle(a, ok, err) : strict(a, ok)
      }
      if (op === 'reject') {
        const reason = arg ? expr(arg, scope, c) : flag(false)
        return strict(reason, () => err(reason.sort))
      }
      need(
        (op === 'all' || op === 'allSettled') &&
          ts.isArrayLiteralExpression(arg) &&
          arg.elements.length <= 32,
        x,
        'Expected an explicit Promise list',
      )
      if (!arg.elements.length) return ok({ kind: 'array', sort: { list: 'Int' }, values: [] })
      const rejected = new Set<number>()
      const items = arg.elements.map((item, index) => {
        const fulfilled = resolvedValue(item)
        if (fulfilled) return fulfilled
        if (
          ts.isCallExpression(item) &&
          ts.isPropertyAccessExpression(item.expression) &&
          ['resolve', 'reject'].includes(item.expression.name.text) &&
          standard(c, item.expression.name) &&
          ts.isIdentifier(item.expression.expression) &&
          item.expression.expression.text === 'Promise' &&
          standard(c, item.expression.expression) &&
          item.arguments.length <= 1
        ) {
          if (item.expression.name.text === 'reject') rejected.add(index)
          const v = item.arguments[0]
          if (!v) {
            need(rejected.has(index), item, 'Expected an explicit list payload')
            return flag(false)
          }
          return resolvedValue(v) ?? expr(v, scope, c)
        }
        return expr(item, scope, c)
      })
      function collect(refs: Term[], values: Term[]): Term {
        const a = refs[values.length]
        if (!a)
          return ok({
            kind: 'record',
            values,
            sort: { tuple: true, fields: values.map((v, i) => [String(i), v.sort]) },
          })
        const add = (v: Term) => collect(refs, [...values, v])
        const failed = rejected.has(values.length)
        if (op === 'all') {
          if (failed) return err(a.sort)
          if (typeof a.sort === 'string') return add(a)
          return settle(a, add, err)
        }
        const outcome = (v: Term, fulfilled: boolean): Term => ({
          kind: 'record',
          values: [{ kind: 'literal', sort: 'Text', text: fulfilled ? 'fulfilled' : 'rejected' }, v],
          sort: {
            settlement: true,
            fields: [
              ['status', 'Text'],
              ['value', v.sort],
            ],
          },
        })
        if (typeof a.sort === 'string') return add(outcome(a, !failed))
        need('promise' in a.sort && !failed, x, 'Expected settled inputs')
        const sort = a.sort.promise
        // Join each status/value pair before constructing the next entry.
        // This keeps the continuation independent of the number of outcomes.
        return add(
          settle(
            a,
            (v) => outcome(v, true),
            () => outcome(dummy(sort, x), false),
          ),
        )
      }
      function evaluate(refs: Term[]): Term {
        return refs.length === items.length
          ? collect(refs, [])
          : strict(items[refs.length], (ref) => evaluate([...refs, ref]))
      }
      return evaluate([])
    }
    return settle(expr(x, scope, c), ok, err)
  }
  return chain(n, done, fail)
}
