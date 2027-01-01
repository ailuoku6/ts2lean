import * as ts from 'typescript/unstable/ast'
import type { Checker } from 'typescript/unstable/sync'
import type { Sort, Term } from '../src/protocol/program.js'
import { at, Failure, requireModel as need } from './project.js'
import type { Tag, Target } from './types.js'
import { parameters, span } from './bind.js'

// Only this adapter knows the JSDoc overlay and its result binder.
// The expression reader is shared with implementation and rule predicates.
type Scope = Map<string, Term>
export function bindContracts(
  t: Target,
  scope: Scope,
  expr: (n: ts.Expression, env: Scope, c: Checker) => Term,
  named: (v: Term, d: ts.Node) => Term,
) {
  const sf = t.fn.getSourceFile()
  const resultBinders = new Set<ts.Node>()
  const expect = (value: Term, sort: 'Bool', at: ts.Node) => {
    need(value.sort === sort, at, 'Expected Bool in expression')
    return value
  }
  function contract(tag: Tag, result?: Sort, returned = false): Term {
    const n = tag.expr!
    try {
      if (!result) {
        const inputs = t.tags.some((t) => t.tag === 'initial') ? new Map([...scope].slice(0, 1)) : scope
        return expect(expr(n, inputs, tag.checker!), 'Bool', tag.node)
      }
      need(
        ts.isArrowFunction(n) &&
          !n.modifiers?.length &&
          !n.typeParameters?.length &&
          n.parameters.length === 1 &&
          !ts.isBlock(n.body),
        tag.node,
        'Expected a single postcondition binder',
        'INVALID_CONTRACT',
      )
      const [name] = parameters(n)
      if (returned) resultBinders.add(n.parameters[0])
      need(
        !n.type && !n.parameters[0].type && !scope.has(name),
        tag.node,
        'Expected a fresh untyped result binder',
        'INVALID_CONTRACT',
      )
      return expect(
        expr(
          n.body,
          new Map(scope).set(
            name,
            named({ kind: 'variable', text: 'result', sort: result }, n.parameters[0]),
          ),
          tag.checker!,
        ),
        'Bool',
        tag.node,
      )
    } catch (e) {
      if (
        e instanceof Failure &&
        e.source.file === sf.fileName &&
        e.source.line > sf.getLineAndCharacterOfPosition(sf.text.length).line + 1
      )
        e.source = at(tag.node)
      throw e
    }
  }

  function preconditions() {
    return t.tags
      .filter((x) => x.tag === 'requires')
      .map((x) => ({ source: span(x.node), term: contract(x) }))
  }
  function postconditions(result: Sort, returned: boolean) {
    return t.tags
      .filter((x) => x.tag === 'prove')
      .map((x) => ({ source: span(x.node), term: contract(x, result, returned) }))
  }
  return { resultBinders, preconditions, postconditions }
}
