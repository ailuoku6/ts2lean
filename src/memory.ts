import * as ts from 'typescript/unstable/ast'
import type { IR, Value, State, Event } from './types.js'
import { yes, no, int, neg, and, or } from './logic.js'
import { present } from './values.js'
import { requireModel as need } from './project.js'

// Only acquisition can raise the peak. Lean computes each prefix's live list,
// including repeated releases and releases through aliases.
export function capacity(events: Event[], limit: number): IR {
  return and(
    ...events.flatMap((e, i): IR[] =>
      e.event === 'acquire' ? [['<=', ['liveCount', events.slice(0, i + 1)], int(limit)]] : [],
    ),
  )
}

type Closure = Extract<Value, { kind: 'closure' }>
export function unreachable(
  s: State,
  callbacks: Map<number, Closure>,
  node: ts.Node,
  step: (n: ts.Node) => void,
): IR {
  function retains(v: Value): IR {
    step(node)
    if (v.kind === 'record') {
      const fields = s.heap?.get(v.fields) ?? v.fields
      return and(present(v), [...fields.values()].map(retains).reduce(or, v.target ?? no))
    }
    if (v.kind === 'array') {
      need(!v.opaque, node, 'Returning an unbounded array requires a heap model for its elements')
      const slots = v.items.map((item, i) => and(v.size ? ['<', int(i), v.size] : yes, retains(item)))
      return and(present(v), slots.reduce(or, no))
    }
    if (v.kind === 'closure') {
      // Model lexical capture, not runtime allocation by a particular engine.
      // Reject nested scopes or late bindings that this projection cannot resolve.
      const used = new Set<string>()
      function visit(n: ts.Node) {
        step(n)
        need(
          !ts.isVariableDeclaration(n) &&
            !ts.isFunctionDeclaration(n) &&
            !ts.isArrowFunction(n) &&
            !ts.isFunctionExpression(n) &&
            !ts.isClassExpression(n) &&
            !ts.isClassDeclaration(n) &&
            !ts.isMethodDeclaration(n) &&
            !ts.isGetAccessorDeclaration(n) &&
            !ts.isSetAccessorDeclaration(n) &&
            !ts.isTypeNode(n),
          n,
          'Use a simple timer callback without nested bindings',
        )
        if (ts.isIdentifier(n)) {
          if (
            (ts.isPropertyAccessExpression(n.parent) || ts.isPropertyAssignment(n.parent)) &&
            n.parent.name === n
          )
            return
          need(v.kind === 'closure' && v.captures.has(n.text), n, 'Unknown or late callback binding')
          used.add(n.text)
        }
        n.forEachChild(visit)
      }
      need(!v.fn.parameters.length && v.fn.body, node, 'Expected a parameterless closure')
      visit(v.fn.body)
      return [...used]
        .map((name) => {
          const cell = v.cells?.get(name)
          const captured = cell === undefined ? v.captures.get(name) : s.store?.get(cell)
          need(captured, node, 'Missing captured value')
          return retains(captured)
        })
        .reduce(or, no)
    }
    need(v.kind !== 'promise', node, 'Pending roots require a scheduling model')
    return no
  }
  const goals: IR[] = [s.value ? neg(retains(s.value)) : yes]
  for (const e of s.events) {
    const cb = callbacks.get(e.id)
    if (e.event !== 'acquire' || !cb) continue
    const trace = s.events.filter((other) => other.id === e.id)
    goals.push(or(neg(retains(cb)), ['released', trace]))
  }
  return and(...goals)
}
