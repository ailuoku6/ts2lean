import type { BusinessRule, Formula, RuleRef, Mapping } from './rules.js'
import type { Definition, Term } from './certify.js'
import type { Target } from './types.js'
import type { Node } from 'typescript/unstable/ast'
import { requireModel as need } from './project.js'
import { same } from './certificate-data.js'

export interface BoundRule {
  rule: BusinessRule
  mappings?: readonly Mapping[]
  resolve: (ref: RuleRef) => Target
}

export type Policy =
  | { kind: 'test'; atom: Term }
  | { kind: 'all' | 'any'; items: Policy[] }
  | { kind: 'when'; guard: Term; then: Policy }
  | { kind: 'forall' | 'exists'; name: string; type: 'Int' | 'Bool'; body: Policy }

export function buildPolicy(
  binding: BoundRule,
  node: Node,
  visit: (t: Target) => Definition,
  inputs: Term[],
  result: Term,
  snapshot?: Term,
) {
  const r = binding.rule
  function call(ref: RuleRef, args: Term[]): Term {
    const target = binding.resolve(ref)
    const d = visit(target)
    need(
      !d.iteration && d.args.length === args.length && args.every((v, i) => same(v.sort, d.args[i])),
      target.fn,
      'Rule signature mismatch at ' + d.key + ' (expected ' + JSON.stringify(args.map((x) => x.sort)) + ')',
      'INVALID_CONTRACT',
    )
    return { kind: 'call', callee: d.id, args, sort: d.body.sort }
  }
  function predicate(ref: RuleRef, args: Term[]) {
    const t = call(ref, args)
    need(t.sort === 'Bool', binding.resolve(ref).fn, 'Rule predicate must return boolean', 'INVALID_CONTRACT')
    return t
  }
  const args = [...inputs, result]
  function lower(f: Formula, scope: Term[]): Policy {
    if (!('kind' in f)) return { kind: 'test', atom: predicate(f, scope) }
    switch (f.kind) {
      case 'all':
      case 'any':
        return { kind: f.kind, items: f.items.map((x) => lower(x, scope)) }
      case 'when':
        return { kind: 'when', guard: predicate(f.guard, scope), then: lower(f.then, scope) }
      case 'forall':
      case 'exists': {
        const type = f.type === 'boolean' ? 'Bool' : 'Int'
        const name = 'q' + scope.length
        return {
          kind: f.kind,
          name,
          type,
          body: lower(f.body, [...scope, { kind: 'variable', text: name, sort: type }]),
        }
      }
    }
  }
  if (r.kind === 'machine' || r.kind === 'pageInvariant') {
    need(
      inputs.length === 2 && same(inputs[0].sort, result.sort),
      node,
      'Machine step must map (state,event) to state',
      'INVALID_CONTRACT',
    )
    const seed = r.kind === 'machine' ? call(r.init, []) : undefined
    const inv = r.kind === 'machine' ? r.invariant : r.predicate
    const pre = predicate(inv, [inputs[0]])
    const next: Policy = { kind: 'test', atom: predicate(inv, [result]) }
    const policy: Policy = { kind: 'all', items: [next, ...(r.stepEnsures ?? []).map((f) => lower(f, args))] }
    return { seed, pre, policy, snapshotValid: snapshot ? predicate(inv, [snapshot]) : undefined }
  }
  const pre = r.requires ? predicate(r.requires, inputs) : undefined
  if (r.kind === 'equivalent') {
    const source = call(r.source, inputs)
    need(
      typeof result.sort === 'string' && same(source.sort, result.sort),
      node,
      'Expected matching scalar results for equivalence',
    )
    const atom: Term = { kind: 'binary', op: '===', a: result, b: source, sort: 'Bool' }
    return { pre, policy: { kind: 'test', atom } as Policy }
  }
  const items: readonly Formula[] = Array.isArray(r.ensures) ? r.ensures : [r.ensures as Formula]
  const policy: Policy = { kind: 'all', items: items.map((f) => lower(f, args)) }
  return { pre, policy }
}
