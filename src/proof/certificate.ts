import { ExpansionLimit } from '../core/validate.js'
import { generateProofs } from '../certificate-lean.js'
import type { Certified } from './output.js'
import { auditPlan, type ProofPlan } from './plan.js'
export function attachCertificate(
  plan: ProofPlan,
  proofs: Map<string, string>,
  resources: Record<string, string> = {},
): Certified {
  const { program } = plan.checked.unit
  const main = program.at(-1)!
  const generated = generateProofs(program, proofs)
  auditPlan(plan, generated.theoremNames)
  if (generated.declarations.join('').length >= 1500000) throw new ExpansionLimit('Certificate too large')
  return {
    ...generated,
    program,
    core: false,
    dependencies: program.slice(0, -1).map((d) => d.key),
    vars: main.args.map((kind, i) => ({
      name: main.events ? ['state', 'event'][i] : main.names[i],
      kind: typeof kind === 'string' ? kind : JSON.stringify(kind),
    })),
    models: [
      ...(main.events
        ? [
            'Trusted hook and component bindings. Serial slot updates, JSX-order event IDs. Unmapped IDs and out-of-domain events stutter. Explicit snapshots range over invariant states. Rendering, scheduling and delivery excluded.',
          ]
        : []),
      ...(main.policy
        ? [
            'Declarative rules on normalized TS. Logical quantifiers range over Bool or mathematical Int. Explicit exports, extraction and binding are trusted.',
          ]
        : []),
      ...(proofs.size
        ? ['Explicit, trusted Lean tactics supplied by the caller. Tactic execution is not sandboxed.']
        : []),
      'Integers (number inputs and operations restricted to safe integers, exact division, signed zero identified), bigint, boolean and plain immutable data. Dense arrays, stable named bindings and initialized modules. No stack or heap limits.',
      'Lean checks normalized expressions, call preconditions, translation and contracts. TS parsing, symbol resolution and extraction to the typed core are trusted.',
      ...(program.some((d) => d.body.kind === 'region')
        ? [
            'Local scalar-field records, SSA store projection and kernel-checked alias lifetimes. External resources are fresh, releases synchronous and nonthrowing. ' +
              JSON.stringify(resources),
          ]
        : []),
      ...(main.iteration
        ? ['Unbounded ' + main.iteration.kind + ' induction with decreasing natural rank.']
        : []),
      ...(main.seed ? ['Any finite serial event sequence from the checked initializer.'] : []),
      ...(program.some((d) => d.body.kind === 'settle')
        ? [
            'One settled Promise input, fulfillment and rejection. No thenables, scheduling, pending states or reentrancy.',
          ]
        : []),
    ],
  }
}
