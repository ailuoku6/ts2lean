import { inferLoops } from './solver.js'
import { sha256 } from '../core/digest.js'
import { InvalidCore } from '../core/validate.js'
import { attachCertificate } from './certificate.js'
import { symbolic } from './scalar.js'
import { induct } from './structural.js'
import { supports, validatePlan, type ProofPlan } from './plan.js'
import type { ProofIR } from './output.js'

// The theorem inventory alone cannot detect a modified scalar formula,
// or an omitted exit when both the printer and the inventory see the edit.
const compiled = new WeakMap<ProofIR, { plan: ProofPlan; digest: string }>()
export function requireCompilation(plan: ProofPlan, ir: ProofIR) {
  const stamp = compiled.get(ir)
  if (!stamp || stamp.plan !== plan || stamp.digest !== sha256(JSON.stringify(ir)))
    throw new InvalidCore('Proof IR differs from the compiled plan')
}

// The certify command retains the full TsCert proof family. When requested
// alongside check/emit the same CheckedUnit feeds both sets of obligations.
export function compilePlan(
  p: ProofPlan,
  certificateOnly = false,
  proofs = new Map<string, string>(),
  resources?: Record<string, string>,
): ProofIR | undefined {
  validatePlan(p)
  if (!supports(p) || (certificateOnly && !p.translation)) return
  function finish(ir: ProofIR) {
    compiled.set(ir, { plan: p, digest: sha256(JSON.stringify(ir)) })
    return ir
  }
  if (certificateOnly) return finish(attachCertificate(p, proofs, resources))
  if (
    p.translation &&
    (!supports({ ...p, translation: false }) ||
      // TsCert models exact integer division. Scalar division by a power
      // of two can produce a dyadic value, so the two cannot be combined.
      p.checked.unit.functions.some((f) =>
        f.blocks.some((b) =>
          b.instructions.some(
            ({ op, out }) =>
              op.kind === 'binary' && op.op === 'div' && p.checked.unit.types[out.type].kind === 'number',
          ),
        ),
      ))
  )
    return
  // Symbolic execution refines the same IDs, even when a helper precedes
  // the root. The register proof audits its own non-translation manifest.
  const ir = p.strategy === 'structural' ? induct(p) : symbolic(p)
  if (!p.translation) return finish(ir)
  const cert = attachCertificate(p, proofs, resources)
  return finish({ ...cert, primary: ir, models: [...ir.models, ...cert.models], vars: ir.vars })
}

// Recompile from the checked graph, not from data returned by the solver.
// Inferred expressions occur in the caller and the finite-evaluation theorem.
// The latter must prove the original base, step and termination obligations.
export async function refineLoops(
  plan: ProofPlan,
  initial: ProofIR,
  lean: string,
  timeout: number,
): Promise<ProofIR> {
  requireCompilation(plan, initial)
  if ('declarations' in initial || !initial.recurrences.length) return initial
  const suggestions = await inferLoops(initial.recurrences, lean, timeout)
  requireCompilation(plan, initial)
  const ir = symbolic(plan, suggestions)
  compiled.set(ir, { plan, digest: sha256(JSON.stringify(ir)) })
  return ir
}
