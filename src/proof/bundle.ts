import type { Goal, RenderJob } from '../render.js'
import type { Model, Check } from '../core/formula.js'
import type { Status } from '../public-types.js'
import { and, neg, implies } from '../logic.js'
import { formulas } from './plan.js'
import { decodeText } from '../core/text.js'
import { InvalidCore } from '../core/validate.js'
import { validateProposal, type Proposal } from './solver.js'

// A candidate can only change which proposition is sent to Lean. Success
// always requires a kernel audit of every theorem in this bundle.
export function emit(ir: Model, id: number, proposal?: Proposal) {
  const bundle = formulas(ir)
  // Without an interpreter (offline emit), leave feasibility existential
  // and retain every universal obligation. Never guess a row here.
  if (proposal) validateProposal(proposal, ir.vars.length, ir.checks.length)
  const feasible = proposal?.kind !== 'empty'
  const goals: Goal[] = []
  const domain = and(ir.domain, ir.pre)
  let expected: { status: Status; witness?: Record<string, string | boolean>; issue?: Check }
  if (proposal?.kind === 'refute') {
    const hit = { index: proposal.index!, row: proposal.row! }
    let issue = bundle.obligations[hit.index].check
    if (issue.code === 'RESOURCE_LIFECYCLE') {
      const event = proposal.leak === null ? undefined : issue.events?.[proposal.leak]
      if (event?.event !== 'acquire') throw new InvalidCore('Invalid acquisition site')
      issue = { ...issue, code: 'RESOURCE_LEAK', source: event.source }
    }
    for (const [i, v] of ir.vars.entries()) {
      const n = hit.row[i]
      if (v.kind === 'string' && (n.startsWith('-') || n.length > 1238 || BigInt(n) >= 1n << 4112n))
        throw new InvalidCore('Invalid text witness')
    }
    const witnessValues = Object.fromEntries(
      ir.vars.map((v, i) => [
        v.name,
        v.kind === 'string'
          ? decodeText(BigInt(hit.row[i]))
          : v.kind === 'tag'
            ? ['present', 'null', 'undefined'][Number(hit.row[i])]
            : v.kind === 'boolean'
              ? hit.row[i] === '1'
              : String(hit.row[i]),
      ]),
    )
    goals.push({
      suffix: 'counterexample',
      formula: and(ir.domain, neg(issue.goal)),
      row: hit.row,
    })
    expected = {
      status: ['UNROLL_LIMIT', 'MODEL_PRECONDITION'].includes(issue.code) ? 'unknown' : 'counterexample',
      witness: witnessValues,
      issue,
    }
  } else {
    if (feasible) goals.push({ suffix: 'feasible', formula: domain, row: proposal?.row ?? undefined })
    else goals.push({ suffix: 'empty', formula: neg(domain) })
    bundle.obligations.forEach((c, i) => {
      if (feasible || c.check.phase === 'pre')
        goals.push({ suffix: 'goal' + i, formula: implies(ir.domain, c.formula) })
    })
    expected = { status: feasible ? 'verified' : 'vacuous' }
  }
  const job: RenderJob = { id, count: ir.vars.length, goals }
  const theorems = goals.map((g) => 'ts2lean.F' + id + '_' + g.suffix)
  return { job, theorems, expected }
}
