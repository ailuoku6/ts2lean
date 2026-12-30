import type { Goal, RenderJob } from '../render.js'
import type { Model, Check } from '../core/formula.js'
import type { Status } from '../public-types.js'
import { and, neg, implies } from '../logic.js'
import { formulas } from './plan.js'
import { search, decodeText } from './search.js'

// A candidate can only change which proposition is sent to Lean. Success
// always requires a kernel audit of every theorem in this bundle.
export function emit(ir: Model, id: number, interval?: [number, number]) {
  const bundle = formulas(ir)
  const { feasible, hit } = search(bundle, interval)
  const goals: Goal[] = []
  const domain = and(ir.domain, ir.pre)
  let expected: { status: Status; witness?: Record<string, string | boolean>; issue?: Check }
  if (hit) {
    const issue = bundle.obligations[hit.index].check
    const witnessValues = Object.fromEntries(
      ir.vars.map((v, i) => [
        v.name,
        v.kind === 'string'
          ? decodeText(hit.row[i])
          : v.kind === 'tag'
            ? ['present', 'null', 'undefined'][Number(hit.row[i])]
            : v.kind === 'boolean'
              ? hit.row[i] === 1n
              : String(hit.row[i]),
      ]),
    )
    goals.push({
      suffix: 'counterexample',
      formula: and(ir.domain, neg(issue.goal)),
      row: hit.row.map(String),
    })
    expected = {
      status: ['UNROLL_LIMIT', 'MODEL_PRECONDITION'].includes(issue.code) ? 'unknown' : 'counterexample',
      witness: witnessValues,
      issue,
    }
  } else {
    if (feasible) goals.push({ suffix: 'feasible', formula: domain, row: feasible.map(String) })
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
