import type { IR, Recurrence } from '../core/formula.js'
import type { CoreUnit, Fn } from '../core/cfg.js'
import { yes, neg } from '../logic.js'
import { executor } from './execute.js'
import { number, bool, record, type Value } from './values.js'
import { InvalidCore, ExpansionLimit } from '../core/validate.js'

import { equation, type Summary } from './solver.js'

// Keep original call sites for standalone emit, where no solver process runs.
// A cloned root prevents an identity summary from marking its input variable.
const deferred = new WeakMap<IR, [string, ReturnType<typeof equation>, IR[]]>()
export function offlineLiteral(data: unknown) {
  return JSON.stringify(
    JSON.stringify(data, (key, v) => (key === 'source' ? undefined : (deferred.get(v) ?? v))),
  )
}

// Evaluate the entry separately from the universally quantified transition.
// Unmodified function parameters are threaded through every recursive call.
export function finiteSummaries(u: CoreUnit, suggestions?: Summary[]) {
  const summaries = new Map<Fn, (args: Value[]) => Value>()
  const recurrences: Recurrence[] = []
  const run = executor(u, () => {
    throw new InvalidCore('Unexpected partial recurrence')
  })
  let budget = 64000
  function measure(t: IR, depth = 0) {
    if (--budget < 0 || depth > 250) throw new ExpansionLimit('Recurrence expression too large')
    for (const v of t) if (Array.isArray(v)) measure(v as IR, depth + 1)
  }
  for (const [i, d] of u.program.entries()) {
    if (!d.iteration?.infer) continue
    const f = u.functions[i]
    const header = u.contracts[i].loops[0].header
    const guard = f.blocks.find((b) => b.end.kind === 'branch' && b.end.join === undefined)?.end
    if (!guard || guard.kind !== 'branch') throw new InvalidCore('Missing recurrence guard')
    const type = u.types[f.blocks[header].params.at(-1)!.type]
    const fields = type.kind === 'record' ? type.fields.map((x) => x.name) : []
    const variable = (i: number) => number(['var', i])
    const params = f.params.map((_, i) => variable(i))
    const state = fields.length
      ? record(new Map(fields.map((k, i) => [k, variable(params.length + i)])))
      : variable(params.length)
    const flatten = (v: Value) => (fields.length ? fields.map((k) => v.fields!.get(k)!.x) : [v.x])
    const registers = [...params, state]
    const test = run(f.id, registers, yes, false, { start: header, guard: true })[0].value.x
    const next = run(f.id, [], yes, false, { start: guard.yes.block, until: header, header, registers })[0]
      .value
    const result = run(f.id, [], yes, false, { start: guard.no.block, header, registers })[0].value.x
    const args = [...params.map((x) => x.x), ...flatten(next)]
    for (const x of [test, result, ...args]) measure(x)
    // The first pass captures the original equations. The exit expression
    // is only a placeholder until Lean proposes a summary and a rank.
    const candidate = suggestions?.[recurrences.length]
    const r: Recurrence = {
      arity: args.length,
      boolean: d.body.sort === 'Bool',
      safety: [],
      cases: [
        { guard: test, result: { args } },
        { guard: neg(test), result },
      ],
      rank: candidate?.rank ?? 0,
      summary: candidate?.summary ?? result,
    }
    recurrences.push(r)
    summaries.set(f.id, (inputs) => {
      const start = run(f.id, inputs, yes, false, { start: f.entry, until: header })[0].value
      const values = [...inputs.map((v) => v.x), ...flatten(start)]
      function substitute(t: IR): IR {
        if (t[0] === 'var') return values[t[1]]
        return t.map((v) => (Array.isArray(v) ? substitute(v as IR) : v)) as IR
      }
      let term = substitute(r.summary)
      if (!candidate) {
        term = term.slice() as IR
        deferred.set(term, ['loop', equation(r), values])
        for (const v of values) measure(v)
      }
      measure(term)
      return r.boolean ? bool(term) : number(term)
    })
  }
  return { summaries, recurrences }
}
