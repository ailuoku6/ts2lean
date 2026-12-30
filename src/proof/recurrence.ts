import type { IR, Recurrence } from '../core/formula.js'
import type { CoreUnit, Fn } from '../core/cfg.js'
import { zero, yes, int, ite, neg } from '../logic.js'
import { executor } from './execute.js'
import { number, bool, record, type Value } from './values.js'
import { InvalidCore, ExpansionLimit } from '../core/validate.js'

export function conjecture(
  cases: Recurrence['cases'],
  arity: number,
  boolean: boolean,
  safety: IR[],
  fail: (message: string) => never,
): Recurrence {
  const base = cases.find((c) => Array.isArray(c.result))?.result
  if (!base || !Array.isArray(base)) return fail('No finite return rule')
  const indices = Array.from({ length: arity }, (_, i) => i)
  const step = cases.find((c) => !Array.isArray(c.result))?.result
  if (!step || Array.isArray(step)) return fail('Expected a recursive step')
  const same = (x: IR, i: number) => x[0] === 'var' && x[1] === i
  const dec = indices.find((i) => {
    const a = step.args[i]
    return a[0] === '-' && same(a[1], i) && a[2][0] === 'int' && a[2][1] === '1'
  })
  const rank = dec ?? indices.find((i) => !same(step.args[i], i)) ?? -1
  if (rank < 0) return fail('No changing argument for induction')
  // For a countdown, try a closed form for a constant-stride accumulator.
  // Incorrect guesses fail the generated base/step equations in Lean.
  let summary = base
  if (dec !== undefined && !boolean) {
    const x: IR = ['var', dec]
    const triangular: IR = ite(['>', x, zero], ['/', ['*', x, ['+', x, int(1)]], int(2)], zero)
    if (step.add && same(step.add, dec)) summary = ['+', base, triangular]
    if (step.add && step.add[0] === 'int')
      summary = ['+', base, ['*', ite(['>', x, zero], x, zero), step.add]]
    if (base[0] === 'var') {
      const update = step.args[base[1]]
      if (update[0] === '+' && same(update[1], base[1]) && same(update[2], dec))
        summary = ['+', base, triangular]
    }
  }
  if (dec !== undefined && base[0] === 'var') {
    const x: IR = ['var', dec],
      positive: IR = ['>', x, zero]
    const next = step.args[base[1]]
    if (base[1] === dec) summary = ite(positive, zero, x)
    else if ((next[0] === '+' || next[0] === '-') && same(next[1], base[1]) && next[2][0] === 'int') {
      summary = [next[0], base, ['*', ite(positive, x, zero), next[2]]]
    }
  }
  return { arity, rank, summary, safety, cases, boolean }
}

// Evaluate the entry separately from the universally quantified transition.
// Unmodified function parameters are threaded through every recursive call.
export function finiteSummaries(u: CoreUnit) {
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
    const r = conjecture(
      [
        { guard: test, result: { args } },
        { guard: neg(test), result },
      ],
      args.length,
      d.body.sort === 'Bool',
      [],
      (msg) => {
        throw new ExpansionLimit(msg)
      },
    )
    recurrences.push(r)
    summaries.set(f.id, (inputs) => {
      const start = run(f.id, inputs, yes, false, { start: f.entry, until: header })[0].value
      const values = [...inputs.map((v) => v.x), ...flatten(start)]
      function substitute(t: IR): IR {
        if (t[0] === 'var') return values[t[1]]
        return t.map((v) => (Array.isArray(v) ? substitute(v as IR) : v)) as IR
      }
      const term = substitute(r.summary)
      measure(term)
      return r.boolean ? bool(term) : number(term)
    })
  }
  return { summaries, recurrences }
}
