import { treeInduction } from './tree.js'
import { modular } from './modular.js'
import { modularPlan } from './plan.js'
import { collections } from './collections.js'
import { collectionPlan } from './plan.js'
import { executor } from './execute.js'
import { number, record, type Value } from './values.js'
import { yes, implies } from '../logic.js'
import { print } from '../render.js'
import { InvalidCore, ExpansionLimit } from '../core/validate.js'
import { auditPlan, plan as primaryPlan, type ProofPlan } from './plan.js'
import { symbolic } from './scalar.js'
import type { Model } from '../core/formula.js'
import type { Deduction } from './output.js'

// A register loop is interpreted by TsCore.Runs. The candidate summary
// used for a translation certificate is never a premise of this proof.
export function induct(plan: ProofPlan): Deduction | Model {
  if (plan.checked.unit.program.some((d) => d.iteration?.infer)) return symbolic(plan)
  if (plan.models.some((m) => m.id === 'fold')) return treeInduction(plan)
  if (!plan.translation && modularPlan(plan.checked)) return modular(plan)
  if (collectionPlan(plan.checked)) return collections(plan)
  const u = plan.checked.unit
  const f = u.functions[u.root],
    contract = u.contracts[u.root]
  if (contract.initial !== undefined) return symbolic(plan)
  const loop = contract.loops[0]
  const guard = f.blocks.find((b) => b.end.kind === 'branch' && b.end.join === undefined)?.end
  if (!loop?.decreases || guard?.kind !== 'branch') throw new InvalidCore('Missing loop guard')
  const assertions: string[] = []
  let exiting = false
  const run = executor(u, (pc, test, _, code) => {
    if (!exiting || code !== 'ASSERT_FAILED')
      throw new InvalidCore('Unplanned safety obligation in register proof')
    assertions.push(render({ x: implies(pc, test) }))
  })
  const params = f.params.map((_, i) => 'x' + i)
  const args = params.map((_, i) => number(['var', i]))
  const header = loop.header
  const type = u.types[f.blocks[header].params.at(-1)!.type]
  const fields = type.kind === 'record' ? type.fields.map((v) => v.name) : []
  const registers = fields.length
    ? record(new Map(fields.map((name, i) => [name, number(['var', args.length + i])])))
    : number(['var', args.length])
  const state = [...args, registers]
  const stateType = Array(fields.length || 1)
    .fill('Int')
    .join(' × ')
  const projections = fields.length
    ? fields.map((_, i) => '_s' + '.2'.repeat(i) + (i === fields.length - 1 ? '' : '.1'))
    : ['_s']
  const variables = [...params, ...projections]
  let budget = 64000
  function measure(x: Value['x'], depth = 0) {
    if (--budget < 0 || depth > 250) throw new ExpansionLimit('Loop expression too large')
    for (const a of x) if (Array.isArray(a)) measure(a as Value['x'], depth + 1)
  }
  function render(value: Value): string {
    if (value.fields) return '(' + fields.map((k) => render(value.fields!.get(k)!)).join(', ') + ')'
    measure(value.x)
    return print(value.x).replace(/_v(\d+)/g, (_, i) => variables[Number(i)])
  }
  const initial = run(f.id, args, yes, false, { start: f.entry, until: header })[0].value
  const test = run(f.id, state, yes, false, { start: header, guard: true })[0].value
  // Split statement branches all the way to the back edge. The paths
  // partition the header state, so the final path is the remaining case.
  const steps = run(f.id, [], yes, true, { start: guard.yes.block, until: header, header, registers: state })
  if (!steps.length || steps.length > 128) throw new ExpansionLimit('Too many loop branches')
  exiting = true
  const result = run(f.id, [], yes, false, { start: guard.no.block, header, registers: state })[0].value
  exiting = false
  const inv = loop.invariants.map((c) => render(run(c.fn, state, yes)[0].value)).join(' ∧ ')
  const rank = render(run(loop.decreases.fn, state, yes)[0].value)
  const bind = params.map((n) => '(' + n + ' : Int)').join(' ')
  const pre = contract.requires.map((c) => render(run(c.fn, args, yes)[0].value)).join(' ∧ ') || 'True'
  const post =
    contract.ensures.map((c) => render(run(c.fn, [...args, result], yes)[0].value)).join(' ∧ ') || 'True'
  const declarations: string[] = [],
    theoremNames: string[] = []
  function theorem(name: string, claim: string, proof: string) {
    declarations.push(
      'theorem ' +
        name +
        ' ' +
        claim +
        ' := by\n  ' +
        proof.replaceAll('\n', '\n  ') +
        '\n#print axioms ' +
        name,
    )
    theoremNames.push(name)
  }
  if (plan.obligations.some((o) => o.kind === 'feasible')) {
    const sample = (n: number) => 'exact ⟨' + params.map(() => n).join(', ') + ', by decide⟩'
    theorem(
      'loop_feasible',
      ': ' + (params.length ? '∃ ' + params.join(' ') + ' : Int, ' : '') + pre,
      params.length ? 'first | ' + sample(0) + ' | ' + sample(1) + ' | omega' : 'decide',
    )
  }
  const lambda = (s: string) => '(fun _s : ' + stateType + ' => ' + s + ')'
  const body = steps.reduceRight((rest, { pc, value }) => {
    const update = '(.assign ' + lambda(render(value)) + ')'
    return rest ? '(.branch ' + lambda(render({ x: pc })) + ' ' + update + ' ' + rest + ')' : update
  }, '')
  let cmd =
    '(.loop ' +
    lambda(render(test)) +
    ' ' +
    lambda(inv) +
    ' ' +
    lambda('(' + rank + ').toNat') +
    ' ' +
    body +
    ')'
  for (const condition of assertions) cmd = '(.seq ' + cmd + ' (.guard ' + lambda(condition) + '))'
  theorem(
    'total',
    bind +
      ' (_h : ' +
      pre +
      ') : ∃ t, TsCore.Runs ' +
      cmd +
      ' (' +
      render(initial) +
      ') t ∧ ' +
      lambda(post) +
      ' t',
    'apply TsCore.sound\nsimp only [TsCore.wp]\nfirst | omega | grind',
  )
  auditPlan(plan.translation ? primaryPlan(plan.checked, plan.kind, false) : plan, theoremNames)
  return {
    core: true,
    declarations,
    theoremNames,
    vars: params.map((_, i) => ({ name: u.bindings[f.params[i]].name, kind: 'Int' })),
    dependencies: [],
    models: [
      'Total correctness of a bigint register loop via TsCore.sound, including invariant initialization, preservation, strict descent and exit.',
    ],
  }
}
