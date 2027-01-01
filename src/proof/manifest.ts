import type { Proposal } from './solver.js'
import { requireCompilation } from './compile.js'
import { decode } from '../core/decode.js'
import { sha256 } from '../core/digest.js'
import { InvalidCore } from '../core/validate.js'
import { auditPlan, validatePlan, plan as primaryPlan, type ProofPlan } from './plan.js'
import { emit } from './bundle.js'
import type { ProofIR, Deduction } from './output.js'
import type { Status } from '../public-types.js'
import type { Goal } from '../render.js'

interface Declaration {
  id: number
  theorem: string
  dependsOn: number[]
  obligations: number[]
  formula?: Goal
}
export interface ProofBundle {
  schema: 'ts2lean.bundle/1'
  proposal: Status
  sourceDigest: string
  coreDigest: string
  declarations: Declaration[]
  roots: number[]
  witness?: {
    args: ReturnType<typeof decode>['args']
    heap: ReturnType<typeof decode>['heap']
    violation: number
  }
}

export function closure(bundle: ProofBundle, actual: readonly string[]) {
  const names = new Set(actual)
  const seen = new Set<number>(),
    pending = bundle.roots.slice()
  if (
    !pending.length ||
    new Set(pending).size !== pending.length ||
    actual.length !== names.size ||
    names.size !== bundle.declarations.length
  )
    throw new InvalidCore('Invalid theorem inventory')
  while (pending.length) {
    const id = pending.pop()!
    if (seen.has(id)) continue
    const d = bundle.declarations[id]
    if (
      !d ||
      d.id !== id ||
      !names.delete(d.theorem) ||
      d.dependsOn.some((i) => !Number.isInteger(i) || i >= id || i < 0)
    )
      throw new InvalidCore('Missing or cyclic proof dependency')
    seen.add(id)
    pending.push(...d.dependsOn)
  }
  if (names.size) throw new InvalidCore('Incomplete proof roots')
  const w = bundle.witness
  if (w && bundle.declarations[w.violation]?.formula?.suffix !== 'counterexample')
    throw new InvalidCore('Invalid witness goal')
}

// These are the reviewed library declarations, independent of the names
// returned by renderProof or printed by the Lean process.
function libraries(ir: Deduction, prefix: string) {
  const names: string[] = []
  function include(ns: string, list: string) {
    names.push(...list.split(' ').map((n) => ns + '.' + n))
  }
  if (ir.core) include('TsCore', 'sound deterministic allResults foldInvariant')
  if (ir.program)
    include(
      prefix + '.TsCert',
      'square_nonneg compile_correct link sound iterate_correct replay_correct ownership_erasure',
    )
  if (ir.program?.at(-1)?.policy) {
    include(
      prefix + '.RuleKernel',
      'vc_correct batch_correct contract_correct simulation history factors_iff lost_handle bounded_miss no_split_witness diagonal migration count_is_not_coverage lower_correct pipeline needs_strengthening all_predicates_iff_injective',
    )
    include(prefix + '.RuleCert', 'link_result checked product_box product_range')
  }
  return names
}

function inventory(p: ProofPlan, proof: Deduction) {
  const expected = new Map<string, number[]>()
  function link(name: string, id: number) {
    const ids = expected.get(name) ?? []
    if (!ids.includes(id)) ids.push(id)
    expected.set(name, ids)
  }
  if (p.translation && proof.program !== p.checked.unit.program)
    throw new InvalidCore('Certificate program differs from plan')
  if (!p.translation && proof.program) throw new InvalidCore('Unexpected certificate')
  if (!p.translation && p.checked.unit.contracts[p.checked.unit.root].loops.length && !proof.core)
    throw new InvalidCore('Missing loop kernel')
  auditPlan(p, proof.theoremNames).forEach((name, id) => link(name, id))
  if (p.translation) {
    for (const d of p.checked.unit.program) {
      const local = p.obligations.filter((o) => o.owner === d.id)
      function attach(kind: (typeof local)[number]['kind'], ...suffixes: string[]) {
        const origin = local.find((o) => o.kind === kind)
        if (!origin) throw new InvalidCore('Missing certificate obligation')
        for (const suffix of suffixes) link(d.id + '_' + suffix, origin.id)
      }
      attach('feasible', 'pre_safe', 'pre_link')
      if (!d.iteration) attach('translation', 'call_safe', 'call_value')
      if (d.body.kind === 'region') attach('safety', 'ownership')
      if (d.policy) attach('policy', 'vc')
      if (d.policy && d.seed) attach('invariant', 'history_ok')
      d.products?.forEach((_, i) => attach('safety', 'bounds' + i))
      for (const o of local)
        if (o.kind === 'post') {
          for (const suffix of ['post' + o.index + '_safe', 'post' + o.index + '_link', 'spec' + o.index])
            link(d.id + '_' + suffix, o.id)
        }
    }
  }
  if (expected.size !== proof.theoremNames.length || proof.theoremNames.some((n) => !expected.has(n)))
    throw new InvalidCore('Unexpected derived theorem inventory')
  return expected
}

// Build the closed inventory from the plan and compiled obligations before
// comparing it with the renderer. Replay is required even for a refutation.
export function manifest(
  ir: ProofIR,
  id: number,
  source: string,
  names: string[],
  proposal: Status,
  plan: ProofPlan,
  interval?: [number, number],
  solution?: Proposal,
  offline = false,
) {
  validatePlan(plan)
  if (JSON.stringify(interval) !== JSON.stringify(plan.scope.interval))
    throw new InvalidCore('Render scope differs from plan')
  if (plan.translation !== ('declarations' in ir && !!ir.program))
    throw new InvalidCore('Translation inventory differs from plan')
  const prefix = 'ts2lean.F' + id
  const declarations: Declaration[] = []
  const roots: number[] = []
  const add = (theorem: string, dependsOn: number[], obligations: number[] = [], formula?: Goal) => {
    const id = declarations.length
    declarations.push({ id, theorem, dependsOn: [...new Set(dependsOn)], obligations, formula })
    return id
  }
  const bundle: ProofBundle = {
    schema: 'ts2lean.bundle/1',
    proposal,
    sourceDigest: sha256(source),
    coreDigest: plan.checked.coreDigest,
    declarations,
    roots,
  }
  const primary = 'declarations' in ir && ir.primary ? ir.primary : ir
  let visible: Set<number> | undefined
  if (!('declarations' in primary)) {
    const job = emit(primary, id, solution)
    if (job.expected.status !== proposal) throw new InvalidCore('Inconsistent search proposal')
    if (JSON.stringify(plan.checked.unit.evidence) !== JSON.stringify(primary.evidence ?? []))
      throw new InvalidCore('Missing replay evidence')
    const base = (primary.evidence ?? []).map((_, i) => add(prefix + '_recompute' + i, [], [i]))
    if (offline || interval || solution?.hints.length) {
      const box = add('RuleCert.product_box', [])
      base.push(box, add('RuleCert.product_range', [box]))
    }
    const inferred = plan.checked.unit.program.filter((d) => d.iteration?.infer)
    if (inferred.length !== primary.recurrences.length)
      throw new InvalidCore('Incomplete recurrence inventory')
    for (const [i, r] of primary.recurrences.entries()) {
      const name = prefix + '_tail' + i
      const links = plan.obligations
        .filter(
          (o) =>
            o.owner === inferred[i].id &&
            (['base', 'step', 'invariant', 'termination', 'safety'].includes(o.kind) ||
              (inferred[i] !== plan.checked.unit.program.at(-1) && o.kind === 'feasible')),
        )
        .map((o) => o.id)
      base.push(add(name, [], links), ...r.safety.map((_, j) => add(name + '_safe' + j, [])))
    }
    const local = plan.obligations.filter((g) => g.owner === plan.checked.unit.program.at(-1)!.id)
    for (const goal of job.job.goals) {
      const check = goal.suffix.startsWith('goal')
        ? primary.checks[Number(goal.suffix.slice(4))]
        : job.expected.issue
      const ref = check?.origin
      if (check && (!ref || plan.obligations[ref.obligation]?.owner !== ref.owner))
        throw new InvalidCore('Unresolved formula origin')
      const origins = ref ? [ref.obligation] : local.filter((o) => o.kind === 'feasible').map((o) => o.id)
      if (!origins.length) throw new InvalidCore('Unplanned formula')
      const declaration = add(prefix + '_' + goal.suffix, base, origins, goal)
      roots.push(declaration)
      if (goal.row) {
        const result = decode(plan.checked, goal.row)
        if (job.expected.issue) {
          visible = result.visible
          bundle.witness = { args: result.args, heap: result.heap, violation: declaration }
        }
      }
    }
    if (primary.induction && proposal === 'verified')
      roots.push(
        add(
          prefix + '_invariant',
          roots,
          local.filter((o) => o.kind === 'invariant').map((o) => o.id),
        ),
      )
  } else if (proposal !== 'verified') throw new InvalidCore('Invalid structural proposal')
  for (const proof of new Set([primary, ir])) {
    if (!('declarations' in proof)) continue
    const base = libraries(proof, prefix).map((name) => add(name, []))
    const p = proof !== ir ? primaryPlan(plan.checked, plan.kind, false) : plan
    const expected = inventory(p, proof)
    const proved = new Map<number, number[]>()
    for (const name of proof.theoremNames) {
      const obligations = expected.get(name)!
      const deps = obligations.flatMap((o) =>
        [o, ...p.obligations[o].dependsOn].flatMap((i) => proved.get(i) ?? []),
      )
      const n = add(prefix + '.' + name, [...base, ...deps], obligations)
      roots.push(n)
      for (const o of obligations) proved.set(o, [...(proved.get(o) ?? []), n])
    }
  }
  requireCompilation(plan, ir)
  closure(bundle, names)
  return { bundle, visible }
}
