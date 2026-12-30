import { finiteSummaries } from './recurrence.js'
import { selectNullChecks } from './safety.js'
import { and, or, implies, yes, no, int, ite, zero, eq, safe } from '../logic.js'
import type { IR, Model, Check, Induction } from '../core/formula.js'
import type { Span } from '../core/program.js'
import { ExpansionLimit, InvalidCore } from '../core/validate.js'
import { clauses, type ProofPlan } from './plan.js'

import { decodeText } from '../core/text.js'
import { executor } from './execute.js'
import { inputs as decodeInputs, type Value } from './values.js'
export function symbolic(plan: ProofPlan): Model {
  const u = plan.checked.unit
  const root = u.program[u.root],
    contract = u.contracts[u.root]
  const { vars, domain, values: inputs } = decodeInputs(u, plan.scope.interval)
  const checks: Check[] = []
  function obligation(kind: 'frame' | 'safety' | 'base' | 'step') {
    const goal = plan.obligations.find((g) => g.owner === root.id && g.kind === kind)
    if (!goal) throw new InvalidCore('Missing ' + kind + ' obligation')
    return goal.id
  }
  const safety = obligation('safety')
  let current = safety
  let exit: number | undefined
  function origin(id = current) {
    return { owner: root.id, obligation: id, exit }
  }
  let phase: Check['phase'] = 'pre'
  let budget = 64000
  function measure(t: IR, depth = 0) {
    if (--budget < 0 || depth > 250) throw new ExpansionLimit('Formula expansion budget exceeded')
    for (const a of t) if (Array.isArray(a)) measure(a as IR, depth + 1)
  }
  function check(pc: IR, condition: IR, source: Span, code: string) {
    const goal = implies(pc, condition)
    measure(goal)
    checks.push({
      phase,
      code,
      source,
      goal,
      origin: origin(code === 'FRAME_VIOLATION' ? obligation('frame') : current),
    })
  }
  const { recurrences, summaries } = finiteSummaries(u)
  const run = executor(u, check, summaries)
  function predicate(env: Value[], pc: IR) {
    let result = yes
    const parent = current
    for (const g of clauses(plan, root.id, 'preSafety')) {
      current = g.id
      result = and(result, run(contract.requires[g.index].fn, env, and(pc, result))[0].value.x)
      measure(result)
    }
    current = parent
    // The next state must be admissible even if a type assertion lies.
    if (root.seed) {
      const state = vector(env[0])
      for (const [i, col] of u.layouts[0].columns.entries()) {
        const x = state[i]
        const kind = u.types[col.type].kind
        if (kind === 'number') result = and(result, safe(x))
        if (col.allowed && !(kind === 'bool' && col.allowed.length === 2)) {
          result = and(
            result,
            col.allowed
              .map((v) =>
                and(
                  eq(x, int(v)),
                  kind === 'text' ? eq(state[i + 1], int(decodeText(BigInt(v)).length)) : yes,
                ),
              )
              .reduce(or),
          )
        }
      }
    }
    return result
  }
  const pre = predicate(inputs, yes)
  // In a history proof, the initial state must establish the predicate
  // independently. The preservation theorem quantifies over every event.
  function vector(v: Value): IR[] {
    if (v.fields) return [...v.fields.values()].flatMap(vector)
    if (v.scale || v.items || v.settled) throw new InvalidCore('Invalid induction register')
    if (v.size) return [v.x, v.size]
    return [v.bool ? ite(v.x, int(1), zero) : v.x]
  }
  // Re-read boolean registers with the same integer encoding used by Reach.
  // The induction hypotheses and step conclusions must match definitionally.
  function stored(v: Value): Value {
    if (v.fields) return { ...v, fields: new Map([...v.fields].map(([k, x]) => [k, stored(x)])) }
    return v.bool ? { ...v, x: eq(vector(v)[0], int(1)) } : v
  }
  let induction: Induction | undefined
  if (contract.initial !== undefined) {
    current = obligation('base')
    const seed = run(contract.initial, [], yes)[0].value
    const initial = vector(seed)
    if (initial.length !== u.layouts[0].columns.length) throw new InvalidCore('Induction layout mismatch')
    const baseGoal = predicate([stored(seed)], yes)
    induction = { arity: initial.length, initial, invariant: pre, base: checks.length, steps: [] }
    checks.push({
      phase,
      code: 'INVALID_INITIAL_STATE',
      source: root.source,
      goal: baseGoal,
      origin: origin(),
    })
    current = safety
  }
  phase = 'post'
  const paths = run(u.root, inputs, pre, !induction)
  const posts = clauses(plan, root.id, 'post')
  for (const [index, path] of paths.entries()) {
    exit = index
    current = safety
    measure(path.value.x)
    const trace = path.value.trace
    if (trace) {
      const { events, exit } = trace
      const live = new Map<number, Span>()
      for (const e of events)
        if (e.event === 'acquire') live.set(e.id, e.source)
        else live.delete(e.id)
      const leak = live.values().next().value
      const capacity = plan.kind === 'capacity',
        heap = plan.kind === 'heapReachability'
      const condition: IR = capacity
        ? and(
            ...events.flatMap((e, i): IR[] =>
              e.event === 'acquire'
                ? [['<=', ['liveCount', events.slice(0, i + 1)], int(plan.maxLive!)]]
                : [],
            ),
          )
        : heap
          ? and(
              trace.retains ? no : yes,
              ...events
                .filter((e) => e.captured)
                .map((e): IR => ['released', events.filter((v) => v.id === e.id)]),
            )
          : ['released', events]
      check(
        path.pc,
        condition,
        (!capacity && !heap && leak) || root.source,
        capacity
          ? 'CAPACITY_EXCEEDED'
          : heap
            ? 'OBJECT_RETAINED'
            : leak
              ? 'RESOURCE_LEAK'
              : 'RESOURCE_LIFECYCLE',
      )
      Object.assign(checks.at(-1)!, { exit, events })
    } else if (!['nullSafety', 'business'].includes(plan.kind)) throw new InvalidCore('Missing exit trace')
    if (induction) {
      const next = vector(path.value)
      if (next.length !== induction.arity) throw new InvalidCore('Induction transition arity mismatch')
      next.forEach((x) => measure(x))
      const preserved = predicate([stored(path.value)], path.pc)
      // The merged transition is total. Keep the two explicit
      // premises required by the generic Reach induction proof.
      const guard: IR = ['true']
      const goal: IR = ['implies', pre, ['implies', guard, preserved]]
      measure(goal)
      induction.steps.push({ path: guard, next, goal: checks.length })
      checks.push({
        phase,
        code: 'INVARIANT_STEP',
        source: root.source,
        goal,
        origin: origin(obligation('step')),
      })
    }
    const env = [...inputs, path.value]
    for (const g of posts) {
      current = g.id
      const ok = run(contract.ensures[g.index].fn, env, path.pc)[0].value.x
      check(path.pc, ok, g.source, 'CONTRACT_FAILED')
    }
  }
  const proved = new Set(
    checks
      .filter((c) => c.code === 'CONTRACT_FAILED')
      .map((c) => c.origin!.exit + '/' + c.origin!.obligation),
  )
  if (!paths.length || paths.some((_, i) => posts.some((g) => !proved.has(i + '/' + g.id))))
    throw new InvalidCore('Incomplete normal exit obligations')
  if (plan.kind === 'nullSafety') checks.splice(0, checks.length, ...selectNullChecks(checks))
  if (plan.kind === 'nullSafety' && !checks.some((c) => c.phase === 'post'))
    check(pre, yes, root.source, 'NULL_SAFETY')
  return {
    evidence: u.evidence,
    kind: plan.kind,
    domain,
    pre: induction ? yes : pre,
    induction,
    checks,
    vars,
    recurrences,
    models: [
      ...(recurrences.length
        ? [
            'Lean checks finite evaluation and termination of every register recurrence over bigint, assuming an unbounded stack.',
          ]
        : []),
      ...(root.returned
        ? ['Direct calls on a returned expression closure with immutable scalar captures.']
        : []),
      ...(root.frame
        ? [
            'Flat input records may alias. Every write is checked by address and field. Parameters in postconditions use entry snapshots.',
          ]
        : []),
      ...(!['nullSafety', 'business'].includes(plan.kind)
        ? [
            'Synchronous acquire / release protocols, fresh handles and disjoint input trees. Only return, throw and live callback roots are observed.',
          ]
        : []),
      ...(u.types.some((t) => t.kind === 'text')
        ? ['UTF-16 IDs with overapproximated lengths. Concrete rows reconstruct lengths from their IDs.']
        : []),
      ...(u.evidence.length ? ['Fixed ASCII operations replayed in Lean. Regex parsing is trusted.'] : []),
      ...(induction
        ? ['Finite histories by induction. A failing step may start in an unreachable invariant state.']
        : []),
      'Typed scalar inputs, unbounded bigint and safe integer number operations. Direct calls use stable source bindings.',
    ],
  }
}
