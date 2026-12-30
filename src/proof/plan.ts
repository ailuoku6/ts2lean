import type { CheckedUnit } from '../core/validate.js'
import { candidate, type Definition, type Span, type Term } from '../core/program.js'
import type { Kind, IR, Check, Model, Variable } from '../core/formula.js'

import { InvalidCore, requireChecked } from '../core/validate.js'
import type { Source } from '../public-types.js'
type Requirement =
  | { kind: 'lemma'; callee: string }
  | { kind: 'recompute'; evidence: number }
  | { kind: 'preSafety' | 'post'; clause: Term; index: number }
  | {
      kind:
        | 'feasible'
        | 'safety'
        | 'base'
        | 'step'
        | 'termination'
        | 'invariant'
        | 'frame'
        | 'translation'
        | 'policy'
    }
interface Origin {
  id: number
  owner: string
  source: Source
  dependsOn: number[]
}
export type ProofObligation = Origin &
  (
    | ({ stage: 'planned'; source: Span } & Requirement)
    | {
        stage: 'formula'
        kind: 'preSafety' | 'safety' | 'post' | 'base' | 'step' | 'cutoff' | 'frame'
        formula: IR
        check: Check
      }
  )
export type PlannedObligation = Extract<ProofObligation, { stage: 'planned' }>
export type FormulaObligation = Extract<ProofObligation, { stage: 'formula' }>
export interface FormulaBundle {
  vars: Variable[]
  domain: IR
  pre: IR
  obligations: FormulaObligation[]
}
export function formulas(m: Model): FormulaBundle {
  const obligations = m.checks.map((check, id): FormulaObligation => {
    if (!check.origin) throw new InvalidCore('Missing formula origin')
    const kind =
      check.code === 'INVALID_INITIAL_STATE'
        ? 'base'
        : check.code === 'INVARIANT_STEP'
          ? 'step'
          : check.code === 'FRAME_VIOLATION'
            ? 'frame'
            : check.code === 'UNROLL_LIMIT'
              ? 'cutoff'
              : check.phase === 'pre'
                ? 'preSafety'
                : check.code === 'CONTRACT_FAILED'
                  ? 'post'
                  : 'safety'
    return {
      stage: 'formula',
      id,
      owner: check.origin.owner,
      kind,
      source: check.source,
      formula: check.goal,
      check,
      dependsOn: [],
    }
  })
  return { vars: m.vars, domain: m.domain, pre: m.pre, obligations }
}

export interface ModelRef {
  id: string
  revision: number
  effects: readonly ('read' | 'write' | 'suspend' | 'throw')[]
}
function models(checked: CheckedUnit) {
  const entries = new Map<string, ModelRef>()
  function add(id: string, ...effects: ModelRef['effects']) {
    entries.set(id, Object.freeze({ id, revision: 1, effects: Object.freeze(effects) }))
  }
  add('typed-values')
  const u = checked.unit
  for (const t of u.types) add('type.' + t.kind)
  for (const f of u.functions)
    for (const b of f.blocks) {
      if (b.end.kind === 'await') add('await', 'suspend', 'throw')
      for (const { op } of b.instructions) {
        if (op.kind === 'call' && op.call.callee.kind === 'builtin') add(op.call.callee.op, 'read')
        else if (op.kind === 'region') add('region', 'read', 'write')
        else if (op.kind === 'store') add('store', 'write')
        else if (op.kind === 'load') add('load', 'read')
        else if (op.kind === 'assert') add('assert.' + op.code, 'throw')
        else if (op.kind === 'binary' || op.kind === 'unary') add(op.op)
        else add(op.kind)
      }
    }
  return Object.freeze([...entries.values()])
}
type Limits = { unroll?: number; interval?: readonly [number, number] }
export interface ProofPlan {
  scope: Readonly<Limits & { kind: 'contract' | 'bounded' }>
  maxLive?: number
  models: readonly ModelRef[]
  reason: string

  checked: CheckedUnit
  kind: Kind
  strategy: 'scalar' | 'structural'
  translation: boolean
  obligations: readonly PlannedObligation[]
}

function obligations(
  d: Definition,
  kind: Kind,
  translation: boolean,
  out: PlannedObligation[],
  callees: string[] = [],
) {
  const dependencies = out
    .filter(
      (g) => g.kind === 'translation' || g.kind === 'recompute' || (!translation && g.kind === 'invariant'),
    )
    .map((g) => g.id)
  const start = out.length
  const add = (o: Requirement, source = d.source) => {
    const id = out.length
    const local = out.slice(start)
    const dependsOn = local
      .filter((g) => {
        if (o.kind === 'translation') return g.kind === 'safety' || g.kind === 'termination'
        if (o.kind === 'invariant') return g.kind === 'base' || g.kind === 'step' || g.kind === 'termination'
        if (o.kind === 'post' || o.kind === 'policy')
          return g.kind === 'frame' || g.kind === 'safety' || g.kind === 'feasible' || g.kind === 'invariant'
        return g.kind === 'preSafety'
      })
      .map((g) => g.id)
    out.push({ ...o, stage: 'planned', id, owner: d.id, source, dependsOn: [...dependencies, ...dependsOn] })
  }
  d.requires.forEach(({ term, source }, index) => add({ kind: 'preSafety', clause: term, index }, source))
  add({ kind: 'feasible' })
  for (const callee of callees) {
    add({ kind: 'lemma', callee })
    const link = out.at(-1)!
    link.dependsOn.push(...out.filter((g) => g.owner === callee && g.kind === 'post').map((g) => g.id))
    dependencies.push(link.id)
  }
  if (d.frame) add({ kind: 'frame' })
  add({ kind: 'safety' })
  if (d.iteration || d.seed || d.body.kind === 'fold') {
    add({ kind: 'base' })
    add({ kind: 'step' })
    if (d.iteration || d.body.kind === 'fold') add({ kind: 'termination' })
    add({ kind: 'invariant' })
  }
  if (kind === 'business') {
    d.posts.forEach(({ term, source }, index) => add({ kind: 'post', clause: term, index }, source))
    if (d.policy) add({ kind: 'policy' })
  }
  if (translation) add({ kind: 'translation' })
}

export function modularPlan(checked: CheckedUnit) {
  return checked.unit.program.some((d) => d.lemma)
}
export function collectionPlan(checked: CheckedUnit) {
  const u = checked.unit
  return (
    u.types.some((t) => ['set', 'map', 'opaque', 'option'].includes(t.kind)) ||
    u.functions.some((f) =>
      f.blocks.some((b) =>
        b.instructions.some(
          ({ op }) =>
            op.kind === 'call' &&
            op.call.callee.kind === 'builtin' &&
            (['equal', 'subset'].includes(op.call.callee.op) ||
              (op.call.callback &&
                u.layouts.some((l) => u.types[l.type].kind === 'array' && l.maxLength === undefined))),
        ),
      ),
    )
  )
}

export function plan(
  checked: CheckedUnit,
  kind: Kind,
  translation: boolean,
  maxLive?: number,
  limits: Limits = {},
): ProofPlan {
  const { unroll, interval } = limits
  if (
    (unroll !== undefined && (!Number.isSafeInteger(unroll) || unroll < 0)) ||
    (interval &&
      (interval.length !== 2 || !interval.every(Number.isSafeInteger) || interval[0] > interval[1]))
  )
    throw new InvalidCore('Invalid proof scope')
  const scope = Object.freeze({
    kind: unroll !== undefined || interval ? ('bounded' as const) : ('contract' as const),
    unroll,
    interval: interval && Object.freeze([interval[0], interval[1]] as const),
  })
  requireChecked(checked)
  const { program } = checked.unit
  const goals: PlannedObligation[] = checked.unit.evidence.map((_, id) => ({
    stage: 'planned',
    owner: program.at(-1)!.id,
    kind: 'recompute',
    id,
    source: program.at(-1)!.source,
    dependsOn: [],
    evidence: id,
  }))
  const inferred = program.some((d) => d.iteration?.infer)
  const modular = !translation && modularPlan(checked)
  for (const [i, d] of program.entries()) {
    if (!translation && !modular && i !== checked.unit.root && !d.iteration?.infer) continue
    const callees = modular
      ? checked.unit.functions[i].blocks.flatMap((b) =>
          b.instructions.flatMap(({ op }) =>
            op.kind === 'call' && op.call.callee.kind === 'direct' ? [program[op.call.callee.fn].id] : [],
          ),
        )
      : []
    obligations(d, kind, translation, goals, callees)
  }
  const strategy =
    modular || collectionPlan(checked) || goals.some((g) => g.kind === 'invariant') ? 'structural' : 'scalar'
  for (const g of goals) {
    Object.freeze(g.dependsOn)
    Object.freeze(g)
  }
  const reason = inferred
    ? 'Finite evaluation by induction over register transitions'
    : program.at(-1)!.body.kind === 'fold'
      ? 'Structural induction over finite tagged trees'
      : modular
        ? 'Source-linked lemmas with checked call preconditions'
        : collectionPlan(checked)
          ? 'Structural list induction or extensional collection proof'
          : strategy === 'structural'
            ? 'Induction over a decreasing register or finite event history'
            : 'Path-sensitive execution with concrete witness search'
  return Object.freeze({
    checked,
    kind,
    strategy,
    translation,
    maxLive,
    scope,
    reason,
    models: models(checked),
    obligations: Object.freeze(goals),
  })
}

// Compare with the roots implied by the checked program. A manifest made
// self-consistent by dropping a clause or an edge must still be rejected.
export function validatePlan(p: ProofPlan) {
  if (!p) throw new InvalidCore('Missing proof plan')
  const expected = plan(p.checked, p.kind, p.translation, p.maxLive, p.scope)
  if (
    p.strategy !== expected.strategy ||
    JSON.stringify(p.scope) !== JSON.stringify(expected.scope) ||
    p.reason !== expected.reason ||
    JSON.stringify(p.models) !== JSON.stringify(expected.models) ||
    JSON.stringify(p.obligations) !== JSON.stringify(expected.obligations)
  )
    throw new InvalidCore('Incomplete or inconsistent obligations')
  if (
    p.kind === 'business' &&
    !p.checked.unit.program.at(-1)!.posts.length &&
    !p.checked.unit.program.at(-1)!.policy
  )
    throw new InvalidCore('Missing business contract')
}

export function clauses(plan: ProofPlan, owner: string, kind: 'preSafety' | 'post') {
  return plan.obligations.flatMap((g) => (g.owner === owner && g.kind === kind && 'clause' in g ? [g] : []))
}

// Match the entire call graph before executing any proof strategy.
export function supports(p: ProofPlan): boolean {
  const u = p.checked.unit
  const root = u.program[u.root]
  if (root.returned && (p.translation || p.kind !== 'business' || p.strategy !== 'scalar')) return false
  const loop = !!u.contracts[u.root].loops.length
  if (root.fieldDomains && (p.translation || (!root.seed && p.strategy !== 'scalar') || loop)) return false
  const bounded = u.layouts.every((l) => u.types[l.type].kind !== 'array' || l.maxLength !== undefined)
  if (
    u.types.some((t) => t.kind === 'array' && u.types[t.item].kind === 'record') &&
    (p.translation || !bounded || u.layouts.some((l) => l.maxLength === 0))
  )
    return false
  if (p.scope.interval && (p.strategy !== 'scalar' || p.translation)) return false
  if (
    root.frame &&
    ((p.translation && (!root.pure || p.models.some((m) => ['store', 'entry', 'address'].includes(m.id)))) ||
      p.strategy !== 'scalar' ||
      p.kind !== 'business' ||
      u.program.some(
        (d) =>
          d !== root &&
          (d.args.some((s) => typeof s !== 'string') ||
            typeof d.body.sort !== 'string' ||
            d.iteration ||
            d.frame),
      ) ||
      root.seed)
  )
    return false
  if (u.program.some((d) => d.iteration?.infer)) {
    return (
      !p.translation &&
      p.kind === 'business' &&
      u.types.every(
        (t) =>
          t.kind === 'int' ||
          t.kind === 'bool' ||
          (t.kind === 'record' && t.fields.every((f) => u.types[f.type].kind === 'int')),
      ) &&
      u.program.every(
        (d) =>
          !d.lemma &&
          !d.seed &&
          !d.policy &&
          !d.allowed &&
          !d.frame &&
          d.args.every((s) => s === 'Int') &&
          (!d.iteration || (d.iteration.infer && (d.body.sort === 'Int' || d.body.sort === 'Bool'))) &&
          (d === root || (!d.requires.length && !d.posts.length)),
      ) &&
      u.functions.every((f) =>
        f.blocks.every((b) =>
          b.instructions.every(
            ({ op }) =>
              op.kind === 'const' ||
              op.kind === 'alloc' ||
              op.kind === 'load' ||
              op.kind === 'unary' ||
              (op.kind === 'binary' && !['div', 'rem'].includes(op.op)) ||
              (op.kind === 'call' && op.call.callee.kind === 'direct' && !u.program[f.id]?.iteration),
          ),
        ),
      )
    )
  }
  if (root.body.kind === 'fold') {
    return (
      !p.translation &&
      p.kind === 'business' &&
      u.program.length === 3 &&
      u.types.every((t) => ['tree', 'int', 'bool'].includes(t.kind)) &&
      u.functions.every((f) =>
        f.blocks.every((b) =>
          b.instructions.every(
            ({ op }) =>
              op.kind === 'fold' ||
              op.kind === 'const' ||
              (op.kind === 'unary' && op.op === 'not') ||
              (op.kind === 'binary' && !['div', 'rem'].includes(op.op)),
          ),
        ),
      )
    )
  }
  if (!p.translation && modularPlan(p.checked)) {
    if (
      p.kind !== 'business' ||
      u.types.some((t) => t.kind !== 'int' && t.kind !== 'bool') ||
      u.program.some(
        (d) =>
          (d !== root && !d.lemma) ||
          !d.posts.length ||
          d.body.sort !== 'Int' ||
          d.args.some((a) => a !== 'Int') ||
          d.allowed ||
          d.seed ||
          d.iteration ||
          d.policy,
      )
    )
      return false
    return u.functions.every((f) =>
      f.blocks.every((b) =>
        b.instructions.every(({ op }) =>
          op.kind === 'call'
            ? f.id < u.program.length &&
              op.call.callee.kind === 'direct' &&
              u.program[op.call.callee.fn].lemma
            : op.kind === 'const' ||
              (op.kind === 'unary' && op.op === 'not') ||
              (op.kind === 'binary' && !['div', 'rem'].includes(op.op)),
        ),
      ),
    )
  }
  if (collectionPlan(p.checked)) {
    if (
      p.translation ||
      p.kind !== 'business' ||
      root.allowed ||
      root.seed ||
      loop ||
      u.evidence.length ||
      u.types.some((t) => ['promise', 'record', 'handle', 'undefined'].includes(t.kind)) ||
      root.args.some(
        (a) =>
          !['Int', 'Text', 'Set', 'Map', 'Table', 'A'].includes(String(a)) &&
          !(typeof a === 'object' && 'list' in a && ['Int', 'Text', 'A'].includes(String(a.list))),
      ) ||
      (u.types.some((t) => t.kind === 'opaque') && root.requires.length) ||
      u.program.some((d) => d.policy || (d !== root && (d.posts.length || d.requires.length)))
    )
      return false
    return u.functions.every((f) =>
      f.blocks.every((b) =>
        b.instructions.every(({ op, out }) => {
          if (op.kind === 'const')
            return op.literal.kind !== 'dyadic' || (!op.literal.scale && BigInt(op.literal.numerator) >= 0n)
          if (op.kind === 'binary')
            return !['concat', 'div', 'rem'].includes(op.op) && u.types[out.type].kind !== 'number'
          if (op.kind === 'unary') {
            if (op.op === 'not') return true
            if (op.op !== 'length') return false
            return f.blocks.some((b) =>
              [...b.params, ...b.instructions.map((i) => i.out)].some(
                (v) => v.id === op.arg && u.types[v.type].kind === 'array',
              ),
            )
          }
          if (op.kind !== 'call' || op.call.callee.kind !== 'builtin') return false
          if (op.call.callback?.indexed) return false
          const name = op.call.callee.op
          if (name === 'Array.reduce')
            return (
              u.types[out.type].kind === 'int' &&
              u.types[u.functions[op.call.callback!.fn].blocks[0].params[1].type].kind === 'int'
            )
          return (
            name.startsWith('Collection.') ||
            ['equal', 'subset', 'Array.map', 'Array.filter', 'Array.every', 'Array.some'].includes(name)
          )
        }),
      ),
    )
  }
  if (p.translation) {
    if (
      p.kind !== 'business' ||
      root.allowed ||
      (root.seed && root.args.length !== 2) ||
      (!root.posts.length && !root.policy) ||
      (loop && (!candidate(root) || typeof root.iteration!.start.sort !== 'string'))
    )
      return false
    if (u.types.some((t) => t.kind === 'text' || (t.kind === 'record' && t.fields.some((f) => f.optional))))
      return false
  } else {
    const trace = p.models.some((m) => m.id === 'trace')
    if (
      trace !== !['business', 'nullSafety'].includes(p.kind) ||
      (p.kind === 'capacity' && !Number.isSafeInteger(p.maxLive))
    )
      return false
    if (
      loop &&
      (u.program.length !== 1 ||
        root.allowed ||
        p.kind !== 'business' ||
        root.args.some((s) => s !== 'Int') ||
        u.types.some(
          (t) =>
            !['int', 'bool', 'undefined'].includes(t.kind) &&
            (t.kind !== 'record' || t.fields.some((f) => u.types[f.type].kind !== 'int')),
        ))
    )
      return false
    if (root.seed) {
      function stateType(s: import('../core/program.js').Sort): boolean {
        if (typeof s === 'string') return ['Bool', 'Int', 'Number', 'Text'].includes(s)
        return (
          'fields' in s &&
          !s.tuple &&
          !s.nullable &&
          !s.optional &&
          !s.variants &&
          !s.settlement &&
          s.fields.every(([, t]) => stateType(t))
        )
      }
      if (
        p.kind !== 'business' ||
        !stateType(root.args[0]) ||
        !root.requires.length ||
        u.layouts[0].columns.some((c) => u.types[c.type].kind === 'text' && !c.allowed)
      )
        return false
    }
    if (u.layouts.reduce((n, l) => n + l.columns.length, 0) > 64) return false
    if (u.program.some((d) => d.policy || (d !== root && (d.requires.length || d.posts.length)))) return false
    if (
      u.types.some(
        (t) =>
          t.kind === 'record' && t.fields.some((f) => ['array', 'promise'].includes(u.types[f.type].kind)),
      )
    )
      return false
  }
  for (const f of u.functions)
    for (const b of f.blocks) {
      const end = b.end
      if (end.kind === 'throw' || end.kind === 'invoke') return false
      if (end.kind === 'await' && (f.id !== u.root || loop || root.seed)) return false
      for (const { op } of b.instructions) {
        if (p.translation) {
          if (
            op.kind === 'trace' ||
            op.kind === 'assert' ||
            (op.kind === 'call' && op.call.callee.kind === 'builtin') ||
            (op.kind === 'const' && op.literal.kind === 'dyadic' && op.literal.scale)
          )
            return false
          continue
        }
        if (loop && !['const', 'binary', 'unary', 'alloc', 'load', 'assert'].includes(op.kind)) return false
        if (loop && op.kind === 'assert' && op.code !== 'ASSERT_FAILED') return false
        switch (op.kind) {
          case 'binary':
            if (loop && (op.op === 'div' || op.op === 'rem')) return false
            break
          case 'store':
            if (!root.frame) return false
            break
          case 'trace':
          case 'const':
          case 'unary':
          case 'regex':
          case 'assert':
          case 'alloc':
            break
          case 'region':
            if (op.external) return false
            break
          case 'load':
            if (op.place.kind === 'element' && !bounded) return false
            break
          case 'call':
            if (op.call.callback && !bounded) return false
            break
          default:
            return false
        }
      }
    }
  return true
}

// All roots are mandatory. IDs are in topological order and are independent
// of theorem spelling. Several obligations may share a kernel theorem.
export function auditPlan(plan: ProofPlan, names: string[]) {
  validatePlan(plan)
  const actual = new Set(names)
  if (!names.length || actual.size !== names.length)
    throw new InvalidCore('Empty or duplicate theorem manifest')
  const required = plan.obligations.map((g, i) => {
    if (g.id !== i || g.dependsOn.some((n) => !Number.isInteger(n) || n >= i || n < 0))
      throw new InvalidCore('Invalid obligation dependency')
    const d = plan.checked.unit.program.find((f) => f.id === g.owner)!
    if (d.body.kind === 'fold') return 'structural'
    if (!plan.translation && modularPlan(plan.checked))
      return d.id + (g.kind === 'feasible' && d.requires.length ? '_feasible' : '_spec')
    if (collectionPlan(plan.checked)) {
      const pre = !!d.requires.length
      return pre && g.kind !== 'post'
        ? 'inputs_feasible'
        : 'goal' + ((g.kind === 'post' ? g.index : 0) + Number(pre))
    }
    if (!plan.translation) return g.kind === 'feasible' ? 'loop_feasible' : 'total'
    const f = g.owner + '_'
    switch (g.kind) {
      case 'lemma':
        return f + 'spec'
      case 'recompute':
        return 'recompute' + g.evidence
      case 'post':
        return f + 'correct' + g.index
      case 'preSafety':
        return f + 'pre_safe'
      case 'frame':
        if (!d.pure) throw new InvalidCore('Unplanned structural frame')
        return f + 'safe'
      case 'safety':
        return f + 'safe'
      case 'translation':
        return f + 'translation'
      case 'feasible':
        return f + 'feasible'
      case 'policy':
        return f + 'checked'
      case 'base':
        return f + (d.seed ? 'initial' : 'iteration')
      case 'step':
      case 'termination':
      case 'invariant':
        return f + (d.seed ? 'invariant' : 'iteration')
    }
  })
  if (!required.length || required.some((name) => !actual.has(name)))
    throw new InvalidCore('Missing or unexpected derived theorem')
  return required
}
