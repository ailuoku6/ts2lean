import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { verifyUnit, type ExtensionOptions, type ExtensionUnit } from './extension.js'
import { buildLowering, type LoweringPair } from './transforms.js'
import type { Source } from './public-types.js'

type Action = 'put' | 'drop' | 'insert' | 'fire' | 'drain' | 'guarded' | 'resume' | 'overwrite'
export interface LifetimeEvent {
  source: ['bind' | 'alias', number, number] | ['read' | 'dispose' | 'exportRef', number]
  op: 'acquire' | 'release' | 'use' | 'escape'
  id: number
  transfer?: number
  service?: number
  factory?: boolean
}
export type ModelRule = { id: string; origin?: Source } & (
  | ({ kind: 'lowering' } & LoweringPair)
  | { kind: 'paths'; paths: readonly (readonly LifetimeEvent[])[]; violation?: number }
  | {
      kind: 'lifecycle'
      strategy: 'slot' | 'collection' | 'recurring'
      actions: Action[][]
      cleanup: Action[]
      fenced?: boolean
    }
  | { kind: 'unsafeRun'; initial: number; actions: Action[] }
  | { kind: 'lateRegistration'; guard: boolean }
  | { kind: 'capacity'; limit: number; guarded: boolean }
  | { kind: 'worklist'; edges: [number, number][]; root: number; order: number[] }
  | { kind: 'reachability'; edges: [number, number][]; target: number; reachable: boolean }
  | { kind: 'library'; sha256: string; theorems: string[] }
)
export interface ModelRules {
  apiVersion: 1
  mode: 'model'
  id: string
  rules: readonly ModelRule[]
}
export interface TrustedLibrary {
  source: string
  model: string[]
}
const digest = (s: string) => createHash('sha256').update(s).digest('hex')
function valid(ok: unknown, why = 'Invalid model rule'): asserts ok {
  if (!ok) throw Error(why)
}
function nat(n: number) {
  valid(Number.isSafeInteger(n) && n >= 0, 'Expected natural number')
  return n
}
function list<T>(xs: readonly T[], min = 0, max = 4096) {
  valid(Array.isArray(xs) && xs.length >= min && xs.length <= max, 'Invalid model list length')
  return Array.from(xs)
}
function bool(x: boolean) {
  valid(typeof x === 'boolean')
  return x
}
function fields(x: object, names: string) {
  valid(
    x &&
      Object.getPrototypeOf(x) === Object.prototype &&
      Object.keys(x).every((k) => names.split(' ').includes(k)),
    'Unexpected model field',
  )
}
function actions(xs: Action[]) {
  return (
    '[' +
    list(xs)
      .map((x) => {
        valid(['put', 'drop', 'insert', 'fire', 'drain', 'guarded', 'resume', 'overwrite'].includes(x))
        return '.' + x
      })
      .join(',') +
    ']'
  )
}
function lifetime(r: Extract<ModelRule, { kind: 'paths' }>) {
  const moves: string[] = [],
    paths: string[] = [],
    sources: string[] = []
  let count = 0
  for (const path of list(r.paths, 1, 512)) {
    const events: string[] = [],
      code: string[] = []
    for (const e of list(path)) {
      valid(++count <= 8192, 'Too many lifetime events')
      fields(e, 'source op id transfer service factory')
      valid(['acquire', 'release', 'use', 'escape'].includes(e.op))
      events.push('.' + e.op + ' ' + nat(e.id))
      const [op, x, y] = list(e.source, 2, 3)
      valid(
        ['bind', 'alias', 'read', 'dispose', 'exportRef'].includes(String(op)) &&
          typeof op === 'string' &&
          typeof x === 'number' &&
          e.source.length === (op === 'bind' || op === 'alias' ? 3 : 2),
      )
      code.push('.' + op + ' ' + nat(x) + (e.source.length === 3 ? ' ' + nat(y as number) : ''))
      if (e.factory !== undefined) bool(e.factory)
      if (e.service !== undefined) nat(e.service)
      if (e.transfer !== undefined) {
        const id = nat(e.transfer)
        valid(id > 0 && e.op === 'release')
        const prefix = e.service ? '.move 0 ' + e.service + ', .move ' + e.service : '.move 0'
        moves.push(
          e.factory
            ? 'Ownership.ownerAfter (some 0) [.move 0 ' + id + '] = some (some ' + id + ')'
            : 'Ownership.handoff (some 0) [' + prefix + ' ' + id + ', .close ' + id + '] = true',
        )
      } else valid(!e.factory)
    }
    paths.push('[' + events.join(', ') + ']')
    sources.push('[' + code.join(', ') + ']')
  }
  valid(count > 0, 'No lifetime observations')
  const traces = '[' + paths.join(', ') + ']'
  const bad = r.violation !== undefined
  if (bad) valid(nat(r.violation!) < paths.length, 'Unknown violation path')
  const claim = bad ? 'Resources.Violates ' + traces + ' ' + r.violation : 'Resources.Safe ' + traces
  return {
    bad,
    body:
      ['Ownership.Matches [' + sources.join(', ') + '] ' + traces, ...moves, claim].join(' ∧ ') +
      ' := ⟨Ownership.translation _ _ (by rfl), ' +
      moves.map(() => '(by decide), ').join('') +
      'by apply Resources.' +
      (bad ? 'reject' : 'certify') +
      ' <;> decide⟩',
  }
}
function graphTerm(edges: [number, number][]) {
  return (
    '[' +
    edges
      .map((edge) => {
        const [a, b] = list(edge, 2, 2)
        return '(' + nat(a) + ',' + nat(b) + ')'
      })
      .join(',') +
    ']'
  )
}
function reach(r: Extract<ModelRule, { kind: 'reachability' }>) {
  const target = nat(r.target)
  const edges = list(r.edges, 0, 128)
  const graph = graphTerm(edges)
  const prev = new Map([[0, 0]])
  for (const node of prev.keys())
    for (const [a, b] of edges) if (a === node && !prev.has(b)) prev.set(b, node)
  const prop = 'Ownership.Reach ' + graph + ' 0 ' + target
  if (!bool(r.reachable))
    return {
      bad: false,
      body:
        '¬ ' + prop + ' := by apply Ownership.separated _ [' + [...prev.keys()].join(',') + '] <;> decide',
    }
  valid(prev.has(target), 'No reachability witness')
  let proof = ''
  for (let v = target; v !== 0; v = prev.get(v)!)
    proof += '  apply Ownership.Reach.hop (a := ' + prev.get(v) + ')\n'
  return { bad: true, body: prop + ' := by\n' + proof + '  exact Ownership.Reach.start\n  all_goals decide' }
}
function compile(r: Exclude<ModelRule, { kind: 'library' | 'lowering' }>) {
  const keys = (s: string) => fields(r, 'kind id origin ' + s)
  switch (r.kind) {
    case 'paths':
      keys('paths violation')
      return lifetime(r)
    case 'worklist': {
      keys('edges root order')
      const graph = graphTerm(list(r.edges, 0, 128))
      const root = nat(r.root)
      const order = list(r.order, 0, 128).map(nat)
      const all = '([' + [root, ...order].join(',') + '] : List Nat)'
      return {
        bad: false,
        body:
          all +
          '.Nodup ∧ ∀ v, v ∈ ' +
          all +
          ' ↔ Ownership.Reach ' +
          graph +
          ' ' +
          root +
          ' v := Worklist.exact_order ' +
          graph +
          ' ' +
          root +
          ' [' +
          order.join(',') +
          '] (by decide)',
      }
    }
    case 'reachability':
      keys('edges target reachable')
      return reach(r)
    case 'unsafeRun':
      keys('actions initial')
      return {
        bad: true,
        body: 'Ownership.execute ' + nat(r.initial) + ' ' + actions(r.actions) + ' ≠ some 0 := by decide',
      }
    case 'lateRegistration':
      keys('guard')
      return {
        bad: !bool(r.guard),
        body: 'Ownership.resumed false ' + r.guard + ' = ' + (r.guard ? 'some 0' : 'none') + ' := by decide',
      }
    case 'capacity': {
      keys('limit guarded')
      const n = nat(r.limit)
      valid(n < Number.MAX_SAFE_INTEGER)
      return {
        bad: !bool(r.guarded),
        body: r.guarded
          ? '∀ n, Ownership.sizeAfter ' + n + ' true n ≤ ' + n + ' := Ownership.bounded _ _ rfl'
          : 'Ownership.sizeAfter ' +
            n +
            ' false ' +
            (n + 1) +
            ' > ' +
            n +
            ' := by rw [Ownership.unbounded]; decide',
      }
    }
    case 'lifecycle': {
      keys('actions strategy cleanup fenced')
      const { strategy } = r
      valid(['slot', 'collection', 'recurring'].includes(strategy))
      const ops = '[' + list(r.actions, 1).map(actions).join(',') + ']'
      if (r.fenced !== undefined) bool(r.fenced)
      const proof = 'by apply Ownership.' + strategy + ' <;> decide'
      return {
        bad: false,
        body:
          'Ownership.Clean ' +
          ops +
          ' ' +
          actions(r.cleanup) +
          ' ' +
          (strategy === 'recurring' ? 1 : 0) +
          (r.fenced
            ? ' ∧ Ownership.resumed false true = some 0 := ⟨' + proof + ', by decide⟩'
            : ' := ' + proof),
      }
    }
    default:
      throw Error('Unknown model rule')
  }
}

export function modelRules(input: ModelRules): ModelRules {
  const set = structuredClone(input)
  fields(set, 'id mode apiVersion rules')
  valid(
    set.mode === 'model' &&
      set.apiVersion === 1 &&
      typeof set.id === 'string' &&
      /^[A-Za-z][\w.-]{0,127}$/.test(set.id),
  )
  const names = new Set<string>()
  for (const r of list(set.rules, 1, 2048)) {
    valid(
      typeof r.id === 'string' && /^[A-Za-z][\w]{0,127}$/.test(r.id) && !names.has(r.id),
      'Invalid or duplicate model id',
    )
    names.add(r.id)
    if (r.origin !== undefined) {
      fields(r.origin, 'file line column')
      valid(
        typeof r.origin.file === 'string' &&
          r.origin.file &&
          nat(r.origin.line) > 0 &&
          nat(r.origin.column) > 0,
      )
    }
    if (r.kind === 'library') {
      fields(r, 'kind id sha256 theorems')
      valid(set.rules.length === 1 && typeof r.sha256 === 'string' && /^[a-f0-9]{64}$/.test(r.sha256))
      const goals = list(r.theorems, 1)
      valid(
        new Set(goals).size === goals.length &&
          goals.every((n) => typeof n === 'string' && /^[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*$/.test(n)),
      )
    } else if (r.kind === 'lowering') {
      fields(r, 'kind id origin source target')
      valid(
        set.rules.every((x) => x.kind === 'lowering'),
        'Keep lowering batches separate',
      )
      list(r.source, 1, 8192)
      list(r.target, 1, 8192)
    } else compile(r)
  }
  return set
}

export async function verifyModelRules(
  input: ModelRules,
  options: ExtensionOptions & { library?: TrustedLibrary } = {},
) {
  const set = modelRules(input)
  const first = set.rules[0]
  const violations: string[] = []
  let unit: ExtensionUnit
  if (first.kind === 'library') {
    const lib = structuredClone(options.library)
    valid(lib && digest(lib.source) === first.sha256, 'Missing or stale trusted library')
    unit = {
      source: lib.source,
      model: lib.model,
      obligations: first.theorems.map((theorem) => ({ theorem })),
    }
  } else if (first.kind === 'lowering') {
    const lowered = buildLowering(
      set.rules as readonly LoweringPair[],
      set.rules.map((r) => r.id),
    )
    unit = { ...lowered, obligations: lowered.obligations.slice(3) }
  } else {
    const core = readFileSync(new URL('../formal/Lifetimes.lean', import.meta.url), 'utf8').replace(
      /^import Std\r?\n/m,
      '',
    )
    const declarations = [core, 'set_option maxRecDepth 4096', 'set_option maxHeartbeats 4000000']
    for (const r of set.rules) {
      valid(r.kind !== 'library' && r.kind !== 'lowering')
      const { body, bad } = compile(r)
      if (bad) violations.push(r.id)
      declarations.push('theorem ' + r.id + ' : ' + body)
    }
    unit = {
      source: declarations.join('\n'),
      obligations: set.rules.map((r) => ({ theorem: r.id, origin: r.origin })),
      model: [
        'Lifetime and ownership models on extracted paths, actions and graphs. Trusted extraction, atomic acquisition and synchronous nonthrowing cleanup. A proven violation fails the business check.',
      ],
    }
  }
  const data = JSON.stringify(set, null, 2) + '\n'
  return verifyUnit(set.id, unit, options, {
    data,
    sha256: digest(data),
    violations,
  })
}
