import { modelRules, type ModelRules } from './model-rules.js'
import { symbolicRules, type SymbolicRules } from './symbolic-types.js'
/** Data only. References are relative to the project's tsconfig, never evaluated as JS. */
export interface RuleRef {
  file: string
  export: string
}
export type Formula =
  | RuleRef
  | { kind: 'all' | 'any'; items: readonly Formula[] }
  | { kind: 'when'; guard: RuleRef; then: Formula }
  | { kind: 'forall' | 'exists'; type: 'bigint' | 'boolean'; body: Formula }

export interface ProductBound {
  left: number
  right: number
  min: number
  max: number
}
export const productBound = (left: number, right: number, min: number, max: number): ProductBound => ({
  left,
  right,
  min,
  max,
})
export const resourcePair = (acquire: string, release: string) => ({ acquire, release })
interface Contract {
  products?: readonly ProductBound[]
  resources?: readonly { acquire: string; release: string }[]
  id: string
  target: RuleRef
  requires?: RuleRef
  ensures: readonly Formula[] | Formula
}
interface Machine {
  id: string
  init: RuleRef
  step: RuleRef
  invariant: RuleRef
  stepEnsures?: readonly Formula[]
}
interface Equivalent {
  id: string
  source: RuleRef
  target: RuleRef
  requires?: RuleRef
  observe?: 'result'
}
interface StateHook {
  symbol: RuleRef
  initialArg: 0
  valueSlot: 0
  setterSlot: 1
  update: 'functional-or-value'
  scheduling: 'serial'
}
interface EventProperty {
  component: RuleRef
  prop: string
  payload: 'none' | 'boolean' | 'bigint' | 'number'
}
export type Mapping = (StateHook & { kind: 'stateHook' }) | (EventProperty & { kind: 'eventProperty' })
interface PageInvariant {
  captures?: 'snapshot'
  id: string
  target: RuleRef
  predicate: RuleRef
  stepEnsures?: readonly Formula[]
}
export const stateHook = (c: StateHook) => ({ ...c, kind: 'stateHook' as const })
export const eventProperty = (c: EventProperty) => ({ ...c, kind: 'eventProperty' as const })
export const pageInvariant = (c: PageInvariant) => ({ ...c, kind: 'pageInvariant' as const })
export type BusinessRule =
  | (PageInvariant & { kind: 'pageInvariant' })
  | (Contract & { kind: 'contract' })
  | (Machine & { kind: 'machine' })
  | (Equivalent & { kind: 'equivalent' })
export interface RuleSet {
  apiVersion: 1
  id: string
  mappings?: readonly Mapping[]
  rules: readonly BusinessRule[]
}
export const ref = (file: string, name: string): RuleRef => ({ file, export: name })
export const contract = (c: Contract) => ({ ...c, kind: 'contract' as const })
export const machine = (m: Machine) => ({ ...m, kind: 'machine' as const })
export const equivalent = (e: Equivalent) => ({ ...e, kind: 'equivalent' as const })
export const all = (...items: Formula[]): Formula => ({ kind: 'all', items })
export const any = (...items: Formula[]): Formula => ({ kind: 'any', items })
export const when = (guard: RuleRef, then: Formula): Formula => ({ kind: 'when', guard, then })
export const forall = (type: 'bigint' | 'boolean', body: Formula): Formula => ({ kind: 'forall', type, body })
export const exists = (type: 'bigint' | 'boolean', body: Formula): Formula => ({ kind: 'exists', type, body })

function valid(test: unknown, message: string): asserts test {
  if (!test) throw Error('Invalid rules: ' + message)
}
function fields(v: unknown, names: string[]) {
  valid(
    v && typeof v === 'object' && !Array.isArray(v) && Object.getPrototypeOf(v) === Object.prototype,
    'expected object',
  )
  for (const k of Object.keys(v)) valid(names.includes(k), 'unexpected field ' + k)
}
function entries<T>(xs: readonly T[], key: string): T[] {
  valid(Array.isArray(xs) && xs.length > 0 && xs.length <= 128, key + ' must contain 1..128 entries')
  return Array.from(xs)
}
function checkRef(r: RuleRef, imported = false) {
  fields(r, ['file', 'export'])
  valid(
    typeof r.file === 'string' &&
      r.file.length > 0 &&
      r.file.length <= 1024 &&
      !/[\x00-\x1f]/.test(r.file) &&
      (imported || /\.[cm]?tsx?$/.test(r.file)) &&
      typeof r.export === 'string' &&
      /^[A-Za-z_$][\w$]*$/.test(r.export),
    'expected {file, export} pointing to a named TS function',
  )
}
export function defineRules(input: ModelRules): ModelRules
export function defineRules(input: SymbolicRules): SymbolicRules
export function defineRules(input: RuleSet): RuleSet
export function defineRules(
  input: RuleSet | SymbolicRules | ModelRules,
): RuleSet | SymbolicRules | ModelRules {
  if (input && 'mode' in input) return input.mode === 'model' ? modelRules(input) : symbolicRules(input)
  const set = structuredClone(input)
  const id = (x: string) => typeof x === 'string' && /^[A-Za-z][\w.-]{0,127}$/.test(x)
  fields(set, ['apiVersion', 'id', 'rules', 'mappings'])
  valid(set.apiVersion === 1 && id(set.id), 'expected apiVersion 1 and an extension id')
  const mapped = new Set<string>()
  if (set.mappings !== undefined)
    for (const m of entries(set.mappings, 'mappings')) {
      let key: string
      if (m.kind === 'stateHook') {
        fields(m, ['kind', 'symbol', 'initialArg', 'valueSlot', 'setterSlot', 'update', 'scheduling'])
        checkRef(m.symbol, true)
        valid(
          m.initialArg === 0 &&
            m.valueSlot === 0 &&
            m.setterSlot === 1 &&
            m.update === 'functional-or-value' &&
            m.scheduling === 'serial',
          'unsupported hook model',
        )
        key = JSON.stringify([m.kind, m.symbol.file, m.symbol.export])
      } else {
        fields(m, ['kind', 'component', 'prop', 'payload'])
        valid(
          m.kind === 'eventProperty' &&
            typeof m.prop === 'string' &&
            /^on[A-Z]\w*$/.test(m.prop) &&
            ['none', 'boolean', 'bigint', 'number'].includes(m.payload),
          'expected a scalar event payload',
        )
        checkRef(m.component, true)
        key = JSON.stringify([m.kind, m.component.file, m.component.export, m.prop])
      }
      valid(!mapped.has(key), 'duplicate mapping')
      mapped.add(key)
    }
  const names = new Set<string>()
  let budget = 2048
  function formula(t: Formula, depth = 0): void {
    valid(--budget >= 0 && depth < 32, 'formula size or depth limit')
    valid(t && typeof t === 'object', 'empty formula')
    if (!('kind' in t)) return checkRef(t)
    switch (t.kind) {
      case 'all':
      case 'any':
        fields(t, ['kind', 'items'])
        entries(t.items, t.kind).forEach((x) => formula(x, depth + 1))
        break
      case 'when':
        fields(t, ['kind', 'guard', 'then'])
        checkRef(t.guard)
        formula(t.then, depth + 1)
        break
      case 'forall':
      case 'exists':
        fields(t, ['kind', 'type', 'body'])
        valid(t.type === 'bigint' || t.type === 'boolean', 'quantifier type')
        formula(t.body, depth + 1)
        break
      default:
        throw Error('Invalid rules: unknown formula')
    }
  }
  for (const r of entries(set.rules, 'rules')) {
    valid(r && id(r.id) && !names.has(r.id), 'missing or duplicate rule id')
    names.add(r.id)
    switch (r.kind) {
      case 'contract':
        fields(r, ['id', 'kind', 'target', 'requires', 'ensures', 'products', 'resources'])
        if (r.products !== undefined)
          for (const b of entries(r.products, 'products')) {
            fields(b, ['left', 'right', 'min', 'max'])
            valid(
              [b.left, b.right, b.min, b.max].every(Number.isSafeInteger) &&
                b.min <= b.max &&
                b.left >= 0 &&
                b.right >= 0,
              'expected safe integer product bounds and indices',
            )
          }
        if (r.resources !== undefined) {
          const keys = new Set<string>()
          for (const pair of entries(r.resources, 'resources')) {
            fields(pair, ['acquire', 'release'])
            for (const key of [pair.acquire, pair.release]) {
              valid(
                typeof key === 'string' && /^[A-Za-z_$][\w$]*$/.test(key) && !keys.has(key),
                'expected distinct resource symbols',
              )
              keys.add(key)
            }
          }
        }
        checkRef(r.target)
        if (r.requires !== undefined) checkRef(r.requires)
        if (Array.isArray(r.ensures)) entries(r.ensures, 'ensures').forEach((x) => formula(x))
        else formula(r.ensures as Formula)
        break
      case 'pageInvariant':
        fields(r, ['id', 'kind', 'target', 'predicate', 'stepEnsures', 'captures'])
        valid(r.captures === undefined || r.captures === 'snapshot', 'expected snapshot captures')
        checkRef(r.target)
        checkRef(r.predicate)
        valid(
          set.mappings?.some((m) => m.kind === 'stateHook') &&
            set.mappings.some((m) => m.kind === 'eventProperty'),
          'page requires stateHook and eventProperty mappings',
        )
        if (r.stepEnsures !== undefined) entries(r.stepEnsures, 'stepEnsures').forEach((x) => formula(x))
        break
      case 'machine':
        fields(r, ['id', 'kind', 'init', 'step', 'invariant', 'stepEnsures'])
        checkRef(r.init)
        checkRef(r.step)
        checkRef(r.invariant)
        if (r.stepEnsures !== undefined) entries(r.stepEnsures, 'stepEnsures').forEach((x) => formula(x))
        break
      case 'equivalent':
        fields(r, ['id', 'kind', 'source', 'target', 'requires', 'observe'])
        checkRef(r.source)
        checkRef(r.target)
        if (r.requires !== undefined) checkRef(r.requires)
        valid(r.observe === undefined || r.observe === 'result', 'only result equivalence is supported')
        break
      default:
        throw Error('Invalid rules: unknown rule kind')
    }
  }
  valid(!set.mappings || set.rules.some((r) => r.kind === 'pageInvariant'), 'unused page mappings')
  return set
}
