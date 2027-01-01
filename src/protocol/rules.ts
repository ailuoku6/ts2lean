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
export interface Contract {
  products?: readonly ProductBound[]
  resources?: readonly { acquire: string; release: string }[]
  id: string
  target: RuleRef
  requires?: RuleRef
  ensures: readonly Formula[] | Formula
}
export interface Machine {
  id: string
  init: RuleRef
  step: RuleRef
  invariant: RuleRef
  stepEnsures?: readonly Formula[]
}
export interface Equivalent {
  id: string
  source: RuleRef
  target: RuleRef
  requires?: RuleRef
  observe?: 'result'
}
export interface StateHook {
  symbol: RuleRef
  initialArg: 0
  valueSlot: 0
  setterSlot: 1
  update: 'functional-or-value'
  scheduling: 'serial'
}
export interface EventProperty {
  component: RuleRef
  prop: string
  payload: 'none' | 'boolean' | 'bigint' | 'number'
}
export type Mapping = (StateHook & { kind: 'stateHook' }) | (EventProperty & { kind: 'eventProperty' })
export interface PageInvariant {
  captures?: 'snapshot'
  id: string
  target: RuleRef
  predicate: RuleRef
  stepEnsures?: readonly Formula[]
}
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
