import type { Source, SafetyCheck } from '../public-types.js'
export type Kind = SafetyCheck | 'business'
export interface Event {
  event: 'acquire' | 'release'
  id: number
  source: Source
}
export type IR =
  | ['int', string]
  | ['var', number]
  | ['true']
  | ['false']
  | ['not', IR]
  | ['ite', IR, IR, IR]
  | ['released', Event[]]
  | ['liveCount', Event[]]
  | ['+' | '-' | '*' | '/' | '%' | '<' | '>' | '<=' | '>=' | '=' | 'and' | 'or' | 'implies', IR, IR]
export interface Variable {
  name: string
  kind: string
  literals?: string[]
  values?: number[]
}
export type ScalarKind = 'number' | 'bigint' | 'boolean' | 'string'
export interface Check {
  /** Core obligation refined into this path-specific check. */
  origin?: { owner: string; obligation: number; exit?: number }
  phase: 'pre' | 'post'
  code: string
  source: Source
  goal: IR
  events?: Event[]
  exit?: string
}
export interface Induction {
  arity: number
  invariant: IR
  initial: IR[]
  base: number
  steps: { path: IR; next: IR[]; goal: number }[]
}
export interface Recurrence {
  arity: number
  rank: number
  summary: IR
  safety: IR[]
  cases: { guard: IR; result: IR | { args: IR[]; add?: IR } }[]
  boolean: boolean
}
export interface Model {
  evidence?: readonly import('./cfg.js').Evidence[]
  recurrences: Recurrence[]
  induction?: Induction
  vars: Variable[]
  domain: IR
  pre: IR
  checks: Check[]
  models: string[]
  kind: Kind
}
