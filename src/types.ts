import type * as ts from 'typescript/unstable/ast'
import type { Checker } from 'typescript/unstable/sync'
import type { Source, SafetyCheck } from './public-types.js'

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
export type FunctionNode = ts.FunctionDeclaration | ts.ArrowFunction | ts.MethodDeclaration
export interface Scalar {
  size?: IR
  scale?: number
  kind: ScalarKind
  x: IR
  tag: IR
}
export type Value =
  | Scalar
  | { kind: 'absent'; tag: IR; x?: undefined }
  | { kind: 'promise'; ok: IR; payload: Value; tag: IR; x?: undefined }
  | { kind: 'array'; tag: IR; opaque?: boolean; size?: IR; items: Value[]; x?: undefined }
  | {
      kind: 'record'
      tag: IR
      fields: Map<string, Value>
      sparse?: boolean
      partial?: boolean
      address?: IR
      writableInput?: boolean
      fresh?: boolean
      target?: IR
      methods?: Map<string, ts.MethodDeclaration>
      x?: undefined
    }
  | { kind: 'handle'; tag: IR; id: number; release: string; x?: undefined }
  | {
      kind: 'closure'
      fn: FunctionNode
      cells?: Map<string, number>
      captures: Map<string, Value>
      tag?: undefined
      x?: undefined
    }
export interface State {
  heap?: Map<Map<string, Value>, Map<string, Value>>
  cells?: Map<string, number>
  store?: Map<number, Value>
  mutable: Set<string>
  env: Map<string, Value>
  checker: Checker
  deferred?: boolean
  path: IR
  completion: 'normal' | 'return' | 'throw' | 'break' | 'continue'
  events: Event[]
  value?: Value
}
export interface Check {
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
  recurrences: Recurrence[]
  induction?: Induction
  vars: Variable[]
  domain: IR
  pre: IR
  checks: Check[]
  models: string[]
  kind: Kind
}
export interface Tag {
  tag: string
  text: string
  node: ts.JSDocTag
  start?: number
  end?: number
  expr?: ts.Expression
  checker?: Checker
}
export interface Target {
  fn: ts.Node
  tags: Tag[]
  name: string
  source: Source
  error?: string
  invalid?: string
  errorAt?: Source
}
export type CheckFn = (state: State, goal: IR, node: ts.Node, code: string) => void
export type CallFn = (node: ts.CallExpression, state: State) => Value
