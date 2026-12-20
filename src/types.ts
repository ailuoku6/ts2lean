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
  | ['+' | '-' | '*' | '/' | '%' | '<' | '>' | '<=' | '>=' | '=' | 'and' | 'or' | 'implies', IR, IR]
export interface Variable {
  name: string
  kind: string
  values?: number[]
}
export type ScalarKind = 'number' | 'bigint' | 'boolean'
export type FunctionNode = ts.FunctionDeclaration | ts.ArrowFunction
export interface Scalar {
  kind: ScalarKind
  x: IR
  tag: IR
}
export type Value =
  | Scalar
  | { kind: 'absent'; tag: IR; x?: undefined }
  | { kind: 'record'; tag: IR; fields: Map<string, Value>; x?: undefined }
  | { kind: 'handle'; tag: IR; id: number; x?: undefined }
  | { kind: 'closure'; fn: ts.ArrowFunction; captures: Map<string, Value>; tag?: undefined; x?: undefined }
export interface State {
  env: Map<string, Value>
  checker: Checker
  path: IR
  completion: 'normal' | 'return' | 'throw'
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
export interface Model {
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
