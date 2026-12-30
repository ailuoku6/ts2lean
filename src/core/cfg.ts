import type { Access, Definition } from './program.js'
export type Id<K extends string> = number & { readonly __id: K }
export type Fn = Id<'function'>
export type BlockId = Id<'block'>
export type Val = Id<'value'>
export type Ty = Id<'type'>
export type Sym = Id<'binding'>
export type Site = Id<'source'>
export type Loc = Id<'location'>
export interface Span {
  file: string
  start: number
  end: number
  line: number
  column: number
}
export interface Origin {
  span: Span
  rule: string
  parents: readonly Site[]
}
export interface Dependency {
  file: string
  start: number
  digest: string
}
export interface Binding {
  id: Sym
  declaration: Span
  name: string
  role: 'type' | 'param' | 'local' | 'function' | 'module' | 'builtin' | 'contract'
  builtin?: Builtin
}
export type Literal =
  | { kind: 'int'; decimal: string }
  | { kind: 'dyadic'; numerator: string; scale: number }
  | { kind: 'bool'; value: boolean }
  | { kind: 'text'; units: readonly number[] }
  | { kind: 'null' | 'undefined' }
export type CoreType =
  | { kind: 'tree' }
  | { kind: 'bool' | 'int' | 'number' | 'text' | 'null' | 'undefined' | 'handle' }
  | { kind: 'option'; item: Ty }
  | { kind: 'literal'; value: Literal }
  | { kind: 'union'; variants: readonly Ty[] }
  | {
      kind: 'record'
      nullable?: readonly number[]
      tuple?: boolean
      variants?: readonly import('./program.js').Variant[]
      settlement?: boolean
      fields: readonly { name: string; type: Ty; optional: boolean }[]
    }
  | { kind: 'tuple'; items: readonly Ty[] }
  | { kind: 'array' | 'promise' | 'cell' | 'set'; item: Ty }
  | { kind: 'map'; key: Ty; value: Ty }
  | { kind: 'function'; params: readonly Ty[]; result: Ty }
  | { kind: 'opaque'; parameter: Sym }
export type Datum =
  | Literal
  | { kind: 'ref'; address: number }
  | { kind: 'dense'; length: number; item: string }
  | { kind: 'list'; items: readonly Datum[] }
  | { kind: 'object'; fields: readonly { name: string; value: Datum }[] }
  | { kind: 'entries'; pairs: readonly (readonly [Datum, Datum])[] }
  | { kind: 'settled'; ok: boolean; value: Datum }
export interface Column {
  index: number
  root: Sym
  path: readonly (string | number)[]
  role: 'payload' | 'tag' | 'own' | 'selector' | 'length' | 'address' | 'fulfilled'
  type: Ty
  allowed?: readonly string[]
  derivedFrom?: number
}
export interface Layout {
  param: Sym
  type: Ty
  columns: readonly Column[]
  encoding: 'scalar' | 'boundedArray' | 'heap' | 'structural'
  maxLength?: number
  fixedLength?: number
}
export type Builtin =
  | 'Math.min'
  | 'Math.max'
  | 'Math.abs'
  | 'RegExp.test'
  | `String.${'toLowerCase' | 'toUpperCase' | 'startsWith' | 'endsWith' | 'includes' | 'split'}`
  | `Array.${'map' | 'filter' | 'reduce' | 'every' | 'some' | 'join'}`
  | `Collection.${'has' | 'get' | 'set' | 'add' | 'delete' | 'copy' | 'matches'}`
  | `Promise.${'resolve' | 'reject' | 'all' | 'allSettled' | 'then' | 'catch'}`
  | 'acquire'
  | 'release'
  | 'old'
  | 'forall'
  | 'exists'
  | 'subset'
  | 'equal'
  | 'implies'
  | 'iff'
export type Op2 = 'add' | 'sub' | 'mul' | 'div' | 'rem' | 'lt' | 'le' | 'gt' | 'ge' | 'strictEq' | 'concat'
export type Place =
  | { kind: 'cell'; cell: Val }
  | { kind: 'field'; base: Val; key: string }
  | { kind: 'element'; base: Val; index: Val }
export type Call = {
  callee:
    | { kind: 'direct'; fn: Fn }
    | { kind: 'builtin'; op: Builtin; binding: Sym }
    | { kind: 'closure'; value: Val }
  callback?: { fn: Fn; indexed?: true; captures: readonly Val[] }
  evidence?: number
  receiver?: Val
  args: readonly Val[]
}
export type Op =
  | {
      kind: 'fold'
      tree: Val
      tag: string
      arms: readonly { label: string; fields: readonly { name: string; child: boolean }[]; fn: Fn }[]
    }
  | { kind: 'domain'; inputs: readonly Val[] }
  | { kind: 'trace'; trace: import('./program.js').Trace }
  | { kind: 'region'; ops: readonly Access[]; external: boolean }
  | { kind: 'const'; literal: Literal }
  | { kind: 'unary'; op: 'address' | 'entry' | 'neg' | 'not' | 'truth' | 'isNullish' | 'length'; arg: Val }
  | { kind: 'binary'; op: Op2; left: Val; right: Val }
  | { kind: 'alloc'; shape: 'cell' | 'record' | 'array'; entries: readonly { key: string; value: Val }[] }
  | { kind: 'load'; place: Place }
  | { kind: 'store'; place: Place; value: Val }
  | { kind: 'closure'; fn: Fn; captures: readonly Val[] }
  | { kind: 'regex'; pattern: string; flags: '' | 'i' }
  | { kind: 'call'; call: Call }
  | { kind: 'assert'; condition: Val; code: string }
export interface ValueDef {
  id: Val
  type: Ty
  binding?: Sym
  site: Site
}
export interface Inst {
  out: ValueDef
  op: Op
}
export interface Edge {
  block: BlockId
  args: readonly Val[]
}
export type End = { site: Site } & (
  | { kind: 'jump'; to: Edge }
  | { kind: 'branch'; join?: BlockId; split?: boolean; test: Val; yes: Edge; no: Edge }
  | { kind: 'return' | 'throw'; value: Val }
  | { kind: 'invoke'; call: Call; normal: Edge; raised: Edge }
  | { kind: 'await'; join?: BlockId; promise: Val; normal: Edge; raised: Edge }
)
export interface Block {
  id: BlockId
  params: readonly ValueDef[]
  instructions: readonly Inst[]
  end: End
}
export interface CoreFunction {
  id: Fn
  binding: Sym
  entry: BlockId
  blocks: readonly Block[]
  captures: readonly Sym[]
  params: readonly Sym[]
  result: Ty
  async: boolean
}
export interface Clause {
  fn: Fn
  site: Site
}
export interface Contract {
  initial?: Fn
  owner: Fn
  requires: readonly Clause[]
  ensures: readonly Clause[]
  throws: readonly Clause[]
  frame: 'unspecified' | 'pure' | readonly { root: Sym; field: string }[]
  loops: readonly { header: BlockId; invariants: readonly Clause[]; decreases?: Clause }[]
}
export interface CoreUnit {
  evidence: readonly Evidence[]
  program: Definition[]
  schema: 'ts2lean.core/1'
  root: Fn
  types: readonly CoreType[]
  functions: readonly CoreFunction[]
  contracts: readonly Contract[]
  origins: readonly Origin[]
  bindings: readonly Binding[]
  layouts: readonly Layout[]
  dependencies: readonly Dependency[]
  configDigest: string
}
export type TextOp = Extract<Builtin, `String.${string}`>
export type Evidence =
  | { kind: 'regex'; pattern: string; flags: '' | 'i'; text: string; matched: boolean }
  | {
      kind: 'text'
      op: TextOp
      text: string
      args: readonly string[]
      result: string | boolean | readonly string[]
    }
