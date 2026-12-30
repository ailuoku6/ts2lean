import type { Source } from '../public-types.js'
import type { ProductBound } from '../rules.js'
export interface Span extends Source {
  start: number
  end: number
}
export interface StructuredProgram {
  schema: 'ts2lean.core/1'
  configDigest?: string
  root: string
  program: Definition[]
}
export type Access = ['fresh' | 'release', number] | ['alias' | 'use', number, number]
export interface TreeArm {
  label: string
  fields: { name: string; child: boolean }[]
  fn: string
}
type Scalar = 'Tree' | 'Int' | 'Bool' | 'Number' | 'Text' | 'A' | 'Map' | 'Set' | 'Table' | 'Optional'
export interface Variant {
  label: string
  fields: string[]
}
export type Sort =
  | Scalar
  | {
      fields: [string, Sort][]
      nullable?: number[]
      variants?: Variant[]
      optional?: string[]
      tuple?: boolean
      settlement?: boolean
    }
  | { list: Sort }
  | { promise: Scalar }
export const same = (a: Sort, b: Sort) => JSON.stringify(a) === JSON.stringify(b)
export const num = (a: Sort) => a === 'Int' || a === 'Number'
export type Policy =
  | { kind: 'test'; atom: Term }
  | { kind: 'all' | 'any'; items: Policy[] }
  | { kind: 'when'; guard: Term; then: Policy }
  | { kind: 'forall' | 'exists'; name: string; type: 'Int' | 'Bool'; body: Policy }

export interface Trace {
  events: { event: 'acquire' | 'release'; id: number; source: Span; captured?: boolean }[]
  exit: 'normal' | 'return' | 'throw'
  retains: boolean
}
export type Term = { sort: Sort; site?: Span } & (
  | { kind: 'literal' | 'variable'; text: string; scale?: number }
  | {
      kind: 'builtin'
      op: import('./cfg.js').TextOp | 'RegExp.test'
      regex?: { pattern: string; flags: '' | 'i' }
      args: Term[]
    }
  | { kind: 'store'; base: Term; key: string; value: Term; body: Term }
  | { kind: 'address' | 'entry'; a: Term }
  | {
      kind: 'assert'
      condition: Term
      code:
        | 'MODEL_PRECONDITION'
        | 'ASSERT_FAILED'
        | 'UNROLL_LIMIT'
        | 'NULL_DEREFERENCE'
        | 'PROMISE_REJECTION'
        | 'NO_NORMAL_RETURN'
        | 'NULLISH_OPERAND'
      body: Term
    }
  | { kind: 'fold'; tag: string; arms: TreeArm[] }
  | {
      kind: 'collection'
      op:
        | 'equal'
        | 'subset'
        | 'Collection.get'
        | 'Collection.has'
        | 'Collection.set'
        | 'Collection.delete'
        | 'Collection.add'
        | 'Collection.copy'
        | 'Collection.matches'
      args: Term[]
    }
  | {
      kind: 'iterate'
      op: 'Array.map' | 'Array.filter' | 'Array.reduce' | 'Array.some' | 'Array.every'
      base: Term
      initial?: Term
      indexed?: true
      callback: string
      captures: Term[]
    }
  | { kind: 'math'; op: 'Math.abs' | 'Math.min' | 'Math.max'; args: Term[] }
  | { kind: 'trace'; trace: Trace }
  | { kind: 'region'; ops: Access[]; body: Term; external: boolean }
  | { kind: 'domain'; inputs: number[]; sorts: Sort[] }
  | { kind: 'record' | 'array'; values: Term[] }
  | { kind: 'field'; a: Term; i: number }
  | { kind: 'length'; a: Term }
  | { kind: 'read'; a: Term; index: Term }
  | { kind: 'settle'; a: Term; name: string; yes: Term; no: Term }
  | { kind: 'binary'; op: string; a: Term; b: Term }
  | { kind: 'if'; conjunction?: boolean; split?: boolean; test: Term; yes: Term; no: Term }
  | { kind: 'let'; name: string; arg: Term; body: Term }
  | { kind: 'call'; callee: string; args: Term[] }
)
export type Iteration = {
  kind: 'tail' | 'while'
  start: Term
  guard: Term
  step: Term
} & (
  | { infer?: undefined; inv: Term; rank: Term }
  // The rank is a conjecture of the strategy, never a user annotation.
  | { infer: true }
)
export interface Definition {
  /** Lifted expression closure whose immutable captures are the result fields. */
  returned?: string
  frame?: { root: number; field: string }[]
  lemma?: boolean
  pure?: boolean
  products?: readonly ProductBound[]
  policy?: Policy
  events?: Source[]
  mappingIndices?: number[]
  iteration?: Iteration
  seed?: Term
  id: string
  key: string
  source: Span
  sha256: string
  args: Sort[]
  names: string[]
  allowed?: (string[] | null)[]
  fieldDomains?: { root: number; path: string[]; values: string[] }[]
  requires: { source: Span; term: Term }[]
  /** For an iteration this is the exit expression, scoped over state. */
  body: Term
  posts: { source: Span; term: Term }[]
}

// A certificate may need a candidate closed form. Extract it from the
// already lowered contract, never use it as the implementation.
export function candidate(d: Definition): Term | undefined {
  const post = d.posts[0]?.term
  if (post?.kind !== 'binary' || post.op !== '===' || post.a.kind !== 'variable' || post.a.text !== 'result')
    return
  function mentionsResult(t: unknown): boolean {
    if (!t || typeof t !== 'object') return false
    if ('kind' in t && t.kind === 'variable' && 'text' in t && t.text === 'result') return true
    return Object.values(t).some(mentionsResult)
  }
  return mentionsResult(post.b) ? undefined : post.b
}

export const flag = (b: boolean): Term => ({ kind: 'literal', sort: 'Bool', text: String(b) })
export function restricted(s: Sort): boolean {
  if (typeof s === 'string') return s === 'Number'
  if ('fields' in s) return !!s.nullable || s.fields.some(([, v]) => restricted(v))
  return 'list' in s || s.promise === 'Number'
}
// The domain guard precedes all user clauses. Each subsequent clause is lazy.
export function precondition(d: Definition): Term {
  const inputs = d.args.flatMap((s, i) => (restricted(s) && (!d.events || i === 0) ? [i] : []))
  const terms = d.requires.map((r) => r.term)
  if (inputs.length) terms.unshift({ kind: 'domain', sort: 'Bool', inputs, sorts: d.args })
  return terms.reduceRight<Term>(
    (yes, test) => ({ kind: 'if', sort: 'Bool', test, yes, no: flag(false) }),
    flag(true),
  )
}
