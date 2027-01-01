import type { Diagnostic, CompilerOptions, SafetyCheck, Source } from './api.js'
import type { RuleSet } from './rules.js'
import type { StructuredProgram } from './program.js'

export const protocol = 'ts2lean.compiler/1'
export type Kind = SafetyCheck | 'business'
export interface Request {
  schema: typeof protocol
  options: CompilerOptions & { command: NonNullable<CompilerOptions['command']> }
  kinds: Kind[]
  sets: RuleSet[]
}
// Only source facts and Core cross this boundary. Neither a checked snapshot
// nor a proof status or strategy can be issued by a compiler.
export interface TargetInfo {
  id: string
  kind: Kind
  source: Source
  errorAt: Source
  initial?: string
  assumptions: string[]
  claims: string[]
  contracts?: { tag: string; text: string; source: Source }[]
  symbolic?: { id: string; domain?: [number, number]; unroll?: number }
  rule?: { extension: string; id: string }
}
export type Output = { target: TargetInfo } & (
  | { unit: StructuredProgram }
  | { error: Diagnostic }
  | { invalidProject: true }
)
export interface Compilation {
  schema: typeof protocol
  config: string
  inputDigest: string
  compilerOptions: { strictNullChecks: boolean; skipLibCheck: boolean }
  diagnostics: Diagnostic[]
  ruleSources: [string, string][]
  outputs: Output[]
}
