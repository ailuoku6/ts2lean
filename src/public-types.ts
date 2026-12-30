import type { SymbolicRules } from './symbolic-types.js'
import type { RuleSet, BusinessRule } from './rules.js'
export type Status =
  | 'verified'
  | 'counterexample'
  | 'unknown'
  | 'vacuous'
  | 'invalid'
  | 'unsupported'
  | 'unavailable'
  | 'emitted'
export interface TranslationCertificate {
  schema: 'ts2lean.certificate/1'
  functions: {
    id: string
    key: string
    source: Source
    sha256: string
    definition: string
    translation: string
    claims: { source: Source; theorem: string }[]
  }[]
  leanSha256: string
  semanticCore: string
  kernelChecked: boolean
}
export type SafetyCheck = 'nullSafety' | 'resourceLifecycle' | 'heapReachability' | 'capacity'
export interface Options {
  certificate?: boolean
  symbolic?: SymbolicRules
  command?: 'check' | 'safety' | 'emit' | 'certify'
  /** Explicit data manifests, bound relative to the tsconfig directory. */
  rules?: RuleSet | readonly RuleSet[]
  proofFile?: string
  compose?: boolean
  project?: string
  files?: string[]
  checks?: SafetyCheck[]
  targetObject?: string
  maxLive?: number
  resources?: Record<string, string>
  lean?: string
  unroll?: number
  induct?: Record<string, string>
  timeout?: number
  out?: string
}
export interface Source {
  file: string
  line: number
  column: number
}
export interface Diagnostic extends Partial<Source> {
  code: string
  message: string
  proofId?: string
}
export interface Proof {
  id: string
  kind: SafetyCheck | 'business'
  source: Source
  induction?: { initial: string; invariants: string[] }
  assumptions: string[]
  claims: string[]
  status: Status
  coreDigest?: string
  strategy?: 'scalar' | 'structural' | 'certificate'
  cache?: { hit: boolean; key: string; sourceArtifacts?: string }
  inputs?: { name: string; kind: string; values?: number[]; literals?: string[] }[]
  model?: string[]
  dependencies?: string[]
  contracts?: { tag: string; text: string; source: Source }[]
  theorems?: string[]
  witness?: Record<string, string | boolean>
  violation?: {
    code: string
    source: Source
    exit?: string
    events?: { event: 'acquire' | 'release'; id: number; source: Source }[]
  }
  diagnostic?: Diagnostic
  leanFile?: string
  leanModule?: string
  log?: string
  symbolic?: { extension: string; id: string; domain?: [number, number]; unroll?: number }
  rule?: {
    extension: string
    declaration: BusinessRule
    sha256: string
    scope: 'normalized'
    theorem?: string
    history?: string
    events?: Source[]
    mappingIndices?: number[]
  }
  certificate?: TranslationCertificate
}
export interface Report {
  schema: 'ts2lean.report/1'
  command: 'check' | 'safety' | 'emit' | 'certify'
  project: string
  tool: { version: string; typescript: string; lean: string }
  compilerOptions: { strictNullChecks: boolean; skipLibCheck: boolean }
  ok: boolean
  coverage: Record<Status | 'selected', number>
  proofs: Proof[]
  ruleSources?: { file: string; sha256: string }[]
  diagnostics: Diagnostic[]
  composition?: {
    theorem: string
    claims: string[]
    leanFile: string
    leanModule: string
    leanSha256: string
    log: string
  }
  artifacts: string
  exitCode: 0 | 1 | 3
}
