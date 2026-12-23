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
  command?: 'check' | 'safety' | 'emit' | 'certify'
  proofFile?: string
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
  diagnostics: Diagnostic[]
  artifacts: string
  exitCode: 0 | 1 | 3
}
