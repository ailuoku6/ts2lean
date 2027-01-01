import type { SymbolicRules } from './symbolic.js'
export type SafetyCheck = 'nullSafety' | 'resourceLifecycle' | 'heapReachability' | 'capacity'
export interface CompilerOptions {
  certificate?: boolean
  symbolic?: SymbolicRules
  command?: 'check' | 'safety' | 'emit' | 'certify'
  project?: string
  files?: string[]
  targetObject?: string
  resources?: Record<string, string>
  unroll?: number
  induct?: Record<string, string>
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
