export interface SymbolicRule {
  id: string
  file: string
  name: string
  /** Expression shorthand binds the implicit result parameter. */
  syntax: 'expression' | 'arrow'
  /** Zero-argument initializer in the same scope for an inductive transition. */
  initial?: string
  unroll?: number
}
export interface SymbolicRules {
  apiVersion: 1
  mode: 'symbolic'
  id: string
  rules: readonly SymbolicRule[]
}
