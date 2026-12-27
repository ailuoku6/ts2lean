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
export function symbolicRules(raw: SymbolicRules): SymbolicRules {
  const set = structuredClone(raw)
  const id = (s: string) => typeof s === 'string' && /^[A-Za-z][\w.-]{0,127}$/.test(s)
  if (
    set.apiVersion !== 1 ||
    set.mode !== 'symbolic' ||
    !id(set.id) ||
    Object.keys(set).some((k) => !['id', 'apiVersion', 'mode', 'rules'].includes(k)) ||
    !Array.isArray(set.rules) ||
    !set.rules.length ||
    set.rules.length > 512
  )
    throw Error('Invalid symbolic rule set')
  const ids = new Set<string>(),
    targets = new Set<string>()
  for (const r of set.rules) {
    const key = JSON.stringify([r.file, r.name])
    if (
      !id(r.id) ||
      ids.has(r.id) ||
      targets.has(key) ||
      Object.keys(r).some((k) => !['id', 'file', 'name', 'syntax', 'initial', 'unroll'].includes(k)) ||
      typeof r.file !== 'string' ||
      !/^[^\x00-\x1f]+\.[cm]?tsx?$/.test(r.file) ||
      typeof r.name !== 'string' ||
      !/^[\w$]+$/.test(r.name) ||
      (r.initial !== undefined && (typeof r.initial !== 'string' || !/^[A-Za-z_$][\w$]*$/.test(r.initial))) ||
      (r.unroll !== undefined && (!Number.isInteger(r.unroll) || r.unroll < 0 || r.unroll > 32)) ||
      !['arrow', 'expression'].includes(r.syntax)
    )
      throw Error('Invalid or duplicate symbolic rule')
    ids.add(r.id)
    targets.add(key)
  }
  return set
}
