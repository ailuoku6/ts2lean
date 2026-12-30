import type { Check } from '../core/formula.js'

// Validate the complete implementation, but only claim null safety. A
// model limit preceding an access may invalidate the path test, so it
// remains a prerequisite. It cannot establish a null counterexample.
export function selectNullChecks(checks: Check[]) {
  const selected = (c: Check) => c.code.startsWith('NULL') || c.code === 'UNROLL_LIMIT'
  const last = checks.map(selected).lastIndexOf(true)
  return checks.flatMap((check, i) => {
    if (selected(check)) return [check]
    if (i > last && check.phase !== 'pre') return []
    return [{ ...check, code: 'MODEL_PRECONDITION' }]
  })
}
