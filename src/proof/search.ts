import { guided } from './constraints.js'
import { decodeText } from '../core/text.js'
export { decodeText }
import { boundaries } from './affine.js'
import type { FormulaBundle } from './plan.js'
import type { IR, Event } from '../core/formula.js'
function evalIR([op, a, b, c]: IR, env: bigint[]): bigint | boolean {
  const go = (t: IR) => evalIR(t, env)
  const integer = (t: IR) => go(t) as bigint
  switch (op) {
    case 'liveCount':
    case 'released': {
      const live = new Set()
      for (const { event, id } of a) event === 'acquire' ? live.add(id) : live.delete(id)
      return op === 'liveCount' ? BigInt(live.size) : live.size === 0
    }
    case 'int':
      return BigInt(a)
    case 'var':
      return env[a]
    case 'true':
      return true
    case 'false':
      return false
    case 'not':
      return !go(a)
    case 'and':
      return go(a) && go(b)
    case 'or':
      return go(a) || go(b)
    case 'implies':
      return !go(a) || go(b)
    case 'ite':
      return go(a) ? go(b) : go(c)
    case '=':
      return go(a) === go(b)
    case '+':
      return integer(a) + integer(b)
    case '-':
      return integer(a) - integer(b)
    case '*':
      return integer(a) * integer(b)
    case '/':
      return go(b) === 0n ? 0n : integer(a) / integer(b)
    case '%':
      return go(b) === 0n ? go(a) : integer(a) % integer(b)
    case '<':
      return go(a) < go(b)
    case '>':
      return go(a) > go(b)
    case '<=':
      return go(a) <= go(b)
    case '>=':
      return go(a) >= go(b)
    default:
      throw Error('Invalid IR operator')
  }
}

// Bounded search only supplies candidates. Lean independently checks witnesses.
// Absence of a counterexample never discharges a universal obligation.
export function search(ir: FormulaBundle, interval?: [number, number]) {
  const { vars, domain, pre, obligations: checks } = ir
  const constants = new Set([0n, 1n, -1n, 2n, -2n])
  function collect(t: IR | Event[]) {
    if (t[0] === 'int') {
      const n = BigInt(t[1])
      for (const x of [n, n + 1n, n - 1n, -n]) constants.add(x)
    } else for (const child of t.slice(1)) if (Array.isArray(child)) collect(child as IR)
  }
  collect(pre)
  collect(domain)
  for (const c of checks) collect(c.formula)
  constants.add(9007199254740991n)
  constants.add(-9007199254740991n)
  const sets = vars.map((v) =>
    v.literals ? v.literals.map(BigInt) : v.values ? v.values.map(BigInt) : [...constants].slice(0, 64),
  )
  let feasible: bigint[] | undefined
  const goals = checks.map((c) => c.formula)
  const limit = 4096
  let count = 0
  function check(row: bigint[]) {
    count++
    if (!evalIR(domain, row)) return
    if (!feasible && evalIR(pre, row)) feasible = row.slice()
    const index = checks.findIndex((c) => !evalIR(c.formula, row))
    if (index !== -1) return { row: row.slice(), index }
  }
  // Suggested assignments never supply trusted derived columns.
  function probe(candidate: bigint[]) {
    const row = candidate.slice()
    for (const [i, v] of vars.entries()) {
      if (v.kind === 'string' && (row[i] < 0n || row[i].toString(2).length > 4112)) return
      if (v.kind === 'utf16Length') row[i] = BigInt(decodeText(row[i - 1]).length)
    }
    return check(row)
  }
  if (interval && vars.length && vars.every((v) => v.kind === 'number')) {
    for (const endpoint of interval) {
      const hit = check(vars.map(() => BigInt(endpoint)))
      if (hit) return { feasible, hit }
    }
  }
  const seed = sets.map((set) => set[0] ?? 0n)
  for (const candidate of boundaries([pre, ...goals], vars, seed, interval)) {
    const hit = probe(candidate)
    if (hit) return { feasible, hit }
  }

  // Preserve small witnesses from the original scan. Pause it before the
  // early columns can starve, then resume it with the remaining budget.
  const row: bigint[] = []
  function* scan(i: number): Generator<bigint[]> {
    if (i === vars.length) yield row
    else if (vars[i].kind === 'utf16Length') {
      row[i] = BigInt(decodeText(row[i - 1]).length)
      yield* scan(i + 1)
    } else {
      for (const x of sets[i]) {
        if (vars[i].kind === 'string' && (x < 0n || x.toString(2).length > 4112)) continue
        row[i] = x
        yield* scan(i + 1)
      }
    }
  }
  const rows = scan(0)
  function sample(until: number) {
    while (count < until) {
      const step = rows.next()
      if (step.done) break
      const hit = check(step.value)
      if (hit) return hit
    }
  }
  const guidedLimit = 512
  // When feasible inputs are already easy to find, give small witnesses
  // priority. Otherwise switch early to branches of the precondition.
  const first = sample(1024) ?? (feasible ? sample(limit - guidedLimit) : undefined)
  if (first) return { feasible, hit: first }
  let attempts = 0
  for (const candidate of guided(vars, domain, pre, goals)) {
    if (++attempts > guidedLimit || count >= limit) break
    const hit = probe(candidate)
    if (hit) return { feasible, hit }
  }
  const hit = sample(limit)
  return { feasible, hit }
}
