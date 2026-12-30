import type { IR, Variable } from '../core/formula.js'

interface Linear {
  constant: bigint
  coefficients: Map<number, bigint>
}
function linear(t: IR): Linear | undefined {
  const [op, x, y] = t
  if (op === 'int') return { constant: BigInt(x), coefficients: new Map() }
  if (op === 'var') return { constant: 0n, coefficients: new Map([[x, 1n]]) }
  if (op !== '+' && op !== '-' && op !== '*') return
  const a = linear(x),
    b = linear(y)
  if (!a || !b) return
  if (op === '*') {
    if (a.coefficients.size && b.coefficients.size) return
    const term = a.coefficients.size ? a : b
    const factor = term === a ? b.constant : a.constant
    for (const [i, c] of term.coefficients) term.coefficients.set(i, c * factor)
    term.constant *= factor
    return term
  }
  const sign = op === '+' ? 1n : -1n
  a.constant += sign * b.constant
  for (const [i, c] of b.coefficients) {
    const next = (a.coefficients.get(i) ?? 0n) + sign * c
    if (next) a.coefficients.set(i, next)
    else a.coefficients.delete(i)
  }
  return a.coefficients.size <= 2 ? a : undefined
}

// Suggestions only. The searcher checks the full domain and the original
// path-guarded obligation for every row, including derived columns.
export function* boundaries(terms: IR[], vars: Variable[], seed: bigint[], interval?: [number, number]) {
  const tasks: Generator<bigint[]>[] = []
  function* solve(line: Linear, eq: boolean) {
    const entries = [...line.coefficients]
    for (const [i, a] of entries) {
      if (!a) continue
      const other = entries.find(([j]) => i !== j)
      const anchors = other
        ? new Set([
            seed[other[0]],
            0n,
            1n,
            ...(interval ?? [-Number.MAX_SAFE_INTEGER, Number.MAX_SAFE_INTEGER]).map(BigInt),
          ])
        : [0n]
      for (const anchor of anchors) {
        const target = -line.constant - (other ? other[1] * anchor : 0n)
        if (eq && target % a !== 0n) continue
        const root = target / a
        for (const n of eq ? [root] : [root, root - 1n, root + 1n]) {
          const row = seed.slice()
          row[i] = n
          if (other) row[other[0]] = anchor
          yield row
        }
      }
    }
  }
  function collect(t: IR) {
    if (tasks.length >= 512) return
    const [op, x, y] = t
    if (op === '=' || op === '<' || op === '>' || op === '<=' || op === '>=') {
      const line = linear(['-', x, y])
      if (
        line?.coefficients.size &&
        [...line.coefficients.keys()].every((i) => ['number', 'bigint'].includes(vars[i].kind))
      )
        tasks.push(solve(line, op === '='))
    }
    for (const v of t.slice(1)) if (Array.isArray(v) && typeof v[0] === 'string') collect(v as IR)
  }
  terms.forEach(collect)
  for (let count = 0; tasks.length && count < 512; ) {
    const task = tasks.shift()!
    const result = task.next()
    if (!result.done) {
      yield result.value
      count++
      tasks.push(task)
    }
  }
}
