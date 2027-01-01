import type { IR, Variable } from '../core/formula.js'
import { decodeText, textId } from '../core/text.js'

interface Range {
  lo?: bigint
  hi?: bigint
  excluded?: ReadonlySet<bigint>
}
export type Bounds = Map<number, Range>

// Only comparisons against an integer literal contribute a bound. Unknown
// atoms are left to the original evaluator or to the Lean goal.
function restrict(bounds: Bounds, [op, a, b]: IR, truth: boolean): boolean {
  if (op === 'true' || op === 'false') return (op === 'true') === truth
  if (op !== '=' && op !== '<' && op !== '>' && op !== '<=' && op !== '>=') return true
  const reversed = b[0] === 'var'
  const x = reversed ? b : a
  const value = reversed ? a : b
  if (x[0] !== 'var' || value[0] !== 'int') return true
  const n = BigInt(value[1])
  const r = { ...bounds.get(x[1]) }
  const lower = (v: bigint) => {
    if (r.lo === undefined || v > r.lo) r.lo = v
  }
  const upper = (v: bigint) => {
    if (r.hi === undefined || v < r.hi) r.hi = v
  }
  if (op === '=') {
    if (truth) {
      lower(n)
      upper(n)
    } else if ((r.excluded?.size ?? 0) < 64) r.excluded = new Set(r.excluded).add(n)
  } else {
    const strict = (op === '<' || op === '>') === truth
    const isLower = (op === '>' || op === '>=') !== reversed
    if (isLower === truth) lower(strict ? n + 1n : n)
    else upper(strict ? n - 1n : n)
  }
  bounds.set(x[1], r)
  return r.lo === undefined || r.hi === undefined || r.lo < r.hi || (r.lo === r.hi && !r.excluded?.has(r.lo))
}

// Never mix alternatives or use a consequent as a hypothesis.
export function conjuncts(t: IR, bounds: Bounds = new Map(), truth = true): Bounds {
  if (t[0] === 'not') return conjuncts(t[1], bounds, !truth)
  if ((truth && t[0] === 'and') || (!truth && t[0] === 'or')) {
    conjuncts(t[1], bounds, truth)
    conjuncts(t[2], bounds, truth)
  } else restrict(bounds, t, truth)
  return bounds
}

type Literal = [IR, boolean]
// A bounded worklist avoids materializing a disjunctive normal form.
// Copies share immutable ranges. Each fork replaces only changed entries.
function* branches(term: IR, truth: boolean, initial: Bounds, budget: { left: number }) {
  const stack: { todo: Literal[]; bounds: Bounds }[] = [{ todo: [[term, truth]], bounds: new Map(initial) }]
  next: while (stack.length) {
    const { todo, bounds } = stack.pop()!
    while (todo.length) {
      if (--budget.left < 0) return
      const [t, yes] = todo.pop()!
      const [op, a, b, c] = t
      if (op === 'not') todo.push([a, !yes])
      else if (op === 'and' || op === 'or' || op === 'implies') {
        const left: Literal = [a, op === 'implies' ? !yes : yes]
        if ((op === 'and') === yes) todo.push([b, yes], left)
        else {
          stack.push({ todo: [...todo, [b, yes]], bounds: new Map(bounds) })
          todo.push(left)
        }
      } else if (op === 'ite') {
        stack.push({ todo: [...todo, [c, yes], [a, false]], bounds: new Map(bounds) })
        todo.push([b, yes], [a, true])
      } else if (!restrict(bounds, t, yes)) continue next
    }
    yield bounds
  }
}

function allowed(r: Range, n: bigint) {
  return (r.lo === undefined || n >= r.lo) && (r.hi === undefined || n <= r.hi) && !r.excluded?.has(n)
}

function choices(v: Variable, r: Range, length?: Range) {
  const finite = v.literals ?? v.values
  const options = new Set(finite ? finite.map(BigInt) : [0n, 1n, -1n])
  if (!finite) {
    for (const n of r.excluded ?? []) {
      options.add(n + 1n)
      options.add(n - 1n)
    }
    if (r.lo !== undefined) options.add(r.lo)
    if (r.hi !== undefined) options.add(r.hi)
    if (v.kind === 'string' && length?.lo !== undefined && length.lo > 0n && length.lo <= 256n)
      options.add(textId('a'.repeat(Number(length.lo))))
  }
  return [...options].filter(
    (n) =>
      allowed(r, n) &&
      (v.kind !== 'string' ||
        (n >= 0n &&
          n.toString(2).length <= 4112 &&
          (!length || allowed(length, BigInt(decodeText(n).length))))),
  )
}

// Each target gets its own path constraints. In particular, a failed
// precondition safety check may lie outside the final precondition.
export function* guided(vars: Variable[], domain: IR, pre: IR, goals: IR[]) {
  const common = conjuncts(domain)
  const budget = { left: 8192 }
  const targets: Literal[] = [[pre, true], ...goals.map((g): Literal => [g, false])]
  for (const [term, truth] of targets) {
    if (budget.left <= 0) return
    let paths = 0
    for (const bounds of branches(term, truth, common, budget)) {
      if (++paths > 32) break
      const sets = vars.map((v, i) => choices(v, bounds.get(i) ?? {}, bounds.get(i + 1)))
      if (sets.some((s) => !s.length)) continue
      const seed = sets.map((s) => s[0])
      yield seed
      // Cover both extremes and mixed signs. Skip duplicate corners.
      const low = sets.map((s) => s.reduce((a, b) => (a < b ? a : b)))
      const high = sets.map((s) => s.reduce((a, b) => (a > b ? a : b)))
      const corners = [
        low,
        high,
        low.map((n, i) => (i % 2 ? high[i] : n)),
        high.map((n, i) => (i % 2 ? low[i] : n)),
      ]
      const seen = [seed]
      for (const row of corners) {
        if (seen.some((other) => other.every((n, i) => n === row[i]))) continue
        seen.push(row)
        yield row
      }
      for (const [i, s] of sets.entries()) {
        if (!bounds.has(i) || vars[i].kind === 'utf16Length') continue
        for (const n of s.slice(1, 4)) {
          const row = seed.slice()
          row[i] = n
          yield row
        }
      }
    }
  }
}
