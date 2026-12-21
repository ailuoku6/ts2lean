/** @prove r => r.length <= xs.length
 * @prove r => forall(r, v=>v>0n)
 * @prove r => iff(exists(xs, v=>v>0n), r.length>0)
 * @prove r => subset(r,xs)
 */
export function keep(xs: readonly bigint[]) {
  return xs.filter((x) => x > 0n)
}
/** @prove r => equal(r,xs) */
export function copy<T>(xs: readonly T[]) {
  return xs.map((x) => x)
}
/** @prove r => r.has(k) && r.get(k)===v */
export function put(a: ReadonlyMap<bigint, bigint>, k: bigint, v: bigint) {
  const b = new Map(a)
  b.set(k, v)
  return b
}
/** @prove r => r.has(k) */
export function add(a: ReadonlySet<bigint>, k: bigint) {
  const b = new Set(a)
  b.add(k)
  return b
}
/** @prove r => r[k] === v */
export function table(a: Record<string, bigint>, k: string, v: bigint) {
  return { ...a, [k]: v }
}

/** @prove r => equal(r,x) */
export function id<T>(x: T) {
  return x
}
/** @prove r => r>=0n */
export function norm(xs: readonly bigint[]) {
  return xs.reduce((acc, x) => acc + (x < 0n ? -x : x), 0n)
}
type Tree = { kind: 'leaf'; value: bigint } | { kind: 'pair'; left: Tree; right: Tree }
/** @prove r => r >= 1n */
export function leaves(t: Tree): bigint {
  if (t.kind === 'leaf') return 1n
  return leaves(t.left) + leaves(t.right)
}
/** @requires n >= 0n
 * @prove r => r === n+n */
export function twice(n: bigint) {
  let i = n
  let acc = 0n
  /** @invariant i>=0n && i+i+acc===n+n
   * @decreases i */
  while (i > 0n) {
    i--
    acc += 2n
  }
  /** @assert i === 0n */
  return acc
}
/** @lemma
 * @requires n>=0n
 * @prove r => r>=n */
export function inc(n: bigint) {
  return n + 1n
}
/** @requires n>=0n
 * @prove r => r>=n */
export function apply(n: bigint) {
  return inc(inc(n))
}
type Box = { v: bigint }
/** @modifies a.v
 * @prove r => r=== (a===b?old(b.v)+1n:b.v) */
export function change(a: Box, b: Box) {
  const tick = () => {
    a.v++
  }
  tick()
  return b.v
}
/** @requires forall(xs,v=>v>=0n)
 * @prove r=>forall(r,v=>v>=1n) */
export function bump(xs: bigint[]) {
  return xs.map((x) => x + 1n)
}
/** @prove r=> subset(r,a) && forall(r,v=>v!==k) */
export function erase(a: ReadonlySet<bigint>, k: bigint) {
  const s = new Set(a)
  s.delete(k)
  return s
}

/** @requires n >= 0n
 * @prove r => r === n */
export function count(n: bigint) {
  let remaining = n
  let count = 0n
  /** @invariant remaining >= 0n && remaining + count === n
   * @decreases remaining */
  while (remaining > 0n) {
    if (remaining >= 2n) {
      remaining -= 2n
      count += 2n
    } else {
      remaining--
      count++
    }
  }
  return count
}
