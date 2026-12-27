export function valid(stock: bigint, requested: bigint) {
  return stock >= 0n && requested >= 0n
}
export function nonnegative(stock: bigint, requested: bigint, left: bigint) {
  return left >= 0n
}
export function exact(stock: bigint, requested: bigint, left: bigint) {
  return left === (stock < requested ? 0n : stock - requested)
}
export function invariant(count: bigint) {
  return count >= 0n
}
export function reset(before: bigint, add: boolean, after: bigint) {
  return add || after === 0n
}
export function reference(stock: bigint, requested: bigint) {
  const diff = stock - requested
  return diff < 0n ? 0n : diff
}
