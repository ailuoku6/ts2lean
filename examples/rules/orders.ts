export function remaining(stock: bigint, requested: bigint) {
  return requested > stock ? 0n : stock - requested
}

export function empty() {
  return 0n
}
export function step(count: bigint, add: boolean) {
  if (add) return count + 1n
  return 0n
}
