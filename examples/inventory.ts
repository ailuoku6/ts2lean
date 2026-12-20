/**
 * @requires stock >= 0 && stock <= 1000000
 * @requires requested >= 0 && requested <= stock
 * @prove left => left >= 0
 * @prove left => left === stock - requested
 */
export function remaining(stock: number, requested: number) {
  return stock - requested
}

/** @prove next => next === result + 1n */
export function increment(result: bigint) {
  const add = (delta: bigint) => result + delta
  return add(1n)
}
