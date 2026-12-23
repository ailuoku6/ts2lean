import { distanceSquared } from './distance.js'
import { twice } from './algebra.js'

/**
 * @prove r => r >= 0n
 * @prove r => r === 2n * (x * x + y * y)
 */
export function parallelogram(x: bigint, y: bigint) {
  return distanceSquared(x, y) + distanceSquared(x, -y)
}

/** @prove r => r >= 0n */
export function magnitude(x: bigint, double: boolean) {
  if (x < 0n) return -x
  return double ? twice(x) : x
}
