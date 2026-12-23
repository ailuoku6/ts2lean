import { square as sq } from './algebra.js'

/**
 * @prove d => d >= 0n
 * @prove d => d === sq(x) + sq(y) - 2n * x * y
 */
export function distanceSquared(x: bigint, y: bigint) {
  const delta = x - y
  return sq(delta)
}
