/** @lemma
 * @prove r => r === x * x
 * @prove r => r >= 0n
 */
export function square(x: bigint) {
  return x * x
}

/** @requires x >= 0n
 * @prove r => r >= x
 * @prove r => r === x + x
 */
export function twice(x: bigint) {
  return x + x
}
