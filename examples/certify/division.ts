/**
 * @requires b !== 0n
 * @prove r => r === a
 */
export function reconstruct(a: bigint, b: bigint) {
  const q = a / b
  const rem = a % b
  return q * b + rem
}
