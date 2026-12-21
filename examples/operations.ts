// The fulfilled result must be nonnegative, including after a rejection.
/** @prove r => r >= 0n */
export async function nonnegative(request: Promise<bigint>) {
  try {
    const value = await request
    return value < 0n ? 0n : value
  } catch {
    return 0n
  }
}

type Change = { kind: 'add'; amount: bigint } | { kind: 'reset' }

/**
 * @requires balance >= 0n
 * @prove r => r >= 0n
 */
export function applyChange(balance: bigint, change: Change) {
  switch (change.kind) {
    case 'add':
      return change.amount > 0n ? balance + change.amount : balance
    case 'reset':
      return 0n
  }
}

/**
 * @requires values.length <= 4
 * @prove kept => kept.length <= values.length
 */
export function positive(values: bigint[]) {
  return values.filter((x) => x > 0n)
}
