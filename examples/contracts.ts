// Both algorithms range over every bigint. No fixed iteration bound.
function accumulate(remaining: bigint, total: bigint): bigint {
  return remaining <= 0n ? total : accumulate(remaining - 1n, total + 2n)
}

/** @prove result => result === accumulate(count, 0n) */
export function units(count: bigint) {
  let left = count
  let total = 0n
  while (left > 0n) {
    total += 2n
    left--
  }
  return total
}

type Account = { balance: bigint; closed: boolean }

export function openAccount(): Account {
  return { balance: 0n, closed: false }
}

function valid(account: Account) {
  return account.balance >= 0n
}

/**
 * @requires valid(account)
 * @prove next => next.balance >= account.balance
 * @prove next => !account.closed || next.closed
 */
export function credit(account: Account, close: boolean): Account {
  if (account.closed) return account
  return { ...account, balance: account.balance + 1n, closed: close }
}

function reference(values: readonly bigint[]) {
  let sum = 0n
  for (const value of values) sum += value
  return sum
}

/**
 * @requires values.length === 3
 * @prove result => result === reference(values)
 */
export function total(values: readonly bigint[]) {
  return values[0] + values[1] + values[2]
}
