import type { IR } from '../core/formula.js'
import { and, eq, int, ite, neg, no, or, yes, zero } from '../logic.js'
import { array, bool, join, type Value } from './values.js'

export function iterate(
  op: string,
  base: Value,
  initial: Value | undefined,
  path: IR,
  callback: (args: Value[], pc: IR, index: number) => Value,
): Value {
  const items: Value[] = []
  let count = zero,
    answer = op === 'Array.every' ? yes : no,
    acc = initial
  for (const [i, item] of base.items!.entries()) {
    const live: IR =
      base.size![0] === 'int' ? (i < Number(base.size![1]) ? yes : no) : ['<', int(i), base.size!]
    const active = op === 'Array.some' ? neg(answer) : op === 'Array.every' ? answer : yes
    const result = callback(acc ? [acc, item] : [item], and(path, active, live), i)
    if (op === 'Array.reduce') acc = join(live, result, acc!)
    else if (op === 'Array.map') items.push(result)
    else if (op === 'Array.some') answer = or(answer, and(live, result.x))
    else if (op === 'Array.every') answer = and(answer, or(neg(live), result.x))
    else {
      const selected = and(live, result.x)
      for (let j = 0; j < i; j++) items[j] = join(and(selected, eq(count, int(j))), item, items[j])
      items.push(item)
      count = ['+', count, ite(selected, int(1), zero)]
    }
  }
  if (acc) return acc
  if (op === 'Array.some' || op === 'Array.every') return bool(answer)
  return array(items, op === 'Array.map' ? base.size : count)
}
