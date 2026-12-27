import { readFileSync } from 'node:fs'
import { verifyUnit, type ExtensionOptions, type ExtensionUnit } from './extension.js'
import type { Source } from './public-types.js'

export interface LoweringPair {
  /** Independent postfix encodings. Symbols must share one intern table. */
  source: readonly (readonly [symbol: string, arity: number])[]
  target: readonly (readonly [symbol: string, arity: number])[]
  origin?: Source
}

// The same proof unit can be embedded into a larger extension batch.
export function loweringUnit(pairs: readonly LoweringPair[]): ExtensionUnit {
  return buildLowering(pairs)
}
export function buildLowering(pairs: readonly LoweringPair[], ids?: string[]): ExtensionUnit {
  if (!pairs.length) throw Error('Empty lowering batch')
  const core = readFileSync(new URL('../formal/Lowering.lean', import.meta.url), 'utf8').replace(
    /^import Std\n/,
    '',
  )
  const declarations = [core, 'set_option maxRecDepth 8192', 'set_option maxHeartbeats 4000000']
  const obligations: ExtensionUnit['obligations'][number][] = ['length_eval', 'simulation', 'preserves'].map(
    (name) => ({ theorem: 'Lowering.' + name }),
  )
  for (const [i, pair] of pairs.entries()) {
    const table = new Map<string, number>()
    function decode(ops: LoweringPair['source']) {
      if (!Array.isArray(ops) || !ops.length || ops.length > 8192) throw Error('Expected 1..8192 operations')
      return Array.from(ops, (op) => {
        if (
          !Array.isArray(op) ||
          op.length !== 2 ||
          typeof op[0] !== 'string' ||
          !op[0] ||
          !Number.isSafeInteger(op[1]) ||
          op[1] < 0 ||
          op[1] > 8192
        )
          throw Error('Invalid symbol or arity')
        if (!table.has(op[0])) table.set(op[0], table.size)
        return [table.get(op[0])!, op[1]] as const
      })
    }
    const stack: string[] = []
    for (const [op, n] of decode(pair.source)) {
      if (n > stack.length) throw Error('Source stack underflow')
      const args = stack.splice(stack.length - n, n)
      stack.push('(.node ' + op + ' ' + args.reduceRight((rest, x) => x + rest + ') ', '.nil '))
    }
    if (stack.length !== 1) throw Error('Expected a single source tree')
    const tree = stack[0] + '.nil)'
    const code =
      '[' +
      decode(pair.target)
        .map(([op, n]) => '(' + op + ',' + n + ')')
        .join(',') +
      ']'
    const theorem = ids?.[i] ?? 'Lowering.artifact' + i
    declarations.push(`theorem ${theorem} {α : Type} (sem : Nat → List α → α) (k : Lowering.Code) (stack : List α) :
  Lowering.run sem (${code} ++ k) stack = Lowering.run sem k ((Lowering.eval sem ${tree}).reverse ++ stack) := by
  apply Lowering.preserves
  rfl`)
    obligations.push({ theorem, origin: pair.origin })
  }
  return {
    source: declarations.join('\n'),
    obligations,
    model: [
      'Ordered trees to postfix stack code for every pure interpretation, incoming stack and continuation. Trusted extraction, shared symbol encoding and decoder.',
    ],
  }
}
export function verifyLowering(pairs: readonly LoweringPair[], options: ExtensionOptions = {}) {
  return verifyUnit('ts2lean.lowering', structuredClone(loweringUnit(pairs)), options)
}
