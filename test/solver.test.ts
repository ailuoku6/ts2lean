import assert from 'node:assert/strict'
import { test } from 'node:test'
import { readFileSync } from 'node:fs'
import { verify } from '../dist/index.js'
import { auditOutput } from '../dist/lean.js'
import { guided, conjuncts } from '../dist/proof/constraints.js'
import { productHints } from '../dist/proof/symbolic-rules.js'
import { textId } from '../dist/core/text.js'
import { checked, fixture } from './pair-helpers.ts'

test('joint branch search handles wide text, tags, and independent integer bounds', async () => {
  const contract = `/**
    * @requires ((key === "🌐cold" && version === undefined) || (key === "hot" && version !== undefined && version >= 13)) && (rev === undefined || rev >= 211) && limit > 997
    * @prove r => r === (version !== rev)
    */`
  const params = '(key:string, version:number|undefined, rev:number|undefined, limit:number)'
  const r = await verify(
    fixture(`
    ${contract}
    export function stale${params} { return key === "hot" && version !== rev }
    ${contract}
    export function changed${params} { return version !== rev }
  `),
  )
  const [bad, fixed] = r.proofs
  assert.equal(bad.status, 'counterexample', JSON.stringify(r.diagnostics))
  assert.equal(bad.violation?.code, 'CONTRACT_FAILED')
  assert.equal(bad.witness?.key, '🌐cold')
  assert.equal(bad.witness?.['key.length'], '6')
  assert.equal(bad.witness?.['version$tag'], 'undefined')
  assert.ok(Number(bad.witness?.rev) >= 211)
  assert.ok(Number(bad.witness?.limit) > 997)
  assert.equal(auditOutput(readFileSync(bad.log!, 'utf8'), bad.theorems!), null)
  checked(fixed)
})

test('guided candidates respect finite domains and target pre-safety outside the final precondition', () => {
  const rows = [
    ...guided(
      [
        { kind: 'string', name: 's', literals: [String(textId('a')), String(textId('ab'))] },
        { kind: 'utf16Length', name: 's.length' },
        { kind: 'tag', name: 't', values: [0, 2] },
      ],
      ['true'],
      ['=', ['var', 2], ['int', '0']],
      [['implies', ['=', ['var', 1], ['int', '2']], ['not', ['=', ['var', 2], ['int', '2']]]]],
    ),
  ]
  assert(rows.some((row) => row[0] === textId('ab') && row[2] === 2n))
  assert(rows.every((row) => [0n, 2n].includes(row[2])))
  assert.deepEqual(
    [...guided([{ kind: 'tag', name: 't', values: [0, 2] }], ['true'], ['=', ['var', 0], ['int', '1']], [])],
    [],
  )
})

test('strict and reversed bounds, disjunctions and consequents stay scoped', () => {
  const ranges = conjuncts([
    'and',
    ['<', ['int', '-4'], ['var', 0]],
    ['not', ['<=', ['int', '7'], ['var', 0]]],
  ])
  assert.deepEqual(ranges.get(0), { lo: -3n, hi: 6n })
  const hints = productHints({
    id: 0,
    count: 2,
    goals: [
      {
        suffix: 'goal0',
        formula: [
          'implies',
          ['or', ['=', ['var', 0], ['int', '3']], ['=', ['var', 0], ['int', '7']]],
          ['and', ['=', ['var', 1], ['int', '1']], ['<=', ['*', ['var', 0], ['var', 1]], ['int', '3']]],
        ],
      },
    ],
  })
  assert.equal(hints.size, 0)
})

test('Lean proves asymmetric signed products and rejects a bad bound and unsafe arithmetic', async () => {
  const r = await verify(
    fixture(`
  /**
   * @requires -8 < x && x <= 3 && y >= -5 && 12 > y
   * @prove r => r >= -77 && r <= 35
   */
  export function signed(x:number,y:number){return x*y}
  /**
   * @requires -8 < x && x <= 3 && y >= -5 && 12 > y
   * @prove r => r >= -76
   */
  export function tight(x:number,y:number){return x*y}
  /**
   * @requires x >= 2 && x <= 4 && y >= 1 && y <= 4503599627370496
   * @prove r => r > 0
   */
  export function overflow(x:number,y:number){return x*y}
  `),
  )
  const [good, tight, overflow] = r.proofs
  checked(good)
  assert(good.theorems?.includes('RuleCert.product_box'))
  assert.match(
    readFileSync(good.leanFile!, 'utf8'),
    /RuleCert.product_box _v0 _v1 \(-7\) \(3\) \(-5\) \(11\)/,
  )
  assert.equal(tight.status, 'counterexample')
  assert.equal(tight.violation?.code, 'CONTRACT_FAILED')
  assert.equal(Number(tight.witness?.x) * Number(tight.witness?.y), -77)
  assert.equal(overflow.status, 'counterexample')
  assert.equal(overflow.violation?.code, 'UNSAFE_INTEGER')
})

test('an unsuccessful feasibility search cannot certify an empty domain', async () => {
  // Both 7 and -7 satisfy this precondition. The linear candidate search
  // does not solve arbitrary quadratic equations.
  const r = await verify(
    fixture(`
    /**
     * @requires x*x === 49n
     * @prove r => r === x
     */
    export function root(x:bigint){return x}
  `),
  )
  const result = r.proofs[0]
  assert.equal(result.status, 'unknown', JSON.stringify(result.diagnostic))
  assert.match(result.diagnostic!.message, /no feasible witness.*could not prove the input domain empty/)
  assert.equal(r.ok, false)
})

test('integer bounds agree with the comparison for both orientations and polarities', () => {
  const relations = {
    '<': (a: number, b: number) => a < b,
    '<=': (a: number, b: number) => a <= b,
    '>': (a: number, b: number) => a > b,
    '>=': (a: number, b: number) => a >= b,
    '=': (a: number, b: number) => a === b,
  }
  for (const op of Object.keys(relations) as (keyof typeof relations)[]) {
    for (const reversed of [true, false])
      for (const truth of [true, false]) {
        const range = conjuncts(
          reversed ? [op, ['int', '-2'], ['var', 0]] : [op, ['var', 0], ['int', '-2']],
          new Map(),
          truth,
        ).get(0)!
        for (let x = -4; x <= 0; x++) {
          const actual =
            (range.lo === undefined || range.lo <= BigInt(x)) &&
            (range.hi === undefined || range.hi >= BigInt(x)) &&
            !range.excluded?.has(BigInt(x))
          const expected = reversed ? relations[op](-2, x) : relations[op](x, -2)
          assert.equal(actual, expected === truth)
        }
      }
  }
})
