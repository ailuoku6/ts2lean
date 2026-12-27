import { test } from 'node:test'
import assert from 'node:assert/strict'
import { readFileSync, existsSync } from 'node:fs'
import { verify, verifyLowering, loweringUnit, type Options, type LoweringPair } from '../dist/index.js'
import { fixture, checked } from './pair-helpers.ts'

function pair(name: string, code: string, from: string, to: string, options: Options = {}) {
  test('translation: ' + name, async () => {
    const bad = code.replace(from, to)
    assert.notEqual(bad, code)
    const [pass, fail] = await Promise.all(
      [code, bad].map((source) => verify({ command: 'certify', ...fixture(source), ...options })),
    )
    assert(pass.ok, JSON.stringify(pass.diagnostics))
    const [p] = pass.proofs
    checked(p)
    assert(p.certificate?.kernelChecked && existsSync(p.leanModule!))
    assert.equal(fail.ok, false)
    const [q] = fail.proofs
    assert.equal(q.status, 'unknown', JSON.stringify(fail.diagnostics))
    assert.equal(q.certificate?.kernelChecked, false)
    assert.equal(q.leanModule, undefined)
    assert.match(readFileSync(q.log!, 'utf8'), /error:/)
    assert.doesNotMatch(readFileSync(q.log!, 'utf8'), /unexpected token|type mismatch|unknown identifier/i)
  })
}
pair(
  'safe integer bounds',
  `/** @requires x >= 0 && x <= 1000000
 * @prove r => r === x + 1 */
export function inc(x:number){return x+1}`,
  ' && x <= 1000000',
  '',
)
pair('exact division', '/** @prove r => r>=0 */\nexport function half(){return 4/2}', '4/2', '3/2')
pair(
  'record projection/return',
  '/** @prove r => r.y === x.a */\nexport function get(x:Readonly<{a:number,b:number}>){return {y:x.a}}',
  'y:x.a',
  'y:x.b',
)
pair(
  'tuple order',
  '/** @prove r => r===x[1] */\nexport function get(x:readonly [bigint,bigint]){return x[1]}',
  'return x[1]',
  'return x[0]',
)
pair(
  'dense array bounds',
  '/** @prove r => r===(x.length>0?x[0]:0n) */\nexport function first(x:readonly bigint[]){if(x.length>0)return x[0];return 0n}',
  'length>0)return',
  'length>=0)return',
)
pair(
  'array literal',
  '/** @prove r => r===x */\nexport function index(x:bigint){return [x,1n][0]}',
  '][0]',
  '][1]',
)
const loop = `/** @requires n >= 0n
 * @prove r => r === 0n */
export function down(n:bigint){
 let i=n
 /** @invariant i>=0n
  * @decreases i */
 while(i>0n){i-=1n}
 return i
}`
pair('while termination', loop, '-=1n', '-=0n')
pair('while preservation', loop, '-=1n', '-=2n')
pair('while exit', loop, 'return i', 'return i+1n')
pair('while entry', loop, 'let i=n', 'let i=-1n')
pair(
  'tail recursion rank',
  `/** @requires x>=0n
 * @prove r=>r===0n */
export function down(x:bigint):bigint{if(x<=0n)return x;return down(x-1n)}`,
  'x-1n',
  'x+1n',
)
pair(
  'snapshot after alias write',
  '/** @prove r=>r===x+1n */\nexport function write(x:bigint){const a={n:x};const b=a;b.n+=1n;return a.n}',
  'b.n+=',
  'b.n-=',
)
const region = `declare function take():bigint
declare function drop(h:bigint):void
/** @prove r=>r===x */
export function scope(x:bigint){const h=take();const a=h;drop(a);return x}`
for (const [name, code] of [
  ['leak', ''],
  ['double release', 'drop(a);drop(h);'],
  ['late alias', 'drop(a);const b=h;'],
])
  pair(name, region, 'drop(a);', code, { resources: { take: 'drop' } })
const promise = `/** @prove r=>r>=0n */
export async function load(p:Promise<bigint>){try{const x=await p;return x<0n?-x:x}catch{return 0n}}`
pair('promise fulfillment', promise, '-x:x', 'x:x')
pair('promise rejection', promise, 'return 0n', 'return -1n')
pair(
  'catch a guarded throw',
  `/** @prove r=>r>=0n */
export function check(x:bigint){try{if(x<0n)throw x;return x}catch{return 0n}}`,
  'x<0n',
  'x>0n',
)
const events = `function init(){return 0n}
/** @requires s>=0n
 * @prove r=>r===(e?s+1n:0n) */
export function step(s:bigint,e:boolean){return e?s+1n:0n}`
pair('event base', events, 'return 0n', 'return -1n', { induct: { step: 'init' } })
pair('event step', events, 'return e?s+1n', 'return e?s-1n', { induct: { step: 'init' } })
test('event preservation is independent of the postcondition', async () => {
  const r = await verify({
    ...fixture(events.replaceAll('s+1n', 's-1n')),
    command: 'certify',
    induct: { step: 'init' },
  })
  assert.equal(r.ok, false)
  assert.match(readFileSync(r.proofs[0].log!, 'utf8'), /step|_invariant/)
})
test('combine all contracts, reject a broken sibling', async () => {
  for (const op of ['+', '-']) {
    const r = await verify({
      command: 'certify',
      compose: true,
      ...fixture(
        `import {double} from './lib.js'
/** @prove r=>r===x+x */
export function bill(x:bigint){return double(x)}
/** @prove r=>r===x+x */
export function sum(x:bigint){return x${op}x}`,
        { 'lib.ts': 'export function double(x:bigint){return x+x}' },
      ),
    })
    assert.equal(r.ok, op === '+', JSON.stringify(r.diagnostics))
    if (r.ok) {
      assert.equal(r.composition?.claims.length, 2)
      assert(existsSync(r.composition!.leanModule))
      assert.match(readFileSync(r.composition!.log, 'utf8'), /ts2lean.allContracts/)
    } else assert.equal(r.composition, undefined)
  }
})
const source: LoweringPair['source'] = [
  ['a', 0],
  ['b', 0],
  ['combine', 2],
]
for (const [name, target] of Object.entries<LoweringPair['target']>({
  matching: source,
  swapped: [source[1], source[0], source[2]],
  arity: [source[0], source[1], ['combine', 1]],
  changed: [source[0], source[1], ['other', 2]],
})) {
  test('lowering ' + name, async () => {
    const r = await verifyLowering([{ source, target }])
    assert.equal(r.status, name === 'matching' ? 'verified' : 'unknown', JSON.stringify(r.diagnostic))
  })
}
test('malformed source and unsupported effects fail closed', async () => {
  assert.throws(() => loweringUnit([{ source: [['x', 2]], target: source }]), /underflow/)
  assert.throws(() => loweringUnit([{ source, target: [['x', -1]] }]), /Invalid/)
  assert.throws(() => loweringUnit([]), /Empty/)
  await assert.rejects(verify({ command: 'check', compose: true }), /compose/)
  const r = await verify({
    command: 'certify',
    ...fixture(`
/** @prove r=>true */
export function input(x:{n:bigint}){x.n=1n;return x.n}
/** @prove r=>true */
export function frac(){return 0.1}
/** @prove r=>true */
export async function pending(x:Promise<number>){return await x}
/** @prove r=>true */
export function escape(x:bigint){const a={n:x};a.n=0n;return a}
/** @prove r=>true */
export function optional(x:{n?:number}){return x.n}
`),
  })
  assert.equal(r.coverage.unsupported, 5, JSON.stringify(r.diagnostics))
})
