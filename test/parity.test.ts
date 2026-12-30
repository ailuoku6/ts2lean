import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { join } from 'node:path'
import { test } from 'node:test'
import { verify } from '../dist/index.js'
import { fixture, checked } from './pair-helpers.ts'

// Pin both outcomes of the pre-migration examples. Never invoke a second
// compiler. Rebuild the plan and audit bundle without loading TypeScript.
async function compare(
  source: string,
  failures: Record<string, string> = {},
  options: Pick<NonNullable<Parameters<typeof verify>[0]>, 'unroll' | 'induct'> = {},
) {
  const report = await verify({ ...fixture(source), ...options })
  const names = Array.from(source.matchAll(/export (?:async )?function (\w+)/g), (m) => m[1])
  assert.deepEqual(
    report.proofs.map((p) => p.id),
    names.map((name) => 'main.ts#' + name + ':business'),
    JSON.stringify(report.diagnostics),
  )
  for (const [i, p] of report.proofs.entries()) {
    const code = failures[names[i]]
    if (code) {
      assert.equal(p.status, 'counterexample', JSON.stringify(report.diagnostics))
      assert.equal(p.violation?.code, code, p.id)
    } else checked(p)
  }
  execFileSync(process.execPath, [join(import.meta.dirname, 'core-replay.ts'), report.artifacts], {
    timeout: 30000,
  })
  return report
}

test('Core preserves optional inputs, independent generic instances and strict unused arguments', async () => {
  await compare(
    `
function first<T>(x:T,y:T){return x}
const ONE=2n+(-1n)
/** @prove r=>r===(x??0n) */
export function optional(x?:bigint){return x??0n}
/** @prove r=>r===0n||r===1n||r===2n */
export function finite(x?:1n|2n){if(undefined===x)return 0n;return x}
/** @prove r=>r===(x?.v??0n) */
export function optionalRecord(x?:{v:bigint}|null){return x?.v??0n}
/** @prove r=>r===x */
export function choose(x:bigint,y:bigint){return first(true,false)?first(x,y):y}
/** @prove r=>r===x */
export function unused(x:bigint){return first<bigint>(x,ONE/x)}
/** @prove r=>r */
export function missing(x?:bigint){return x!==undefined}
/** @prove r=>r===x */
export function nullBranch(x:bigint|null){return null===x?null:x}
/** @prove r=>r===x */
export function narrowed(x:bigint|null){if(x===null)return null;return x+0n}
/** @prove r=>r===x */
export function asserted(x:bigint|null){return -(-x!)}
`,
    { unused: 'DIVISION_BY_ZERO', missing: 'CONTRACT_FAILED', asserted: 'NULLISH_OPERAND' },
  )
})

test('Core evaluates local calls, method bodies, field aliases and returned captures', async () => {
  await compare(
    `
class Box{constructor(readonly x:bigint){} inc(){const y=this.x;return y+1n}}
function inc(x:bigint){return x+1n}
/** @prove r=>r===x+1n */
export function nested(x:bigint){function plus(y:bigint){const next=y+1n;return next}return plus(x)}
/** @prove r=>r===x+1n */
export function method(x:bigint){return new Box(x).inc()}
/** @prove r=>r===x.v+1n */
export function write(x:{v:bigint}){x.v+=1n;return x.v}
/** @prove r=>r===x.v+1n */
export function alias(x:{v:bigint}){const a=x;a.v=inc(a.v);return x.v}
/** @prove r=>r===x.v */
export function changed(x:{v:bigint}){const a=x;a.v-=1n;return x.v}
/** @prove r=>r===x+1n */
export function update(x:bigint){let y=x;function bump(){y++}bump();return y}
/** @prove f=>f(1n)===x+2n */
export function capture(x:bigint){const y=x+1n;return (n:bigint)=>y+n}
/** @prove f=>f(1n)===x+1n */
export function stale(x:bigint){let y=x;const add=(n:bigint)=>y+n;y++;return add}
/** @prove f=>f(2n)===3n */
export function closed(){return (n:bigint)=>{const z=n+1n;return z}}
/** @prove f=>f(1n)===x */
export function strict(x:bigint){const unused=1n/x;return (n:bigint)=>x}
`,
    { changed: 'CONTRACT_FAILED', stale: 'CONTRACT_FAILED', strict: 'DIVISION_BY_ZERO' },
  )
})

test('Core preserves pending completions, strict evaluation and cleanup jumps', async () => {
  await compare(
    `
function identity(x:bigint){return x}
/** @prove r=>r===x */
export function finallyValue(x:bigint){try{return x-1n}finally{return x}}
/** @prove r=>r===x */
export function saved(x:bigint){let y=x;try{return y}finally{y++}}
/** @prove r=>r===x+1n */
export function nested(x:bigint){let y=x;try{try{throw x}finally{y++}}catch{return y}}
/** @prove r=>r===x */
export function raised(x:bigint){if(x<0n)throw x;return x}
/** @prove r=>r===x */
export function overridden(x:bigint){try{return 1n/x}finally{return x}}
/** @prove r=>r===x */
export function discarded(x:bigint){identity(1n/x);return x}
/** @prove r=>r===x */
export function unreachable(x:bigint){return x;return 1n/x}
/** @prove r=>r===2n */
export function cleanup(){let v=0n;while(v<2n){try{if(v===0n)continue;break}finally{v++}}return v}
`,
    { raised: 'NO_NORMAL_RETURN', overridden: 'DIVISION_BY_ZERO', discarded: 'DIVISION_BY_ZERO' },
    { unroll: 2 },
  )
})

test('Core composes sequential settlement with return, catch and finally', async () => {
  await compare(
    `
/** @prove r=>r===x */
export async function sequence(x:bigint){const p=Promise.resolve(x);await p;const a=await p;const b=await Promise.resolve(a);return b}
/** @prove r=>r===x */
export async function chain(x:bigint){return Promise.resolve(x).then(v=>{const y=v+1n;return y-1n})}
/** @prove r=>r===x */
export async function caught(x:bigint,p:Promise<bigint>){try{await p;const a=await p;return x}catch{return x}}
/** @prove r=>r===x */
export async function ignored(x:bigint,p:Promise<bigint>){await p;return x}
/** @prove r=>r===x */
export async function final(x:bigint,p:Promise<bigint>){try{return await p}finally{return x}}
`,
    { ignored: 'PROMISE_REJECTION' },
  )
})

test('bounded array callbacks receive the actual index, receiver, and closure environment', async () => {
  await compare(
    `
/** @requires xs.length===2
 * @prove r=>r===1 */
export function index(xs:bigint[]){return xs.map((x,i,a)=>a.length-i)[1]}
/** @requires xs.length<=2
 * @prove r=>r===xs.length */
export function local(xs:bigint[]){const f=(x:bigint)=>{const y=x;return y};return xs.map(f).length}
/** @requires xs.length===2
 * @prove r=>r===1 */
export function bad(xs:bigint[]){return xs.reduce((a,x,i)=>a+i+1,0)}
`,
    { bad: 'CONTRACT_FAILED' },
  )
})

test('induction reorders record fields and enforces nested finite state domains', async () => {
  const r = await compare(
    `
type State={count:number,inner:{mode:'open'|'closed',valid:boolean}}
function initial():State{return {inner:{valid:true,mode:'open'},count:0}}
function invalid():State{return {count:0,inner:{mode:'lost' as 'open',valid:true}}}
/** @requires s.count>=0&&s.count<=5
 * @prove r=>r.count>=0 */
export function tick(s:State,reset:boolean):State{
  return {inner:{valid:true,mode:reset?'open':s.inner.mode},count:reset||s.count===5?0:s.count+1}
}
/** @requires s.count>=0
 * @prove r=>true */
export function escaped(s:State):State{return {count:s.count,inner:{mode:'lost' as 'open',valid:true}}}
/** @requires s.count>=0
 * @prove r=>true */
export function badStart(s:State):State{return s}
`,
    { escaped: 'INVARIANT_STEP', badStart: 'INVALID_INITIAL_STATE' },
    { induct: { tick: 'initial', escaped: 'initial', badStart: 'invalid' } },
  )
  assert.ok(r.proofs[0].theorems?.includes('ts2lean.F0_invariant'))
})

test('null safety includes discarded reads, optional input tags and empty timer callbacks', async () => {
  const r = await verify({
    ...fixture(`
export function safe(x?:{v:bigint}){if(!x)return;const v=x.v}
export function fault(x?:{v:bigint}){try{x!.v}catch{return}}
export function timer(){const h=setTimeout(()=>{},10);clearTimeout(h)}
export function deferred(x?:{v:bigint}){setTimeout(()=>x!.v,10)}
`),
    command: 'safety',
    checks: ['nullSafety'],
  })
  assert.deepEqual(
    r.proofs.map((p) => p.status),
    ['verified', 'counterexample', 'verified', 'unsupported'],
    JSON.stringify(r.diagnostics),
  )
  assert.equal(r.proofs[1].violation?.code, 'NULL_DEREFERENCE')
})
test('ownership respects caught throws, cleanup and conditional escape', async () => {
  const r = await verify({
    ...fixture(`
type Item={v:bigint}
export function caught(item:Item){const h=setInterval(()=>item.v,10);try{throw item}catch{clearInterval(h)}}
export function rethrow(item:Item){try{throw item}catch(e){throw e}}
export function choose(item:Item,keep:boolean){return keep?item:{v:0n}}
export function override(item:Item){try{throw item}finally{return {v:0n}}}
`),
    command: 'safety',
    checks: ['heapReachability'],
    targetObject: 'item',
  })
  assert.deepEqual(
    r.proofs.map((p) => p.status),
    ['verified', 'counterexample', 'counterexample', 'verified'],
    JSON.stringify(r.diagnostics),
  )
  assert.equal(r.proofs[1].violation?.exit, 'throw')
  assert.equal(r.proofs[2].witness?.keep, true)
})

test('independent settlements join before the continuation and evaluate the entire list', async () => {
  await compare(
    `
/** @prove r=>r===1n */
export async function outcomes(p:Promise<bigint>){
  const a=await Promise.allSettled([${Array(31).fill('p').join(',')},Promise.reject(0n)])
  return a[30].status===a[0].status&&a[31].status==='rejected'?1n:0n
}
/** @prove r=>r===1n */
export async function empty(){await Promise.resolve();const xs=await Promise.all([]);return xs.length===0?1n:0n}
/** @prove r=>r===1n */
export async function eager(x:bigint){try{await Promise.all([Promise.reject(),1n/x]);return 0n}catch{return 1n}}
`,
    { eager: 'DIVISION_BY_ZERO' },
  )
  const r = await verify(
    fixture(`
/** @prove r=>r===0n */
export async function delayed(p:Promise<bigint>){
  let n=0n
  try{return p.then(()=>n,()=>n)}finally{n++}
}`),
  )
  assert.equal(r.proofs[0].status, 'unsupported')
})
