import type { Report } from '../dist/index.js'
import { test } from 'node:test'
import assert from 'node:assert/strict'
import { mkdirSync, mkdtempSync, writeFileSync, readFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { tmpdir } from 'node:os'
import { verify, doctor } from '../dist/index.js'
import { auditOutput } from '../dist/lean.js'

function fixture(text: string, extra: Record<string, string> = {}) {
  const dir = mkdtempSync(join(tmpdir(), 'ts2lean-test-'))
  const project = join(dir, 'tsconfig.json')
  writeFileSync(
    project,
    JSON.stringify({
      compilerOptions: { strict: true, types: [], target: 'es2022', module: 'nodenext', noEmit: true },
      include: ['*.ts'],
    }),
  )
  for (const [file, body] of Object.entries({ 'main.ts': text, ...extra }))
    writeFileSync(join(dir, file), body)
  return { project }
}
const statuses = (r: Report) =>
  Object.fromEntries(r.proofs.map((p) => [p.id.split('#')[1].split(':')[0], p.status]))
const check = async (src: string, extra?: Record<string, string>) => verify(fixture(src, extra))

test('exact TS 7 and Lean versions, audited kernel output', async () => {
  const d = await doctor()
  assert.equal(d.typescript, '7.0.2')
  assert.ok(d.ok, d.message)
  assert.equal(auditOutput("'T' depends on axioms: [sorryAx]", ['T'])!.code, 'FORBIDDEN_AXIOM')
  assert.equal(auditOutput('', ['T'])!.code, 'LEAN_OUTPUT')
})
test('project, arrow binding, branches, captures and cross-file helpers', async () => {
  const r = await check(
    `
import {offset, add} from './dep.js'
/**
 * @requires n >= 0n
 * @prove r => r >= n
 * @prove r => r === add(n, offset)
 */
export function good(n:bigint){
  const f=(y:bigint)=>n+y
  return f(offset)
}
/** @prove output => output >= 0n */
export function absolute(result:bigint){
  if(result<0n) return -result
  return result
}
/** @prove r => r === (x < 0n ? 0n : x) */
export function clamp(x:bigint){return x < 0n ? 0n : x}
`,
    { 'dep.ts': 'export const offset=2n; export function add(a:bigint,b:bigint){return a+b}' },
  )
  assert.equal(r.ok, true, JSON.stringify(r.diagnostics))
  assert.equal(r.coverage.verified, 3)
  for (const p of r.proofs) {
    assert.match(readFileSync(p.leanFile!, 'utf8'), /theorem ts2lean/)
    assert.doesNotMatch(readFileSync(p.log!, 'utf8'), /sorryAx/)
  }
})
test('proof search never equates samples with proof', async () => {
  const r = await check(`
/** @prove y => y > x */
export function wrong(x:bigint){return x-1n}
/**
 * @requires x > 100n && x < 0n
 * @prove y => y === x
 */
export function empty(x:bigint){return x}
/** @prove y => y > x */
export function over(x:number){return x+1}
/** @prove y => y === x */
export function loop(x:bigint){while (x>0n) x--; return x}
/**
 * @requires x !== 0n && 10n / x === 5n
 * @prove y => y === 5n
 */
export function div(x:bigint){return 10n/x}
`)
  assert.deepEqual(
    statuses(r),
    {
      wrong: 'counterexample',
      empty: 'vacuous',
      over: 'counterexample',
      loop: 'unsupported',
      div: 'verified',
    },
    JSON.stringify(r.diagnostics),
  )
  assert.equal(r.exitCode, 1)
  assert.ok(r.proofs[0].witness)
  assert.equal(r.proofs[2].violation!.code, 'UNSAFE_INTEGER')
})
test('nullish access checked on feasible paths, non-null assertion erased', async () => {
  const r = await verify({
    ...fixture(`
type User = { id: bigint } | null | undefined
export function bad(u:User){return u!.id}
export function guard(u:User){if (u === null || u === undefined) return 0n; return u.id}
export function fallback(u:User){return u?.id ?? 0n}
`),
    command: 'safety',
    checks: ['nullSafety'],
  })
  assert.deepEqual(
    statuses(r),
    { bad: 'counterexample', guard: 'verified', fallback: 'verified' },
    JSON.stringify(r.diagnostics),
  )
  assert.equal(r.proofs[0].violation!.code, 'NULL_DEREFERENCE')
  assert.ok(['null', 'undefined'].includes(String(r.proofs[0].witness!['u$tag'])))
})
test('Lean replays timer traces through early return and throw', async () => {
  const r = await verify({
    ...fixture(`
export function leaked(fail:boolean){
  const timer=setInterval(()=>{},100)
  if (fail) throw 1
  clearInterval(timer)
}
export function clean(fail:boolean){
  const timer=setInterval(()=>{},100)
  const alias=timer
  try { if(fail) throw 1; return } finally {clearInterval(alias)}
}
`),
    command: 'safety',
    checks: ['resourceLifecycle'],
  })
  assert.deepEqual(
    statuses(r),
    { leaked: 'counterexample', clean: 'verified' },
    JSON.stringify(r.diagnostics),
  )
  assert.equal(r.proofs[0].witness!.fail, true)
  assert.equal(r.proofs[0].violation!.exit, 'throw')
  assert.match(readFileSync(r.proofs[1].leanFile!, 'utf8'), /List.erase/)
})
test('reject empty selection, malformed predicates, shadowing and TS errors', async () => {
  const empty = await check('export function f(){return 0}')
  assert.equal(empty.diagnostics[0].code, 'EMPTY_PROOF')
  const bad = await check('/** @prove x => x === x */\nexport function f(x:bigint){return x}')
  assert.equal(bad.proofs[0].status, 'invalid')
  const wrong = await check('/** @prove y => missing >= y */\nexport function f(x:bigint){return x}')
  assert.equal(wrong.proofs[0].status, 'invalid')
  const type = await check('/** @prove r => true */\nexport function f():number {return true}')
  assert.ok(type.diagnostics.some((d) => d.code === 'TS2322'))
  const unsupported = await check('/** @prove x => true */\nexport const fn=(a:number)=>a')
  assert.ok(!unsupported.ok)
})
test('emit never claims proof, missing binary is unavailable', async () => {
  const opts = {
    ...fixture('/** @prove y => y === x */\nexport function f(x:bigint){return x}'),
    lean: 'missing-lean-ts2lean-test',
  }
  const emitted = await verify({ ...opts, command: 'emit' })
  assert.equal(emitted.proofs[0].status, 'emitted')
  const failed = await verify(opts)
  assert.equal(failed.exitCode, 3)
  assert.equal(failed.proofs[0].status, 'unavailable')
})
test('helpers with branches and immediate captures retain semantics', async () => {
  const r = await check(`
function abs(x:bigint){if(x<0n)return -x;return x}
/** @prove n => n >= 0n */
export function closure(x:bigint){return ((y:bigint)=>abs(y+x))(1n)}
/** @prove r => r === x */
export function large(x:bigint){return x+123456789012345678901234567890n-123456789012345678901234567890n}
`)
  assert.ok(r.ok, JSON.stringify(r.diagnostics))
  assert.equal(r.coverage.verified, 2)
})
test('unknown host effects and callbacks never imply full safety', async () => {
  const r = await verify({
    ...fixture(`
type User={id:bigint}|null
export function later(u:User){
  const id=setInterval(()=>u!.id,100)
  clearInterval(id)
}
export function unknownHost(){console.log(1)}
`),
    command: 'safety',
  })
  assert.deepEqual(
    r.proofs.map((p) => p.status),
    ['unsupported', 'verified', 'unsupported', 'unsupported'],
  )
})
test('formula size and incomplete domains fail closed', async () => {
  const chain = Array.from({ length: 32 }, (_, i) => 'const v' + (i + 1) + '=v' + i + '+v' + i).join(';')
  const r = await check(
    '/** @prove r => r === r */\nexport function big(v0:bigint){' + chain + ';return v32}',
  )
  assert.equal(r.proofs[0].status, 'unknown')
  assert.equal(r.diagnostics[0].code, 'EXPANSION_LIMIT')
})

test('unbounded recursive specifications need finite evaluations, including for counterexamples', async () => {
  const r = await check(`
function all(n:bigint):boolean {return n<=0n?true:all(n-1n)}
function diverge(n:bigint):boolean {return n===0n?true:diverge(n+1n)}
function copy(n:bigint, v:bigint):bigint {if(n<=0n)return v;return copy(n-1n,v)}
/** @prove r => all(r) */
export function good(n:bigint){return n}
/** @prove r => diverge(r) */
export function bad(n:bigint){return n}
/** @prove r => r === copy(n, v) */
export function wrong(n:bigint, v:bigint){return v+1n}
`)
  assert.deepEqual(
    statuses(r),
    { good: 'verified', bad: 'unknown', wrong: 'counterexample' },
    JSON.stringify(r.diagnostics),
  )
  assert.ok(r.proofs[0].theorems!.some((t) => t.endsWith('_tail0')))
  assert.match(readFileSync(r.proofs[0].leanFile!, 'utf8'), /inductive ts2lean.F0_tail0_Eval/)
  assert.equal(r.proofs[1].witness, undefined)
})

test('state induction checks the actual base, step and every finite history', async () => {
  const project = fixture(`
type Wallet={balance:bigint; closed:boolean}
function empty():Wallet {return {balance:0n,closed:false}}
function broken():Wallet {return {balance:-1n,closed:false}}
function valid(w:Wallet){return w.balance>=0n}
/**
 * @requires valid(w)
 * @prove next => next.balance >= w.balance
 */
export function credit(w:Wallet, close:boolean):Wallet{
  if(w.closed)return w
  return {...w,closed:close,balance:w.balance+1n}
}
/**
 * @requires valid(w)
 * @prove next => next.closed === w.closed
 */
export function debit(w:Wallet):Wallet{return {...w,balance:w.balance-1n}}
`)
  const r = await verify({ ...project, induct: { credit: 'empty', debit: 'empty' } })
  assert.deepEqual(
    statuses(r),
    { credit: 'verified', debit: 'counterexample' },
    JSON.stringify(r.diagnostics),
  )
  assert.ok(r.proofs.every((p) => /^[a-f0-9]{64}$/.test(p.coreDigest ?? '')))
  assert.ok(r.proofs[0].theorems!.includes('ts2lean.F0_invariant'))
  assert.match(readFileSync(r.proofs[0].leanFile!, 'utf8'), /induction h with/)
  assert.equal(r.proofs[1].violation?.code, 'INVARIANT_STEP')
  const bad = await verify({ ...project, induct: { credit: 'broken' } })
  assert.equal(bad.proofs[0].violation?.code, 'INVALID_INITIAL_STATE')
  assert.equal(
    (await verify({ ...project, induct: { missing: 'empty' } })).diagnostics[0].code,
    'INDUCTION_TARGET',
  )
})

test('bounded checks keep typed initializers and record event fields in induction', async () => {
  const project = fixture(`
type State = {locked:boolean, sent:boolean}
type Event = {kind:'lock'|'send', enabled:boolean}
function start():State {return {locked:false,sent:false}}
/** @requires !s.sent || s.locked @prove r => !s.locked || r.locked */
export function step(s:State,e:Event):State {
  if(e.kind==='lock') return {...s,locked:true}
  if(s.locked && e.enabled) return {...s,sent:true}
  return s
}
/** @requires !s.sent || s.locked @prove r => !s.locked || r.locked */
export function unsafe(s:State,e:Event):State {
  if(e.kind==='send' && e.enabled) return {...s,sent:true}
  return s
}
`)
  const report = await verify({ ...project, unroll: 8, induct: { step: 'start', unsafe: 'start' } })
  assert.deepEqual(
    statuses(report),
    { step: 'verified', unsafe: 'counterexample' },
    JSON.stringify(report.diagnostics),
  )
  assert.ok(report.proofs[0].theorems?.includes('ts2lean.F0_invariant'))
  assert.equal(report.proofs[1].violation?.code, 'INVARIANT_STEP')
  assert.equal(report.proofs[1].witness?.['e.kind'], 'send')
})

test('fixed arrays and reference algorithms support comparison, indexing, and local accumulation', async () => {
  const r = await verify({
    ...fixture(
      `
import {reference} from './library.js'
/**
 * @requires values.length === 3
 * @prove total => total === reference(values)
 */
export function sum(values:readonly bigint[]){
  let total=0n
  for(let i=0;i<values.length;i++){total+=values[i]}
  return total
}
/** @prove r => r.a===x[1] && r.b===x[0] */
export function swap(x:readonly [bigint,bigint]){return {a:x[1],b:x[0]}}
/** @prove r => r === x[0] */
export function bad(x:readonly [bigint,bigint],i:number){return x[i]}
/** @prove r => r === x[0] */
export function anyLength(x:bigint[]){return x[0]}
`,
      {
        'library.ts':
          'export function reference(x:readonly bigint[]){let r=0n;for(const v of x)r+=v;return r}',
      },
    ),
    unroll: 3,
  })
  assert.deepEqual(
    statuses(r),
    { sum: 'verified', swap: 'verified', bad: 'counterexample', anyLength: 'unsupported' },
    JSON.stringify(r.diagnostics),
  )
  assert.equal(r.proofs[2].violation?.code, 'INDEX_OUT_OF_BOUNDS')
})

test('bounded recursion and while loops require a proof excluding cutoff paths', async () => {
  const project = fixture(`
function sum(n:bigint):bigint {return n<=0n?0n:n+sum(n-1n)}
/**
 * @requires n >= 0n && n <= 4n
 * @prove r => r === sum(n)
 */
export function series(n:bigint){
  let total=0n
  let i=n
  while(i>0n){total=total+i;i--}
  return total
}
/**
 * @requires n >= 0n && n <= 4n
 * @prove r => r === 2n*n
 */
export function twice(n:bigint):bigint {return n===0n?0n:2n+twice(n-1n)}
/** @prove r => r === self(n) */
export function self(n:bigint){return n}
`)
  const r = await verify({ ...project, unroll: 4 })
  assert.deepEqual(
    statuses(r),
    { series: 'verified', twice: 'verified', self: 'unsupported' },
    JSON.stringify(r.diagnostics),
  )
  const short = await verify({ ...project, unroll: 2 })
  assert.deepEqual(statuses(short), { series: 'unknown', twice: 'unknown', self: 'unsupported' })
  for (const proof of short.proofs.slice(0, 2)) assert.equal(proof.violation?.code, 'UNROLL_LIMIT')
  await assert.rejects(verify({ ...project, unroll: 33 }), /Unroll/)
})

test('bounded early returns preserve the base case, fallback and cutoff', async () => {
  const project = fixture(`
/** @requires n>=0 && n<=3 @prove r=>r===2*n */
export function twice(n:number):number {
  if(n===0) return 0
  return 2+twice(n-1)
}
/** @requires n>=0 && n<=3 @prove r=>r===2*n */
export function wrong(n:number):number {
  if(n===0) { return 1 }
  return 2+wrong(n-1)
}
`)
  const report = await verify({ ...project, unroll: 3 })
  assert.deepEqual(
    statuses(report),
    { twice: 'verified', wrong: 'counterexample' },
    JSON.stringify(report.diagnostics),
  )
  const short = await verify({ ...project, unroll: 2 })
  assert.equal(short.proofs[0].status, 'unknown')
  assert.equal(short.proofs[0].violation?.code, 'UNROLL_LIMIT')
})

test('unbounded loop vs recursive specification and a changed implementation', async () => {
  const example = readFileSync(new URL('../examples/contracts.ts', import.meta.url), 'utf8')
  const r = await verify({ ...fixture(example), induct: { credit: 'openAccount' } })
  assert.deepEqual(
    statuses(r),
    { units: 'verified', credit: 'verified', total: 'verified' },
    JSON.stringify(r.diagnostics),
  )
  assert.ok(r.proofs[0].theorems!.filter((n) => /_tail\d+$/.test(n)).length === 2)
  const incorrect = await check(example.replace('total += 2n', 'total += 3n'))
  assert.equal(incorrect.proofs[0].status, 'counterexample')
  const divergent = await check(example.replace('left--', 'left++'))
  assert.equal(divergent.proofs[0].status, 'unknown')
})

test('inductive summation uses no unfolding limit, and unreachable calls do not require termination', async () => {
  const r = await check(`
function sum(n: bigint): bigint { return n <= 0n ? 0n : n + sum(n - 1n) }
function forever(n: bigint):boolean{return forever(n)}
/**
 * @requires count >= 0n
 * @prove total => total === sum(count)
 */
export function range(count: bigint) {
  let i=count
  let total=0n
  while (i>0n) {total=total+i;i=i-1n}
  return total
}
/** @prove r => true || forever(r) */
export function unused(n:bigint){return n}
/** @prove r => forever(r) */
export function called(n:bigint){return n}
/** @prove r => r === n */
export function guarded(n:bigint){
 let i=n
 try {while(i>0n)i--;return i} finally {return i}
}
`)
  assert.deepEqual(
    statuses(r),
    { range: 'verified', unused: 'verified', called: 'unsupported', guarded: 'unsupported' },
    JSON.stringify(r.diagnostics),
  )
  assert.equal(r.proofs[2].leanFile, undefined)
  assert.match(r.diagnostics.find((d) => d.proofId === r.proofs[2].id)!.message, /Recursive/)
})

test('symbolic UTF-16, unions, optional fields, and fall-through', async () => {
  const r = await check(String.raw`
type Entry={kind:'some',value?:bigint|null}|{kind:'none'}
/** @prove r => r === (x.kind==='none'?0n:x.value??0n) */
export function read(x:Entry){switch(x.kind){case 'none':return 0n;default:return x.value??0n}}
/** @prove r => r === (x === '' ? 0 : x.length) */
export function len(x:string){return x.length}
/** @prove r => r.length === x.length + 2 */
export function suffix(x:'a'|'中文'){return x+'😀'}
/** @prove r => r */
export function noZero(x:'\0x'|'x'|''){return x!=='\0x'}
/** @prove r => r */
export function unicode(x:'中'|'🦊'){return x!=='🦊'}
/** @prove r => r === 1 */
export function fall(x:1|2){let n=0;switch(x){case 1:n++;case 2:n++;break}return n}
/** @prove r => r===1n */
export function optional(x:{a?:bigint}){return x.a??0n}
/** @prove r => r===1n */
export function sparse(x:{a?:bigint}){return {a:1n,...x}.a}
/** @prove r => r */
export function lone(x:'\ud800'|'x'){return x==='x'}
`)
  assert.deepEqual(
    statuses(r),
    {
      read: 'verified',
      len: 'verified',
      suffix: 'verified',
      noZero: 'counterexample',
      unicode: 'counterexample',
      fall: 'counterexample',
      optional: 'counterexample',
      sparse: 'unsupported',
      lone: 'unsupported',
    },
    JSON.stringify(r.diagnostics),
  )
  assert.equal(r.proofs[3].witness!.x, '\0x')
  assert.equal(r.proofs[4].witness!.x, '🦊')
})
test('binary fractions retain scales through operations and branches', async () => {
  const r = await check(`
/** @prove r => r === (b ? 0.75 : -0.25) */
export function scale(b:boolean){let x=b?1:0; x-=0.5; x+=1/4;return x}
/** @prove r => r===1.5 && r%1===0.5 */
export function exact(){return 0.5*1.5/0.5}
/** @prove r => r===0 */
export function wrong(){return Math.abs(-0.25)}
/** @prove r => r>=0 */
export function clamp(x:number){return Math.max(0,x)}
/** @prove r => true */
export function rounded(){return 0.1}
/** @prove r => true */
export function overflow(x:number){return x+0.5}
`)
  assert.deepEqual(
    statuses(r),
    {
      scale: 'verified',
      exact: 'verified',
      wrong: 'counterexample',
      clamp: 'verified',
      rounded: 'unsupported',
      overflow: 'counterexample',
    },
    JSON.stringify(r.diagnostics),
  )
})
test('bounded dense arrays preserve empty paths, callback guards, order and indexes', async () => {
  const r = await check(`
/** @requires xs.length <= 2
 * @prove r => r===xs.length */
export function count(xs:bigint[]){let n=0;for(const x of xs)n++;return n}
/** @requires xs.length <= 2
 * @prove r => r===xs.length */
export function mapped(xs:bigint[]){return xs.map(x=>x+1n).length}
/** @requires xs.length <= 2
 * @prove r => r>=0n */
export function short(xs:bigint[]){return xs[0]}
/** @prove r => r===x[0]+x[1]+2n */
export function sum2(x:[bigint,bigint]){return x.map(i=>i+1n).reduce((a,b)=>a+b,0n)}
/** @prove r => r===2n */
export function filter(){return [1n,2n,3n].filter(x=>x>1n)[0]}
/** @prove r => r */
export function guard(){return [1n,0n].some(x=>1n/x===1n)}
/** @prove r => r===2n */
export function order(){return [3n,2n,1n].filter(x=>x>1n)[0]}
`)
  assert.deepEqual(
    statuses(r),
    {
      count: 'verified',
      mapped: 'verified',
      short: 'counterexample',
      sum2: 'verified',
      filter: 'verified',
      guard: 'verified',
      order: 'counterexample',
    },
    JSON.stringify(r.diagnostics),
  )
  assert.equal(r.proofs[2].witness!['xs.length'], '0')
})
test('explicit throws, await rejection, finally and promise chaining', async () => {
  const r = await check(`
/** @prove r => r>=0n */
export async function caught(p:Promise<bigint>){try{const x=await p;return x<0n?0n:x}catch{return 0n}}
/** @prove r => r>=0n */
export async function adopted(p:Promise<bigint>){try{return p}catch{return 0n}}
/** @prove r => r>=0n */
export async function chain(p:Promise<bigint>){return p.then(x=>x>0n?x:0n).catch(()=>0n)}
/** @prove r => r>=0n */
export async function bad(p:Promise<bigint>){return p.then(x=>0n,()=>-1n)}
/** @prove r => r===2n */
export async function cleanup(){try{return await Promise.reject(1)}finally{return 2n}}
/** @prove r => r===2n */
export function syncThrow(){try{throw 2n}catch(e){return e}}
/** @prove r => r===1n */
export async function delayed(p:Promise<bigint>){let n=1n;const q=p.then(()=>n);n++;return q}
`)
  assert.deepEqual(
    statuses(r),
    {
      caught: 'verified',
      adopted: 'counterexample',
      chain: 'verified',
      bad: 'counterexample',
      cleanup: 'verified',
      syncThrow: 'verified',
      delayed: 'unsupported',
    },
    JSON.stringify(r.diagnostics),
  )
  assert.equal(r.proofs[1].violation?.code, 'PROMISE_REJECTION')
  assert.equal(r.proofs[3].witness!['p$fulfilled'], false)
})
test('direct aliases and captured cells use the current path store', async () => {
  const r = await check(`
function identity<T>(x:T){return x}
/** @prove r => r===x+1n */
export function local(x:bigint){let n=x;const read=()=>n;n++;return identity(read())}
/** @prove r => r===x+1n */
export function inner(x:bigint){function add(y:bigint){return x+y}return add(1n)}
/** @prove r => r===x+(b?1n:0n) */
export function alias(x:bigint,b:boolean){const rec={x};const other=rec;if(b)other.x++;return rec.x}
/** @prove r => r===x */
export function stale(x:bigint){const o={x};const read=()=>o.x; o.x++; return read()}
/** @prove r => true */
export function shared(x:{v:number},y:{v:number}){x.v++;return y.v}
/** @prove r => r.v===x.v+1n */
export function modify(x:{v:bigint}){const alias=x;alias.v++;return x}
/** @prove r => r.v===x.v */
export function forget(x:{v:bigint}){x.v++;return x}
`)
  assert.deepEqual(
    statuses(r),
    {
      local: 'verified',
      inner: 'verified',
      alias: 'verified',
      stale: 'counterexample',
      shared: 'unsupported',
      modify: 'verified',
      forget: 'counterexample',
    },
    JSON.stringify(r.diagnostics),
  )
})

test('heap reachability checks timer captures and return/throw graphs independently', async () => {
  const r = await verify({
    ...fixture(`
type Item={n:bigint}
export function held(item:Item,keep:boolean){
  const alias={item}
  const h=setInterval(()=>alias.item.n,10)
  if(!keep)clearInterval(h)
}
export function cleared(item:Item){const h=setTimeout(()=>item.n,1);clearTimeout(h);return {...item}}
export function copied(item:Item){const n=item.n;setInterval(()=>n,10)}
export function escaped(item:Item){return [{nested:item}]}
export function thrown(item:Item){throw item}
export function unsupported(item:Item){setInterval(()=>later.n,2);const later=item}
`),
    command: 'safety',
    checks: ['heapReachability'],
    targetObject: 'item',
  })
  assert.deepEqual(
    statuses(r),
    {
      held: 'counterexample',
      cleared: 'verified',
      copied: 'verified',
      escaped: 'counterexample',
      thrown: 'counterexample',
      unsupported: 'unsupported',
    },
    JSON.stringify(r.diagnostics),
  )
  assert.equal(r.proofs[0].witness!.keep, true)
  assert.equal(r.proofs[4].violation!.exit, 'throw')
  assert.match(readFileSync(r.proofs[1].leanFile!, 'utf8'), /List.erase/)
})
test('peak capacity is independent of final cleanup and external protocols are explicit', async () => {
  const p = fixture(`
declare function acquire():number
declare function release(x:number):void
export function burst(flag:boolean){
 const one=acquire()
 if(flag){const two=acquire();release(two)}
 release(one)
}
export function leak(){const h=acquire()}
export function serial(){const a=acquire();release(a);release(a);const b=acquire();release(b)}
`)
  const r = await verify({
    ...p,
    command: 'safety',
    checks: ['capacity', 'resourceLifecycle'],
    maxLive: 1,
    resources: { acquire: 'release' },
  })
  assert.deepEqual(
    r.proofs.map((p) => p.status),
    ['counterexample', 'verified', 'verified', 'counterexample', 'verified', 'verified'],
    JSON.stringify(r.diagnostics),
  )
  assert.equal(r.proofs[0].witness!.flag, true)
  assert.match(readFileSync(r.proofs[0].leanFile!, 'utf8'), /List.length/)
  assert.ok(r.proofs[0].model?.some((m) => m.includes('acquire / release')))
  const plain = await verify({ ...p, command: 'safety', checks: ['resourceLifecycle'] })
  assert.ok(plain.proofs.every((p) => p.status === 'unsupported'))
  await assert.rejects(verify({ ...p, command: 'safety', checks: ['capacity'] }), /max-live/)
  await assert.rejects(verify({ ...p, command: 'safety', checks: ['heapReachability'] }), /target-object/)
})

test('array length without a bound, concrete methods, deferred closure chains', async () => {
  const r = await check(`
class Box<T>{constructor(readonly value:T){} read(){return this.value}}
class Twice extends Box<bigint>{read(){return this.value*2n}}
/** @prove r => r===x */
export function box(x:bigint){return new Box(x).read()}
/** @prove r => r===x */
export function inherited(x:bigint){return new Twice(x).read()}
/** @prove r => r>=0 && r<=4294967295 */
export function lengthOf(xs:string[]){return xs.length}
/** @prove r => r===0 */
export function underestimate(xs:bigint[]){return xs.length}
/** @prove r => r===0n */
export function notEmpty(xs:bigint[]){let n=0n;for(const x of xs)n+=x;return n}
/** @prove r => r===0n */
export async function capture(p:Promise<bigint>){let n=0n;const read=()=>n;const q=p.then(()=>read(),()=>0n);n++;return q}
`)
  assert.deepEqual(
    statuses(r),
    {
      box: 'verified',
      inherited: 'unsupported',
      lengthOf: 'verified',
      underestimate: 'counterexample',
      notEmpty: 'unsupported',
      capture: 'unsupported',
    },
    JSON.stringify(r.diagnostics),
  )
})
test('classic JSX follows the configured factory body', async () => {
  const p = fixture('')
  const file = join(p.project, '..', 'view.tsx')
  writeFileSync(
    p.project,
    JSON.stringify({
      compilerOptions: {
        jsx: 'react',
        jsxFactory: 'create',
        strict: true,
        target: 'es2022',
        types: [],
        noEmit: true,
      },
      include: ['*.tsx'],
    }),
  )
  const body = `
declare namespace JSX { interface IntrinsicElements { box:{value:bigint} } interface Element {count:bigint} }
function create(tag:string,props:{value:bigint}){return {count:props.value}}
/** @prove r => r.count===n */
function view(n:bigint){return <box value={n}/>}
`
  writeFileSync(file, body)
  const good = await verify(p)
  assert.deepEqual(statuses(good), { view: 'verified' }, JSON.stringify(good.diagnostics))
  assert.match(good.proofs[0].coreDigest ?? '', /^[a-f0-9]{64}$/)
  writeFileSync(file, body.replace('count:props.value', 'count:props.value+1n'))
  const bad = await verify(p)
  assert.match(bad.proofs[0].coreDigest ?? '', /^[a-f0-9]{64}$/)
  assert.deepEqual(statuses(bad), { view: 'counterexample' })
  writeFileSync(
    file,
    body.replace(
      'function view(n:bigint)',
      'function view(n:bigint,create:(t:string,p:{value:bigint})=>{count:bigint})',
    ),
  )
  assert.equal((await verify(p)).proofs[0].status, 'unsupported')
})

test('returned functions, cell writes, parallel inputs and exact scaling', async () => {
  const r = await check(`
const inc=(x:bigint)=>x+1n
/** @prove f => f(1n) === x+1n */
export function closure(x:bigint){return (n:bigint)=>x+n}
/** @prove r => r===x+2n */
export function count(x:bigint){let n=x;const tick=()=>{n++};tick();tick();return n}
/** @prove r => r===x */
export function stale(x:bigint){let n=x;const tick=()=>{n=inc(n)};tick();return n}
/** @prove r => r===x */
export function half(x:number){return (x/2)*2}
/** @prove r => r===0n || r===x */
export async function join(p:Promise<bigint>,x:bigint){
 try{const results=await Promise.all([p,Promise.resolve(x)]);return results[1]}catch{return 0n}
}
`)
  assert.deepEqual(
    statuses(r),
    { closure: 'verified', count: 'verified', stale: 'counterexample', half: 'verified', join: 'verified' },
    JSON.stringify(r.diagnostics),
  )
})

test('settlement tags, explicit event induction and unsupported heap assumptions', async () => {
  const p = fixture(`
function initial(){return 0n}
/** @requires n >= 0n
 * @prove r => r>=0n */
export function transition(n:bigint,event:'reset'|'add'){return event==='reset'?0n:n+1n}
/** @prove r => r>=0n */
export async function settled(p:Promise<bigint>){
 const xs=await Promise.allSettled([p])
 if(xs[0].status==='rejected')return 0n
 const v=xs[0].value
 return v<0n?-v:v
}
/** @prove r => r===0n */
export async function missed(p:Promise<bigint>){
 const xs=await Promise.allSettled([p])
 return xs[0].status==='rejected'?-1n:0n
}
/** @prove r => true */
export async function reason(p:Promise<bigint>){
 const xs=await Promise.allSettled([p])
 return xs[0].status==='rejected'?xs[0].reason:0n
}
/** @prove r => r===0 */
export function impossible(xs:never[]){return xs.length}
`)
  const r = await verify({ ...p, induct: { transition: 'initial' } })
  assert.deepEqual(
    statuses(r),
    {
      transition: 'verified',
      settled: 'verified',
      missed: 'counterexample',
      reason: 'unsupported',
      impossible: 'unsupported',
    },
    JSON.stringify(r.diagnostics),
  )
  assert.equal(r.proofs[2].witness!['p$fulfilled'], false)
  assert.ok(r.proofs[0].theorems?.includes('ts2lean.F0_invariant'))
})

test('induction checks finite state membership independently of type assertions', async () => {
  const p = fixture(`
type Mode='open'|'closed'
function start():Mode{return 'open'}
/** @requires mode==='open'||mode==='closed'
 * @prove r => r==='closed'||r===mode */
export function close(mode:Mode,flag:boolean):Mode{return flag?'closed':mode}
/** @requires mode==='open'||mode==='closed'
 * @prove r => true */
export function lie(mode:Mode):Mode{return 'lost' as Mode}
`)
  const r = await verify({ ...p, induct: { close: 'start', lie: 'start' } })
  assert.deepEqual(statuses(r), { close: 'verified', lie: 'counterexample' }, JSON.stringify(r.diagnostics))
  assert.equal(r.proofs[1].violation!.code, 'INVARIANT_STEP')
})
test('an external function called timer cannot clear a DOM handle', async () => {
  const p = fixture(`
declare function acquire():number
declare function timer(n:number):void
export function mixed(){const h=setTimeout(()=>{},100);timer(h)}
`)
  const r = await verify({
    ...p,
    command: 'safety',
    checks: ['resourceLifecycle'],
    resources: { acquire: 'timer' },
  })
  assert.deepEqual(statuses(r), { mixed: 'unsupported' })
})

const structuralExample = readFileSync(new URL('../examples/structural.ts', import.meta.url), 'utf8')
test('structural proofs check all finite lists, parametric data, functional stores, tree induction and Core', async () => {
  const r = await check(structuralExample)
  assert.equal(r.coverage.verified, 15, JSON.stringify(r.diagnostics))
  assert.ok(r.ok)
  const proof = (name: string) => r.proofs.find((p) => p.id.includes('#' + name + ':'))!
  const lean = (name: string) => readFileSync(proof(name).leanFile!, 'utf8')
  assert.match(lean('copy'), /A : Type/)
  assert.match(lean('leaves'), /induction x/)
  assert.match(lean('norm'), /apply TsCore.foldInvariant/)
  assert.match(lean('twice'), /apply TsCore.sound/)
  assert.match(lean('count'), /\.branch/)
  assert.deepEqual(
    proof('twice').contracts?.map((x) => x.tag),
    ['invariant', 'decreases', 'assert'],
  )
  for (const n of ['sound', 'deterministic', 'allResults']) {
    assert.ok(proof('twice').theorems!.includes('TsCore.' + n))
  }
  const out = await verify({ ...fixture(structuralExample), command: 'emit' })
  assert.equal(out.coverage.emitted, 15)
  assert.equal(out.coverage.verified, 0)
})
test('a wrong filter, bad fold, wrong base case, false assertion or non-decreasing loop cannot verify', async () => {
  const r = await check(`
/** @prove r=>forall(r,v=>v>0n) */
export function neg(xs:bigint[]){return xs.filter(x=>x<0n)}
/** @prove r=>r>=0n */
export function sum(xs:bigint[]){return xs.reduce((a,b)=>a+b,0n)}
type Tree = {kind:'leaf'}|{kind:'branch', child:Tree}
/** @prove r=>r>0n */
export function badTree(t:Tree):bigint{
 if(t.kind==='leaf')return 0n
 return badTree(t.child)+1n
}
/** @requires n>=0n
 * @prove r=>r===0n */
export function never(n:bigint){
 let i=n
 /** @invariant i>=0n
  * @decreases i */
 while(i>0n){i++}
 return i
}
/** @requires n>=0n
 * @prove r=>r===0n */
export function lie(n:bigint){
 let i=n
 /** @invariant i>=0n
  * @decreases i */
 while(i>0n){i--}
 /** @assert i>0n */
 return i
}
/** @prove r=>true */
export function missing(n:bigint){
 let i=n
 /** @invariant true */
 while(i>0n){i--}
 return i
}
`)
  assert.deepEqual(
    statuses(r),
    {
      neg: 'unknown',
      sum: 'unknown',
      badTree: 'unknown',
      never: 'unknown',
      lie: 'unknown',
      missing: 'unsupported',
    },
    JSON.stringify(r.diagnostics),
  )
  for (const p of r.proofs.filter((p) => p.status === 'unknown'))
    assert.match(readFileSync(p.log!, 'utf8'), /error:/)
})
test('source lemmas cross files and packages, require call preconditions and recheck changed bodies', async () => {
  const lemma = `/** @lemma
 * @requires n>=0n
 * @prove r=>r>=n */
export function inc(n:bigint){return n+1n}`
  const opts = fixture(
    `import {twice} from './dep.js'
/** @requires n>=0n
 * @prove r=>r>=n */
export function valid(n:bigint){return twice(n)}
/** @prove r=>r>=n */
export function missing(n:bigint){return twice(n)}`,
    {
      'dep.ts': `import {inc as raise} from 'arith'
/** @lemma
 * @requires n>=0n
 * @prove r=>r>=n */
export function twice(n:bigint){return raise(raise(n))}`,
    },
  )
  const dir = dirname(opts.project)
  const pkg = join(dir, 'node_modules', 'arith')
  mkdirSync(pkg, { recursive: true })
  const run = () => verify({ ...opts, files: [join(dir, 'main.ts')] })
  writeFileSync(join(pkg, 'index.ts'), lemma)
  const good = await run()
  assert.deepEqual(
    statuses(good),
    { valid: 'verified', missing: 'unknown' },
    JSON.stringify(good.diagnostics),
  )
  assert.equal(good.proofs[0].dependencies?.length, 2)
  assert.match(good.proofs[0].dependencies![0], /arith\/index.ts#/)
  writeFileSync(join(pkg, 'index.ts'), lemma.replace('n+1n', 'n-1n'))
  const broken = await run()
  assert.equal(broken.coverage.verified, 0)
  assert.equal(broken.coverage.unknown, 2)
})
test('entry snapshots, alias partitions, frame permissions, local mutation, assertions and shadowing', async () => {
  const r = await check(`
type Box={v:bigint}
/** @modifies a.v
 * @prove r=>r===b.v */
export function stale(a:Box,b:Box){a.v++;return b.v}
/** @requires a===b
 * @modifies a.v
 * @prove r=>r===old(a.v)+1n */
export function shared(a:Box,b:Box){b.v++;return a.v}
/** @requires a!==b
 * @modifies a.v
 * @prove r=>true */
export function different(a:Box,b:Box){b.v++;return a.v}
/** @pure
 * @prove r=>true */
export function dirty(a:Box){const f=()=>{a.v++};f();return a.v}
/** @pure
 * @prove r=>implies(a.v>0n,r>0n) */
export function pure(a:Box){const x={...a};x.v++;return x.v}
/** @prove r=>true */
export function claim(n:bigint){
 let x=n
 x++
 /** @assert x>0n */
 return x
}
function iff(a:boolean,b:boolean){return false}
/** @prove r=>iff(true,true) */
export function shadow(n:bigint){return n}
`)
  assert.deepEqual(
    statuses(r),
    {
      stale: 'counterexample',
      shared: 'verified',
      different: 'counterexample',
      dirty: 'counterexample',
      pure: 'verified',
      claim: 'counterexample',
      shadow: 'counterexample',
    },
    JSON.stringify(r.diagnostics),
  )
  assert.equal(r.proofs[2].violation?.code, 'FRAME_VIOLATION')
  assert.equal(r.proofs[3].violation?.code, 'FRAME_VIOLATION')
  assert.equal(r.proofs[5].violation?.code, 'ASSERT_FAILED')
})

test('reject unsupported proof boundaries and cap exponential substitution', async () => {
  const chain = Array.from({ length: 35 }, (_, i) => 'const v' + (i + 1) + '=v' + i + '+v' + i).join('\n')
  const r = await check(
    `
import {opaque} from './foreign.js'
/** @lemma
 * @prove r=>r===n */
export function useDeclaration(n:bigint){return opaque(n)}
/** @lemma
 * @prove r=>r>=n */
export function grow(n:bigint){const v0=n
${chain}
return v35}
/** @prove r=>true */
export function nested(n:bigint){
 if(n>0n){
   /** @assert false */
   return n
 }
 return n
}
/** @prove r=>true */
export function mutate(m:Map<bigint,bigint>){m.set(1n,2n);return m}
/** @pure
 * @modifies a.x
 * @prove r=>true */
export function conflict(a:{x:bigint}){return a.x}
`,
    { 'foreign.d.ts': '/** @lemma */ export declare function opaque(n:bigint):bigint' },
  )
  assert.deepEqual(
    statuses(r),
    {
      useDeclaration: 'unsupported',
      grow: 'unknown',
      nested: 'unsupported',
      mutate: 'unsupported',
      conflict: 'invalid',
    },
    JSON.stringify(r.diagnostics),
  )
  assert.ok(r.diagnostics.some((d) => d.code === 'EXPANSION_LIMIT'))
})

test('proof cache reuses audited artifacts and invalidates on source changes', async () => {
  const p = fixture('/** @prove r=>r===n */ export function same(n:bigint){return n}')
  const out = join(dirname(p.project), 'artifacts')
  const opts = { ...p, out }
  const first = await verify(opts)
  const firstProof = first.proofs[0]
  assert.equal(firstProof.status, 'verified')
  assert.equal(firstProof.cache?.hit, false)
  const second = await verify(opts)
  assert.equal(second.proofs[0].cache?.hit, true)
  assert.equal(second.proofs[0].cache?.sourceArtifacts, dirname(firstProof.leanFile!))
  assert.equal(second.proofs[0].leanFile, firstProof.leanFile)
  writeFileSync(
    join(dirname(p.project), 'main.ts'),
    '/** @prove r=>r===n+1n */ export function same(n:bigint){return n}',
  )
  const changed = await verify(opts)
  assert.equal(changed.proofs[0].cache?.hit, false)
  assert.notEqual(changed.proofs[0].cache?.key, firstProof.cache?.key)
})
