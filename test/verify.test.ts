import type { Report } from '../dist/index.js'
import { test } from 'node:test'
import assert from 'node:assert/strict'
import { mkdtempSync, writeFileSync, readFileSync } from 'node:fs'
import { join } from 'node:path'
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
