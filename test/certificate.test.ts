import { spawnSync } from 'node:child_process'
import { test } from 'node:test'
import assert from 'node:assert/strict'
import { mkdtempSync, writeFileSync, readFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { dirname, join } from 'node:path'
import { verify } from '../dist/index.js'

function project(files: Record<string, string>) {
  const dir = mkdtempSync(join(tmpdir(), 'ts2lean-certificate-'))
  writeFileSync(
    join(dir, 'tsconfig.json'),
    JSON.stringify({
      compilerOptions: { strict: true, types: [], target: 'es2022', module: 'nodenext', noEmit: true },
      include: ['*.ts'],
    }),
  )
  for (const [name, source] of Object.entries(files)) writeFileSync(join(dir, name), source)
  return { dir, project: join(dir, 'tsconfig.json') }
}
test('certificate checks normalized source, translation, cross-file calls and exact contracts', async () => {
  const p = project({
    'helper.ts': `/** @lemma
 * @prove r => r === x * x
 * @prove r => r >= 0n
 */
export function square(x:bigint){return x*x}
`,
    'main.ts': `import {square as sq} from './helper.js'
/** @prove r => r >= 0n
 * @prove r => r === sq(x)*sq(x)
 */
export function fourth(x:bigint){
 const result=sq(x)
 return result*result
}
`,
  })
  const r = await verify({
    command: 'certify',
    project: p.project,
    files: [join(p.dir, 'main.ts')],
    out: join(p.dir, 'runs'),
  })
  assert.equal(r.ok, true, JSON.stringify(r.diagnostics))
  assert.equal(r.coverage.verified, 1)
  const certificate = r.proofs[0].certificate!
  assert.ok(certificate.kernelChecked)
  assert.equal(certificate.semanticCore, 'ts2lean.F0.TsCert.compile_correct')
  assert.equal(certificate.functions.length, 2)
  assert.ok(certificate.functions.some((f) => f.key === 'helper.ts#square'))
  assert.match(readFileSync(r.proofs[0].leanFile!, 'utf8'), /f0_src/)
  const artifact = dirname(r.proofs[0].leanFile!)
  const downstream = join(artifact, 'Downstream.lean')
  writeFileSync(
    downstream,
    `import F0
theorem exported_square (x:Int) : ts2lean.F0.f0 x = x*x := by rfl
#print axioms exported_square
`,
  )
  const imported = spawnSync(process.env.TS2LEAN_LEAN || 'lean', ['-DwarningAsError=true', downstream], {
    cwd: artifact,
    encoding: 'utf8',
    env: { ...process.env, LEAN_PATH: artifact },
  })
  assert.equal(imported.status, 0, imported.stdout + imported.stderr)
})
test('a bad implementation or false claim is rejected by Lean', async () => {
  const p = project({
    'main.ts': `/**
 * @prove r => r === x + 1n
 */
export function plusOne(x:bigint){return x-1n}
`,
  })
  const r = await verify({
    command: 'certify',
    project: p.project,
    files: [join(p.dir, 'main.ts')],
    out: join(p.dir, 'runs'),
  })
  assert.equal(r.ok, false)
  assert.equal(r.coverage.unknown, 1)
  assert.equal(r.proofs[0].certificate?.kernelChecked, false)
  assert.equal(r.proofs[0].leanModule, undefined)
  assert.match(readFileSync(r.proofs[0].log!, 'utf8'), /error:/)
})
test('an explicit proof file is scoped to the exact registered claim', async () => {
  const p = project({
    'main.ts': `/**
 * @prove r => r >= 0n
 */
export function square(x:bigint){return x*x}
`,
  })
  const scripts = join(p.dir, 'proofs.json')
  writeFileSync(scripts, JSON.stringify({ 'main.ts#square#0': 'exact decide_eq_true (square_nonneg x0)' }))
  const r = await verify({
    command: 'certify',
    project: p.project,
    files: [join(p.dir, 'main.ts')],
    proofFile: scripts,
    out: join(p.dir, 'runs'),
  })
  assert.equal(r.ok, true, JSON.stringify(r.diagnostics))
  writeFileSync(scripts, JSON.stringify({ 'main.ts#square#0': 'simp' }))
  const weakened = await verify({
    command: 'certify',
    project: p.project,
    files: [join(p.dir, 'main.ts')],
    proofFile: scripts,
    out: join(p.dir, 'runs'),
  })
  assert.equal(weakened.ok, false)
  assert.equal(weakened.coverage.unknown, 1)
  writeFileSync(scripts, JSON.stringify({ 'main.ts#square#1': 'rfl' }))
  await assert.rejects(
    verify({ command: 'certify', project: p.project, proofFile: scripts }),
    /does not match/,
  )
  writeFileSync(scripts, JSON.stringify({ 'main.ts#square#0': 'sorry' }))
  await assert.rejects(
    verify({ command: 'certify', project: p.project, proofFile: scripts }),
    /Expected Lean tactics/,
  )
  await assert.rejects(
    verify({ command: 'check', project: p.project, proofFile: scripts }),
    /requires certify/,
  )
})

test('a mutation of the printed function alone breaks its translation proof even for a trivial claim', async () => {
  const p = project({ 'main.ts': '/** @prove r => true */\nexport function add(x:bigint){ return x+1n }' })
  const r = await verify({ command: 'certify', project: p.project })
  assert.equal(r.ok, true, JSON.stringify(r.diagnostics))
  const src = readFileSync(r.proofs[0].leanFile!, 'utf8')
  const altered = src.replace('(x0 + (1 : Int))', '(x0 - (1 : Int))')
  assert.notEqual(src, altered)
  const file = join(p.dir, 'Altered.lean')
  writeFileSync(file, altered)
  const run = spawnSync(process.env.TS2LEAN_LEAN || 'lean', ['-DwarningAsError=true', file], {
    encoding: 'utf8',
  })
  assert.equal(run.status, 1)
  assert.match(run.stdout, /error: [^]*rfl/)
  assert.match(run.stdout, /f0_translation' depends on axioms: \[[^\]]*sorryAx/)
})

test('imported call domains are checked on reachable paths only and dependencies are rebuilt', async () => {
  const helper =
    '/** @requires x > 0n\n * @prove r => r === x + 1n */\nexport function inc(x:bigint){return x+1n}'
  const p = project({
    'lib.ts': helper,
    'main.ts': `import * as lib from './lib.js'
/** @prove r => r >= 0n */
export function guarded(x:bigint){ if(x<=0n)return 0n;return lib.inc(x) }
/** @prove r => true */
export function bad(x:bigint){ const ignored=lib.inc(x);return 0n }`,
  })
  const opts = { command: 'certify' as const, project: p.project, files: [join(p.dir, 'main.ts')] }
  const first = await verify(opts)
  assert.deepEqual(
    first.proofs.map((p) => p.status),
    ['verified', 'unknown'],
    JSON.stringify(first.diagnostics),
  )
  const fingerprint = first.proofs[0].certificate!.functions[0].sha256
  writeFileSync(join(p.dir, 'lib.ts'), helper.replace('return x+1n', 'return x-1n'))
  const second = await verify(opts)
  assert.equal(second.coverage.verified, 0)
  assert.notEqual(second.proofs[0].certificate!.functions[0].sha256, fingerprint)
  writeFileSync(join(p.dir, 'lib.ts'), helper.replace(' * @prove r => r === x + 1n ', ''))
  const missing = await verify(opts)
  assert.equal(missing.coverage.invalid, 2)
})

test('strict local evaluation, short circuit, conditional assignment and division safety', async () => {
  const p = project({
    'main.ts': `
/** @prove r => r === (b !== 0n && a / b > 0n) */
export function guard(a:bigint,b:bigint){return b!==0n && a/b>0n}
/** @prove r => r === (flag ? x*x : x+x) */
export function update(x:bigint,flag:boolean){let y=x;if(flag){y*=x;return y}else{y+=x;return y}}
/** @prove r => true */
export function unsafe(x:bigint){const unused=1n%x;return 1n}
/** @prove r => r === -1n */
export function negative(){return -5n % 2n}
/** @prove r => r === 0n && 1n / x === 1n / x */
export function badSpec(x:bigint){return 0n}
/** @requires x > 0n && x < 0n
 * @prove r => true */
export function empty(x:bigint){return x}
`,
  })
  const r = await verify({ command: 'certify', project: p.project })
  assert.deepEqual(
    r.proofs.map((p) => p.status),
    ['verified', 'verified', 'unknown', 'verified', 'unknown', 'unknown'],
    JSON.stringify(r.diagnostics),
  )
})
test('cyclic graphs, missing implementations and unmodeled inputs never fall back to check', async () => {
  const p = project({
    'main.ts': `
declare function external(x:bigint):bigint
/** @prove r => true */
export function recursive(x:bigint):bigint{return recursive(x)}
/** @prove r => true */
export function unsupported(x:number){return x}
/** @prove r => true */
export function missing(x:bigint){return external(x)}
`,
  })
  const r = await verify({ command: 'certify', project: p.project })
  assert.equal(r.coverage.unsupported, 3)
  assert.deepEqual(
    r.diagnostics.map((d) => d.code),
    ['CERTIFICATE_CYCLE', 'UNSUPPORTED_TYPE', 'CERTIFICATE_DEPENDENCY'],
  )
  assert.ok(r.proofs.every((p) => !p.certificate))
})
test('a three-level graph with a shared implementation-only helper and a reference in the contract', async () => {
  const p = project({
    'base.ts': 'export function mul(x:bigint,y:bigint){return x*y}',
    'lib.ts': `import {mul} from './base.js'
/** @prove r => r === x*x */
export function sq(x:bigint){return mul(x,x)}`,
    'main.ts': `import {sq} from './lib.js'
import {mul} from './base.js'
/** @prove r => r === 2n*(sq(a)+sq(b)) */
export function norm(a:bigint,b:bigint){return sq(a-b)+mul(a+b,a+b)}`,
  })
  const r = await verify({ command: 'certify', project: p.project, files: [join(p.dir, 'main.ts')] })
  assert.equal(r.ok, true, JSON.stringify(r.diagnostics))
  assert.deepEqual(r.proofs[0].dependencies, ['base.ts#mul', 'lib.ts#sq'])
  assert.equal(r.proofs[0].certificate!.functions[0].claims.length, 0)
})
