// Local, unpublished package pair. Install both tarballs in one clean npm
// project and check the resolution from inside the installed SDK itself.
import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { createRequire } from 'node:module'
import { cpSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, writeFileSync } from 'node:fs'
import { join, resolve, delimiter } from 'node:path'
import { tmpdir } from 'node:os'
import { createHash } from 'node:crypto'

const root = resolve(import.meta.dirname, '..')
const sdk = resolve(process.argv[2] ?? join(root, '../TSNative'))
const dir = realpathSync(mkdtempSync(join(tmpdir(), 'ts2lean-pair-')))
const out = join(root, '.work/rules')
mkdirSync(out, { recursive: true })
const results = mkdtempSync(join(out, 'packages-'))
console.log(results)
const json = (p) => JSON.parse(readFileSync(p, 'utf8'))
const env = { ...process.env, PATH: [join(sdk, '.verification/lean/bin'), process.env.PATH].join(delimiter) }
delete env.NODE_PATH
delete env.NODE_OPTIONS
function run(cwd, cmd, args, status = 0) {
  const r = spawnSync(cmd, args, { cwd, encoding: 'utf8', env, timeout: 300000, maxBuffer: 32 * 1024 * 1024 })
  if (r.error) throw r.error
  assert.equal(r.status, status, (r.stdout + '\n' + r.stderr).slice(-4000))
  return r.stdout
}
const pack = (folder) => {
  const [pkg] = JSON.parse(run(folder, 'npm', ['pack', '--json', '--pack-destination', dir]))
  return pkg
}
const provider = pack(root),
  host = pack(sdk)
const archives = [host, provider].map((p) => join(dir, p.filename))
writeFileSync(join(dir, 'package.json'), JSON.stringify({ name: 'local-verification', private: true }))
run(dir, 'npm', ['install', '--ignore-scripts', '--no-audit', '--no-fund', '--prefer-offline', ...archives])
const installed = join(dir, 'node_modules/anseronui')
const manifest = join(installed, 'package.json')
const resolved = createRequire(manifest).resolve('ts2lean/package.json')
assert.equal(realpathSync(resolved), join(dir, 'node_modules/ts2lean/package.json'))
const lock = json(join(dir, 'package-lock.json')).packages
for (const pkg of [host, provider]) {
  const candidate = lock['node_modules/' + pkg.name]
  assert.equal(candidate.integrity, pkg.integrity)
  assert.match(candidate.resolved, /^file:/)
}
const cli = join(installed, json(manifest).bin.anseronui)
const app = join(dir, 'app')
run(dir, process.execPath, [cli, 'create', app])
const business = join(app, 'business')
cpSync(join(sdk, 'scripts/testing/fixtures/business'), business, { recursive: true })
const seen = new Set()
const summary = {
  work: dir,
  archives: [host, provider].map(({ name, version, integrity }) => ({ name, version, integrity })),
  cases: {},
}
function check(label, args, status = 0) {
  const report = JSON.parse(run(app, process.execPath, [cli, 'prove', ...args, '--json'], status))
  writeFileSync(join(results, label + '.json'), JSON.stringify(report, null, 2))
  assert.equal(report.ok, status === 0)
  assert(report.extensions?.length, label + ' did not run any extensions')
  for (const ext of report.extensions ?? []) {
    assert.equal(ext.backend, 'defineRules', ext.id)
    assert.equal(ext.providerVersion, provider.version)
    const base = resolve(app, ext.artifacts)
    const detail = json(join(base, 'report.json'))
    const data = readFileSync(join(base, 'rules.json'))
    if (ext.id === 'anseronui.interval') {
      assert.equal(detail.ok, status === 0)
      assert.equal(JSON.parse(data.toString()).id, ext.id)
      assert(detail.proofs.some((p) => p.symbolic?.extension === ext.id))
    } else {
      assert.equal(detail.extension, ext.id)
      assert.deepEqual(ext.rules, detail.rules)
      assert.equal(ext.theorems, detail.obligations.length)
      assert.equal(createHash('sha256').update(data).digest('hex'), detail.rules.sha256)
      assert.equal(detail.status, 'verified')
      assert.deepEqual(
        detail.rules.violations,
        report.proofs.filter((p) => p.witness).map((p) => p.theorem),
      )
      assert.equal(detail.rules.ok, detail.rules.violations.length === 0)
    }
    if (status === 0) seen.add(ext.id)
  }
  summary.cases[label] = {
    ok: report.ok,
    extensions: report.extensions,
    artifacts: resolve(app, report.artifacts),
    proofs: report.proofs.length,
  }
  console.log(label, report.proofs.length, report.ok ? 'verified' : 'rejected as expected')
  return report
}
const fw = check('framework', ['--framework'])
const baseline = json(join(root, 'formal/rules/tsnative-baseline.json'))
const ext = fw.extensions.find((x) => x.id === 'anseronui.framework')
const audit = json(resolve(app, ext.artifacts, 'report.json'))
assert.deepEqual(
  audit.obligations.map((o) => o.theorem),
  Object.values(baseline.groups).flat(),
)
assert.equal(fw.framework.nativeResources.contracts.length, 11)
const args = ['--file', 'business/orders.tsx']
const demo = check('application', args)
assert.equal(demo.proofs.filter((p) => p.kind === 'property' && p.status === 'verified').length, 14)
assert.deepEqual(
  demo.proofs.filter((p) => p.kind === 'tsx').map((p) => p.mode),
  ['default', 'plain', 'devtools', 'devtools-plain'],
)
for (const proof of demo.proofs.filter((p) => p.kind === 'property')) {
  assert.equal(proof.ts2lean.input, proof.history ? 'adapted' : 'source')
  assert.equal(
    proof.ts2lean.symbolic.extension,
    proof.name === 'invoice' ? 'anseronui.interval' : 'anseronui.application',
  )
  if (proof.history) assert(proof.ts2lean.theorems.some((name) => name.endsWith('_invariant')))
}
const bill = demo.proofs.find((p) => p.name === 'invoice')
assert(bill.ts2lean.theorems.includes('RuleCert.product_range'))
assert.equal(bill.ts2lean.status, 'verified')
const price = join(business, 'pricing.ts')
const pricing = readFileSync(price, 'utf8')
assert(pricing.includes('units * price'))
writeFileSync(price, pricing.replace('units * price', 'units * price + 1'))
const broken = check('interval-negative', args, 1)
const failure = broken.proofs.find((p) => p.name === 'invoice').ts2lean
assert.equal(failure.status, 'counterexample')
assert.equal(failure.violation, 'CONTRACT_FAILED')
assert.deepEqual(Object.values(failure.witness), Array(6).fill('100'))
assert(failure.theorems.some((t) => t.endsWith('_counterexample')))
writeFileSync(price, pricing)
assert.deepEqual(
  broken.proofs.filter((p) => p.status !== 'verified').map((p) => p.name),
  ['invoice'],
)
// Exercise the former compatibility cases together with a TSX lowering.
// A single wide declaration must never switch the whole file to another backend.
const wideFile = 'business/wide.tsx'
writeFileSync(
  join(app, wideFile),
  [
    "import { View } from '@anseronui/ui'",
    'export function Preview() { return <View /> }',
    '/** @length 33 @prove result === 33 */',
    'export function wide(xs: number[]) { return xs.length }',
    '/** @length 33 @prove result === 32 */',
    'export function badWide(xs: number[]) { return xs.length }',
    '/** @domain 0 10000 @prove result >= 0 && result <= 10000 */',
    'export async function value(p: Promise<number>) { try { return await p } catch { return 0 } }',
  ].join('\n'),
)
const wide = check('mixed-wide', ['--file', wideFile], 1)
const props = wide.proofs.filter((p) => p.kind === 'property')
assert.deepEqual(
  props.map((p) => p.ts2lean.status),
  ['verified', 'counterexample', 'verified'],
)
assert(
  props.every(
    (p) => p.ts2lean.symbolic.extension === 'anseronui.application' && p.ts2lean.input === 'source',
  ),
)
assert.equal(wide.proofs.filter((p) => p.kind === 'tsx' && p.status === 'verified').length, 4)
for (const [file, safe, bad, unsupported] of [
  ['resources', 6, 0, 0],
  ['ownership', 9, 0, 0],
  ['leaks', 0, 8, 1],
  ['ownership-leaks', 0, 8, 0],
]) {
  const r = check(file, ['--memory', '--strict', '--file', 'business/' + file + '.ts'], bad ? 1 : 0)
  const c = r.coverage.resources
  assert.deepEqual([c.verified, c.counterexamples, c.unsupported], [safe, bad, unsupported])
}
assert.deepEqual(
  [...seen].sort(),
  ['application', 'framework', 'interval', 'ownership'].map((x) => 'anseronui.' + x),
)
writeFileSync(join(results, 'summary.json'), JSON.stringify({ ...summary, passed: true }, null, 2) + '\n')
console.log('All four paths passed using the installed local archives.')
