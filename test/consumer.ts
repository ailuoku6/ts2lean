import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { copyFileSync, mkdirSync, mkdtempSync, writeFileSync, readFileSync, existsSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'

const root = mkdtempSync(join(tmpdir(), 'ts2lean-consumer-'))
const npmCLI = process.env.npm_execpath
assert.ok(npmCLI, 'Run this test with npm run test:package')
const run = (file: string, args: string[], cwd = root) =>
  execFileSync(file, args, {
    cwd,
    env: {
      ...process.env,
      npm_config_dry_run: 'false',
      npm_config_cache: process.env.npm_config_cache ?? join(root, '.npm-cache'),
    },
    encoding: 'utf8',
    timeout: 120000,
    stdio: 'pipe',
  })
const [pkg] = JSON.parse(
  run(process.execPath, [npmCLI, 'pack', '--json', '--pack-destination', root], process.cwd()),
)
const files = (pkg.files as { path: string }[]).map((f) => f.path)
assert.ok(
  !files.some(
    (f) =>
      f.includes('.ts2lean/') ||
      (f.includes('node_modules/') && !f.startsWith('node_modules/@ts2lean/compiler/')) ||
      f.startsWith('test/'),
  ),
)
assert.ok(!files.some((f) => f.startsWith('dist/legacy/')), 'Unexpected retired backend in package')
assert.ok(!files.some((f) => /^dist\/(?:lowering\/|(?:frontend|project|types)\.)/.test(f)))
assert.ok(!files.some((f) => f.startsWith('compiler/')))
assert.ok(!files.some((f) => /^dist\/proof\/(search|affine|constraints|symbolic-rules)\./.test(f)))
assert.deepEqual(pkg.bundled, ['@ts2lean/compiler'])
for (const target of ['darwin-arm64', 'darwin-x64', 'linux-arm64', 'linux-x64', 'win32-x64']) {
  const file = 'native/' + target + '/' + (target.startsWith('win32') ? 'ts2lean.exe' : 'ts2lean')
  assert.ok(files.includes(file), 'Missing native executable ' + target)
}
assert.ok(!files.some((f) => f.endsWith('.ll') || f.startsWith('src/') || f.startsWith('.work/')))
for (const f of [
  'dist/npm-cli.js',
  'dist/index.d.ts',
  'dist/core-api.js',
  'node_modules/@ts2lean/compiler/package.json',
  'node_modules/@ts2lean/compiler/dist/compiler/cli.js',
  'node_modules/@ts2lean/compiler/dist/compiler/index.js',
  'dist/extension.js',
  'dist/extension.d.ts',
  'formal/Core.lean',
  'formal/Text.lean',
  'docs/core-ir.md',
  'dist/proof/manifest.js',
  'dist/proof/recurrence.js',
  'node_modules/@ts2lean/compiler/dist/compiler/objects.js',
  'node_modules/@ts2lean/compiler/dist/compiler/compiler.js',
  'node_modules/@ts2lean/compiler/dist/compiler/scriptc.js',
  'node_modules/@ts2lean/compiler/dist/compiler/scriptc-ir.js',
  'node_modules/@ts2lean/compiler/dist/compiler/layout.js',
  'node_modules/@ts2lean/compiler/dist/compiler/control.js',
  'node_modules/@ts2lean/compiler/dist/compiler/semantics.js',
  'node_modules/@ts2lean/compiler/dist/compiler/inputs.js',
  'node_modules/@ts2lean/compiler/dist/compiler/contracts.js',
  'dist/core/validate.js',
  'formal/Certificate.lean',
  'formal/RuleKernel.lean',
  'formal/RuleCertificate.lean',
  'formal/Lifetimes.lean',
  'formal/ProductRange.lean',
  'formal/Solver.lean',
  'formal/Tactics.lean',
  'formal/Offline.lean.inc',
  'dist/proof/solver.js',
  'docs/rules.md',
  'examples/rules/policy.ts',
  'examples/rules/rules.json',
  'docs/certificates.md',
  'examples/certify/main.ts',
  'examples/certify/Combined.lean',
  'examples/certify/proofs.json',
  'examples/structural.ts',
  'skills/ts2lean/SKILL.md',
  'skills/ts2lean/references/language-support.md',
  'README.md',
])
  assert.ok(files.includes(f), 'Missing ' + f)
writeFileSync(join(root, 'package.json'), JSON.stringify({ name: 'consumer', private: true, type: 'module' }))
run(process.execPath, [
  npmCLI,
  'install',
  '--no-audit',
  '--no-fund',
  '--ignore-scripts',
  '--prefer-offline',
  join(root, pkg.filename),
])
const cli = join(root, 'node_modules', '.bin', process.platform === 'win32' ? 'ts2lean.cmd' : 'ts2lean')
assert.ok(existsSync(cli), 'npm command shim was not installed')
const invoke = (...args: string[]) =>
  process.platform === 'win32'
    ? run(process.execPath, [join(root, 'node_modules/ts2lean/dist/npm-cli.js'), ...args])
    : run(cli, args)
const doctor = JSON.parse(invoke('doctor', '--json'))
assert.equal(doctor.typescript, '7.0.2')
assert.ok(doctor.ok)
run(process.execPath, [
  '--input-type=module',
  '-e',
  `
  import * as sdk from 'ts2lean'
  import {verifyCore} from 'ts2lean/core'
  import assert from 'node:assert/strict'
  assert.equal(typeof verifyCore,'function')
  assert.deepEqual(Object.keys(sdk).sort(), [
    'all', 'any', 'certificateFeatures', 'contract', 'defineRules', 'doctor', 'equivalent',
    'eventProperty', 'exists', 'forall', 'loweringUnit', 'machine', 'pageInvariant', 'productBound',
    'readRules', 'ref', 'resourcePair', 'stateHook', 'verify', 'verifyLowering', 'verifyModelRules',
    'version', 'when'
  ])
  const rules = sdk.defineRules({apiVersion:1, mode:'model', id:'sample',
    rules:[{kind:'capacity', id:'bounded', limit:10, guarded:true}]})
  const report = await sdk.verifyModelRules(rules)
  if (!report.rules?.ok) throw Error(JSON.stringify(report))

`,
])
invoke('skill', 'install')
const skill = join(root, '.agents/skills/ts2lean')
assert.ok(existsSync(join(skill, 'references/language-support.md')))
assert.throws(() => invoke('skill', 'install'))
const example = readFileSync(join(root, 'node_modules/ts2lean/examples/inventory.ts'), 'utf8')
writeFileSync(join(root, 'inventory.ts'), example)
writeFileSync(
  join(root, 'tsconfig.json'),
  JSON.stringify({
    compilerOptions: { target: 'es2022', strict: true, types: [], module: 'nodenext', noEmit: true },
  }),
)
writeFileSync(
  join(root, 'api.ts'),
  `import {defineRules, verify, verifyModelRules, type Report, type SymbolicRules, type ModelRules} from 'ts2lean'
const symbolic: SymbolicRules = defineRules({
  mode: 'symbolic', apiVersion: 1, id: 'app',
  rules: [{ id: 'invoice', file: 'app.ts', name: 'invoice', syntax: 'expression' }]
})
const model: ModelRules = defineRules({
  mode: 'model', apiVersion: 1, id: 'sdk',
  rules: [{ id: 'cache', kind: 'capacity', limit: 5, guarded: true }]
})
export const check = (): Promise<Report> => verify({ symbolic })
export const checkModel = () => verifyModelRules(model)
`,
)
run(process.execPath, ['node_modules/typescript/bin/tsc', '-p', 'tsconfig.json'])
const r = JSON.parse(invoke('--json'))
assert.equal(r.coverage.verified, 2)
assert.equal(r.ok, true)
assert.equal(
  run(process.execPath, [
    '--input-type=module',
    '-e',
    "import {version} from 'ts2lean';console.log(version)",
  ]).trim(),
  pkg.version,
)
writeFileSync(
  join(root, 'inventory.ts'),
  example.replace('return stock - requested', 'return stock + requested'),
)
assert.throws(
  () => invoke('check', '--json'),
  (e: unknown) => {
    const error = e as { stdout: string; status: number }
    const failed = JSON.parse(error.stdout)
    return (
      error.status === 1 &&
      failed.coverage.counterexample === 1 &&
      failed.proofs[0].violation.code === 'CONTRACT_FAILED'
    )
  },
)
// Exercise the public CLI from the packed archive, including both generated
// induction relations. Keep the example isolated from the consumer fixture.
const demo = 'node_modules/ts2lean/examples/'
// Project selection excludes files under node_modules, so run the installed
// example in the consuming project's own source tree.
copyFileSync(join(root, demo, 'contracts.ts'), join(root, 'contracts.ts'))
const contracts = JSON.parse(invoke('--file', 'contracts.ts', '--induct', 'credit=openAccount', '--json'))
assert.equal(contracts.coverage.verified, 3)
assert.ok(contracts.proofs.every((p: { coreDigest?: string }) => /^[a-f0-9]{64}$/.test(p.coreDigest ?? '')))
assert.ok(
  contracts.proofs.some((p: { theorems: string[] }) => p.theorems.some((t) => t.endsWith('_invariant'))),
)
assert.ok(contracts.proofs.some((p: { theorems: string[] }) => p.theorems.some((t) => t.endsWith('_tail0'))))
for (const file of ['operations.ts', 'ownership.ts']) copyFileSync(join(root, demo, file), join(root, file))
assert.equal(JSON.parse(invoke('--file', 'operations.ts', '--json')).coverage.verified, 3)
const ownership = JSON.parse(
  invoke(
    'safety',
    '--file',
    'ownership.ts',
    '--check',
    'resourceLifecycle,heapReachability,capacity',
    '--target-object',
    'item',
    '--max-live',
    '1',
    '--json',
  ),
)
assert.equal(ownership.coverage.verified, 3)
assert.throws(
  () => invoke('safety', '--file', 'ownership.ts', '--check', 'capacity', '--max-live', '0', '--json'),
  (e: unknown) => {
    const error = e as { status: number; stdout: string }
    return error.status === 1 && JSON.parse(error.stdout).proofs[0].violation.code === 'CAPACITY_EXCEEDED'
  },
)
copyFileSync(join(root, demo, 'structural.ts'), join(root, 'structural.ts'))
const structural = JSON.parse(invoke('--file', 'structural.ts', '--json'))
assert.equal(structural.coverage.verified, 15)
assert.ok(structural.proofs.some((p: { theorems: string[] }) => p.theorems.includes('TsCore.sound')))
// Check the installed package also rejects the wrong filter, a bad ranking
// function and a write outside the permitted frame.
writeFileSync(
  join(root, 'mutations.ts'),
  `
/** @prove r=>forall(r,x=>x>0n) */
export function filter(xs:bigint[]){return xs.filter(x=>x<0n)}
/** @requires n>=0n
 * @prove r=>r===0n */
export function count(n:bigint){
 let i=n
 /** @invariant i>=0n
  * @decreases i */
 while(i>0n){i++}
 return i
}
/** @pure
 * @prove r=>true */
export function write(a:{v:bigint}){a.v++;return a.v}
`,
)
assert.throws(
  () => invoke('--file', 'mutations.ts', '--json'),
  (e: unknown) => {
    const error = e as { status: number; stdout: string }
    const result = JSON.parse(error.stdout)
    assert.equal(error.status, 1)
    assert.deepEqual(
      result.proofs.map((p: { status: string }) => p.status),
      ['unknown', 'unknown', 'counterexample'],
    )
    assert.equal(result.proofs[2].violation.code, 'FRAME_VIOLATION')
    return true
  },
)
// Exercise the installed CLI, the packaged Lean core and the math proof script.
mkdirSync(join(root, 'certify'))
for (const name of ['algebra.ts', 'distance.ts', 'division.ts', 'main.ts', 'proofs.json']) {
  copyFileSync(join(root, demo, 'certify', name), join(root, 'certify', name))
}
copyFileSync(join(root, 'tsconfig.json'), join(root, 'certify', 'tsconfig.json'))
const certified = JSON.parse(
  invoke('certify', '--project', 'certify/tsconfig.json', '--proofs', 'certify/proofs.json', '--json'),
)
assert.equal(certified.coverage.verified, 6)
assert.ok(
  certified.proofs.every((p: { certificate: { kernelChecked: boolean } }) => p.certificate.kernelChecked),
)
const combined = execFileSync(
  process.env.TS2LEAN_LEAN || 'lean',
  ['-DwarningAsError=true', join(root, demo, 'certify/Combined.lean')],
  { cwd: root, encoding: 'utf8', timeout: 30000, env: { ...process.env, LEAN_PATH: certified.artifacts } },
)
assert.match(combined, /'diagonal' depends on axioms/)
assert.doesNotMatch(combined, /sorryAx/)
const rulesDir = join(root, demo, 'rules')
const rules = JSON.parse(
  invoke(
    'certify',
    '--project',
    join(rulesDir, 'tsconfig.json'),
    '--rules',
    join(rulesDir, 'policy.ts'),
    '--compose',
    '--out',
    join(root, 'rule-proofs'),
    '--json',
  ),
)
assert.equal(rules.coverage.verified, 3)
assert.ok(rules.proofs.every((p: { rule: { theorem: string } }) => p.rule.theorem.endsWith('_checked')))
// Also install the separate verifier into an empty consumer with no compiler,
// project or npm runtime dependencies. Check a serialized custom rule there.
const isolated = mkdtempSync(join(tmpdir(), 'ts2lean-core-consumer-'))
writeFileSync(join(isolated, 'package.json'), JSON.stringify({ private: true, type: 'module' }))
run(process.execPath, [npmCLI, 'run', 'pack:core', '--', isolated], process.cwd())
run(
  process.execPath,
  [
    npmCLI,
    'install',
    '--ignore-scripts',
    '--offline',
    '--no-fund',
    '--no-audit',
    join(isolated, 'ts2lean-core-' + pkg.version + '.tgz'),
  ],
  isolated,
)
const lock = JSON.parse(readFileSync(join(isolated, 'package-lock.json'), 'utf8'))
assert.deepEqual(Object.keys(lock.packages).sort(), ['', 'node_modules/ts2lean-core'])
run(
  process.execPath,
  [
    '--input-type=module',
    '-e',
    `
import { verifyCore } from 'ts2lean-core'
import { readFileSync } from 'node:fs'
import assert from 'node:assert/strict'
const saved=JSON.parse(readFileSync(process.argv[1],'utf8'))
const result=await verifyCore(saved.checked.unit,{certificate:true})
assert.equal(result.status,'verified')
assert.equal(result.coreDigest,saved.checked.coreDigest)
assert.ok(result.theorems.some(t=>t.endsWith('_checked')))
`,
    join(rules.artifacts, 'F0.core.json'),
  ],
  isolated,
)
// CI publishes this exact archive only after the positive and negative proofs pass.
const candidateDir = process.env.TS2LEAN_CANDIDATE_DIR
if (candidateDir) {
  assert.equal(pkg.id, 'ts2lean@' + process.env.npm_package_version)
  assert.equal(pkg.filename, 'ts2lean-' + pkg.version + '.tgz')
  mkdirSync(candidateDir, { recursive: true })
  copyFileSync(join(root, pkg.filename), join(candidateDir, pkg.filename))
}
console.log('Consumer OK', pkg.id, doctor.typescript, root)
