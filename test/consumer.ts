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
assert.ok(!files.some((f) => f.includes('.ts2lean/') || f.includes('node_modules/') || f.startsWith('test/')))
for (const target of ['darwin-arm64', 'darwin-x64', 'linux-arm64', 'linux-x64', 'win32-x64']) {
  const file = 'native/' + target + '/' + (target.startsWith('win32') ? 'ts2lean.exe' : 'ts2lean')
  assert.ok(files.includes(file), 'Missing native executable ' + target)
}
assert.ok(!files.some((f) => f.endsWith('.ll') || f.startsWith('src/') || f.startsWith('.work/')))
for (const f of [
  'dist/npm-cli.js',
  'dist/index.d.ts',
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
  "import {verify, type Report} from 'ts2lean'\nexport const check = (): Promise<Report> => verify()\n",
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
// CI publishes this exact archive only after the positive and negative proofs pass.
const candidateDir = process.env.TS2LEAN_CANDIDATE_DIR
if (candidateDir) {
  assert.equal(pkg.id, 'ts2lean@' + process.env.npm_package_version)
  assert.equal(pkg.filename, 'ts2lean-' + pkg.version + '.tgz')
  mkdirSync(candidateDir, { recursive: true })
  copyFileSync(join(root, pkg.filename), join(candidateDir, pkg.filename))
}
console.log('Consumer OK', pkg.id, doctor.typescript, root)
