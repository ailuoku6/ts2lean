import { execFileSync } from 'node:child_process'
import { copyFileSync, mkdirSync, mkdtempSync, writeFileSync } from 'node:fs'
import { join, resolve } from 'node:path'
import { targets, pkg } from './targets.ts'

// Compile the public Core entry and its transitive closure into a clean staging
// directory. No workspace dependencies or pre-existing JS go into this package.
const root = join(import.meta.dirname, '..')
const dest = resolve(process.argv[2] ?? root)
const npm = process.env.npm_execpath
if (!npm) throw Error('Use npm run pack:core')
mkdirSync(join(root, '.work'), { recursive: true })
mkdirSync(dest, { recursive: true })
const stage = mkdtempSync(join(root, '.work', 'core-'))
execFileSync(
  process.execPath,
  [
    join(root, 'node_modules/typescript/bin/tsc'),
    '-p',
    'tsconfig.core.json',
    '--outDir',
    join(stage, 'dist'),
  ],
  { cwd: root, stdio: 'inherit' },
)
const { version, engines, license, type } = pkg
writeFileSync(
  join(stage, 'package.json'),
  JSON.stringify(
    {
      name: 'ts2lean-core',
      version,
      engines,
      license,
      type,
      description: 'Verify structured Core programs with Lean 4',
      exports: { '.': pkg.exports['./core'] },
    },
    null,
    2,
  ) + '\n',
)
function copy(file: string) {
  const path = join(stage, file)
  mkdirSync(join(path, '..'), { recursive: true })
  copyFileSync(join(root, file), path)
}
for (const name of [
  'Core',
  'Text',
  'Certificate',
  'RuleKernel',
  'RuleCertificate',
  'ProductRange',
  'Solver',
  'Tactics',
])
  copy('formal/' + name + '.lean')
copy('formal/Offline.lean.inc')
copy('formal/lean-toolchain')
copy('THIRD_PARTY_NOTICES.txt')
for (const { id } of targets) {
  copy('native/' + id + '/' + (id.startsWith('win32') ? 'ts2lean.exe' : 'ts2lean'))
  copy('native/' + id + '/manifest.json')
}
copyFileSync(join(root, 'docs/core-api.md'), join(stage, 'README.md'))
execFileSync(
  process.execPath,
  [npm, 'pack', '--ignore-scripts', '--loglevel=error', '--pack-destination', dest],
  { cwd: stage, stdio: 'inherit' },
)
