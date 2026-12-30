import { spawnSync } from 'node:child_process'
import { readFileSync, mkdirSync, chmodSync, writeFileSync, renameSync } from 'node:fs'
import { resolve, join } from 'node:path'
import { createHash } from 'node:crypto'
import { sourceHash } from './source-hash.ts'
import { targets, pkg, scriptcVersion } from './targets.ts'

const root = resolve(import.meta.dirname, '..')
const requested = process.argv[2] ?? process.platform + '-' + process.arch
const selected = requested === 'all' ? targets : targets.filter((t) => t.id === requested)
if (!selected.length) throw Error('Unsupported target ' + requested)
const compiler = process.env.SCRIPTC_BIN ?? process.execPath
const launcher = process.env.SCRIPTC_BIN ? [] : [join(root, 'node_modules', 'scriptc', 'launcher.mjs')]
const compilerVersion = spawnSync(compiler, [...launcher, '--version'], { encoding: 'utf8' })
if (compilerVersion.status !== 0 || !compilerVersion.stdout.trim().split(/\s+/).includes(scriptcVersion)) {
  throw Error(
    'Expected scriptc ' +
      scriptcVersion +
      '. ' +
      (compilerVersion.error?.message ?? compilerVersion.stdout + compilerVersion.stderr),
  )
}
for (const target of selected) {
  const out = join(root, 'native', target.id)
  mkdirSync(out, { recursive: true })
  const file = target.id.startsWith('win32') ? 'ts2lean.exe' : 'ts2lean'
  const binary = join(out, file)
  const r = spawnSync(
    compiler,
    [...launcher, 'build', 'src/native.ts', '--node-islands=off', '--strip', '--no-keep-llvm', '-o', binary],
    {
      cwd: root,
      stdio: 'inherit',
      env: {
        ...process.env,
        SCRIPTC_TARGET: target.triple,
        ...(target.id === process.platform + '-' + process.arch ? {} : { SCRIPTC_CC: 'zigcc' }),
        ZIG_GLOBAL_CACHE_DIR: process.env.ZIG_GLOBAL_CACHE_DIR ?? join(root, '.work', 'zig'),
      },
    },
  )
  if (r.status !== 0) throw Error('scriptc failed for ' + target.id + ' ' + (r.error?.message ?? ''))
  chmodSync(binary, 0o755)
  const bytes = readFileSync(binary)
  if (!bytes.subarray(0, target.magic.length / 2).equals(Buffer.from(target.magic, 'hex'))) {
    throw Error('Incorrect executable format for ' + target.id)
  }
  // Commit metadata only after a successful compiler invocation and format check.
  const metadata = {
    schema: 'ts2lean.native/1',
    version: pkg.version,
    scriptc: scriptcVersion,
    sourceSha256: sourceHash(root),
    target: target.id,
    triple: target.triple,
    format: target.format,
    file,
    size: bytes.length,
    sha256: createHash('sha256').update(bytes).digest('hex'),
    architecture: target.id.endsWith('arm64') ? 'arm64' : 'x64',
    mode: 'native-renderer-node-frontend',
    node: '>=24',
  }
  writeFileSync(join(out, 'manifest.json.tmp'), JSON.stringify(metadata, null, 2) + '\n')
  renameSync(join(out, 'manifest.json.tmp'), join(out, 'manifest.json'))
}
