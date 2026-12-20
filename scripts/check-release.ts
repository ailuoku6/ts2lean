import { readFileSync } from 'node:fs'
import { createHash } from 'node:crypto'
import { join } from 'node:path'
import { sourceHash } from './source-hash.ts'
import { targets } from './targets.ts'

const root = join(import.meta.dirname, '..')
const pkg = JSON.parse(readFileSync(join(root, 'package.json'), 'utf8')) as {
  name: string
  version: string
  dependencies: { typescript: string }
}
const versionSource = readFileSync(join(root, 'src/version.ts'), 'utf8')
if (
  pkg.name !== 'ts2lean' ||
  !versionSource.includes("'" + pkg.version + "'") ||
  pkg.dependencies.typescript !== '7.0.2'
)
  throw Error('Package name or pinned version mismatch')
const requested = process.argv[2]
const selected = requested ? targets.filter((t) => t.id === requested) : targets
if (!selected.length) throw Error('Unsupported target ' + requested)
for (const t of selected) {
  const dir = join(root, 'native', t.id)
  const file = t.id.startsWith('win32') ? 'ts2lean.exe' : 'ts2lean'
  const bytes = readFileSync(join(dir, file))
  const m = JSON.parse(readFileSync(join(dir, 'manifest.json'), 'utf8')) as Record<string, unknown>
  if (
    m.schema !== 'ts2lean.native/1' ||
    m.version !== pkg.version ||
    m.scriptc !== '0.4.8' ||
    m.sourceSha256 !== sourceHash(root) ||
    m.target !== t.id ||
    m.triple !== t.triple ||
    m.file !== file ||
    m.size !== bytes.length ||
    m.sha256 !== createHash('sha256').update(bytes).digest('hex') ||
    m.mode !== 'native-renderer-node-frontend' ||
    m.node !== '>=24' ||
    m.format !== t.format ||
    m.architecture !== (t.id.endsWith('arm64') ? 'arm64' : 'x64')
  )
    throw Error('Invalid executable metadata ' + t.id)
  if (!bytes.subarray(0, t.magic.length / 2).equals(Buffer.from(t.magic, 'hex')))
    throw Error('Invalid executable format ' + t.id)
  if (
    t.format === 'elf' &&
    (bytes[4] !== 2 || bytes.readUInt16LE(18) !== (t.id.endsWith('arm64') ? 183 : 62))
  )
    throw Error('Invalid ELF architecture ' + t.id)
  if (t.format === 'macho' && bytes.readUInt32LE(4) !== (t.id.endsWith('arm64') ? 0x100000c : 0x1000007))
    throw Error('Invalid Mach-O architecture ' + t.id)
  if (t.format === 'pe') {
    const offset = bytes.readUInt32LE(0x3c)
    if (bytes.toString('ascii', offset, offset + 4) !== 'PE\0\0' || bytes.readUInt16LE(offset + 4) !== 0x8664)
      throw Error('Invalid PE architecture ' + t.id)
  }
  console.error(t.id + ' OK ' + bytes.length + ' bytes')
}
