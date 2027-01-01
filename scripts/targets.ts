import compiler from '../compiler/package.json' with { type: 'json' }
import pkg from '../package.json' with { type: 'json' }

export const scriptcVersion = pkg.devDependencies.scriptc
export { pkg }

export const targets = [
  { id: 'darwin-arm64', triple: 'aarch64-macos', format: 'macho', magic: 'cffaedfe' },
  { id: 'darwin-x64', triple: 'x86_64-macos', format: 'macho', magic: 'cffaedfe' },
  { id: 'linux-arm64', triple: 'aarch64-linux-gnu.2.34', format: 'elf', magic: '7f454c46' },
  { id: 'linux-x64', triple: 'x86_64-linux-gnu.2.34', format: 'elf', magic: '7f454c46' },
  { id: 'win32-x64', triple: 'x86_64-windows-gnu', format: 'pe', magic: '4d5a' },
] as const

// Keep the frontend, native compiler and all cross-target runtime packs in sync.
if (!/^\d+\.\d+\.\d+$/.test(scriptcVersion) || pkg.dependencies['@scriptc/compiler'] !== scriptcVersion)
  throw Error('Pin scriptc and @scriptc/compiler to the same exact version')
for (const name of ['@scriptc/compiler', 'typescript'] as const)
  if (compiler.peerDependencies[name] !== pkg.dependencies[name])
    throw Error('Compiler dependency mismatch ' + name)
if (pkg.dependencies['@ts2lean/compiler'] !== compiler.version)
  throw Error('Compiler package version mismatch')
const deps: Record<string, string> = pkg.devDependencies
for (const { id } of targets) {
  const suffix = id.startsWith('linux-') ? '-gnu' : id.startsWith('win32-') ? '-msvc' : ''
  const runtime = '@scriptc/runtime-' + id + suffix
  if (deps[runtime] !== scriptcVersion) throw Error('Expected ' + runtime + '@' + scriptcVersion)
}
