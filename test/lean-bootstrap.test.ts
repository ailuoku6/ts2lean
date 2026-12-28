import assert from 'node:assert/strict'
import { test } from 'node:test'
import { elanToolchainPath, platformKey } from '../dist/lean-bootstrap.js'

test('Lean bootstrap selects pinned official archives for supported platforms', () => {
  assert.equal(platformKey('darwin', 'arm64'), 'darwin-arm64')
  assert.equal(platformKey('darwin', 'x64'), 'darwin-x64')
  assert.equal(platformKey('linux', 'arm64'), 'linux-arm64')
  assert.equal(platformKey('linux', 'x64'), 'linux-x64')
  assert.equal(platformKey('win32', 'x64'), 'win32-x64')
  assert.throws(() => platformKey('win32', 'arm64'), /not available/)
  assert.equal(
    elanToolchainPath('darwin', '/users/example'),
    '/users/example/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean',
  )
  assert.equal(
    elanToolchainPath('win32', 'C:\\Users\\example'),
    'C:\\Users\\example\\.elan\\toolchains\\leanprover--lean4---v4.33.1\\bin\\lean.exe',
  )
})

test('Lean bootstrap reuses the pinned elan toolchain before downloading', async (context) => {
  if (process.platform === 'win32')
    return context.skip('A shell-based fake executable is not available on Windows')
  const { mkdtemp, mkdir, rm, writeFile, chmod } = await import('node:fs/promises')
  const { tmpdir } = await import('node:os')
  const { join } = await import('node:path')
  const { resolveLeanToolchain } = await import('../dist/lean-bootstrap.js')
  const home = await mkdtemp(join(tmpdir(), 'ts2lean-elan-bootstrap-'))
  const previousElanHome = process.env.ELAN_HOME
  const previousCache = process.env.TS2LEAN_LEAN_CACHE
  const previousPath = process.env.PATH
  try {
    const bin = elanToolchainPath(process.platform, home)
    await mkdir(join(home, '.elan', 'toolchains', 'leanprover--lean4---v4.33.1', 'bin'), {
      recursive: true,
    })
    await writeFile(bin, '#!/bin/sh\nprintf "Lean (version 4.33.1, elan smoke test)\\n"\n')
    await chmod(bin, 0o755)
    process.env.ELAN_HOME = join(home, '.elan')
    process.env.TS2LEAN_LEAN_CACHE = join(home, 'empty-cache')
    process.env.PATH = '/usr/bin:/bin'
    assert.equal(await resolveLeanToolchain(), bin)
  } finally {
    if (previousElanHome === undefined) delete process.env.ELAN_HOME
    else process.env.ELAN_HOME = previousElanHome
    if (previousCache === undefined) delete process.env.TS2LEAN_LEAN_CACHE
    else process.env.TS2LEAN_LEAN_CACHE = previousCache
    if (previousPath === undefined) delete process.env.PATH
    else process.env.PATH = previousPath
    await rm(home, { recursive: true, force: true })
  }
})
