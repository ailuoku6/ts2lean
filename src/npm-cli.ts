#!/usr/bin/env node
import { spawnSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { existsSync } from 'node:fs'

const platform = process.platform + '-' + process.arch
const name = process.platform === 'win32' ? 'ts2lean.exe' : 'ts2lean'
const binary = fileURLToPath(new URL('../native/' + platform + '/' + name, import.meta.url))
const jsCLI = fileURLToPath(new URL('./cli.js', import.meta.url))
if (Number(process.versions.node.split('.')[0]) < 24) {
  console.error('ts2lean requires Node.js >=24.')
  process.exit(3)
}

// Native builds are an optimization. Packages can be installed on platforms
// that do not have a published native target, so keep the JS CLI as a portable
// fallback. A native file can also be present but unusable on an unusual libc
// or operating system, in which case spawnSync reports the failure here.
const result = existsSync(binary)
  ? spawnSync(binary, process.argv.slice(2), {
      stdio: 'inherit',
      env: { ...process.env, TS2LEAN_NODE: process.execPath },
    })
  : spawnSync(process.execPath, [jsCLI, ...process.argv.slice(2)], {
      stdio: 'inherit',
      env: process.env,
    })
if (result.error && existsSync(binary)) {
  const fallback = spawnSync(process.execPath, [jsCLI, ...process.argv.slice(2)], {
    stdio: 'inherit',
    env: process.env,
  })
  if (fallback.error) {
    console.error('Cannot run ts2lean native or JS executable. ' + fallback.error.message)
    process.exit(3)
  }
  if (fallback.signal) process.kill(process.pid, fallback.signal)
  else process.exit(fallback.status ?? 1)
}
if (result.error) {
  console.error('Cannot run ts2lean JS executable. ' + result.error.message)
  process.exit(3)
}
if (result.signal) process.kill(process.pid, result.signal)
else process.exit(result.status ?? 1)
