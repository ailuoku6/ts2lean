#!/usr/bin/env node
import { spawnSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { existsSync } from 'node:fs'

const platform = process.platform + '-' + process.arch
const name = process.platform === 'win32' ? 'ts2lean.exe' : 'ts2lean'
const binary = fileURLToPath(new URL('../native/' + platform + '/' + name, import.meta.url))
if (Number(process.versions.node.split('.')[0]) < 24) {
  console.error('ts2lean requires Node.js >=24.')
  process.exit(3)
}
if (!existsSync(binary)) {
  console.error(
    'Missing ts2lean executable for ' +
      platform +
      '. Supported targets are macOS arm64/x64, Linux glibc arm64/x64, Windows x64.',
  )
  process.exit(3)
}
const result = spawnSync(binary, process.argv.slice(2), {
  stdio: 'inherit',
  env: { ...process.env, TS2LEAN_NODE: process.execPath },
})
if (result.error) {
  console.error('Cannot run ts2lean executable. ' + result.error.message)
  process.exit(3)
}
if (result.signal) process.kill(process.pid, result.signal)
else process.exit(result.status ?? 1)
