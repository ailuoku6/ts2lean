import { test } from 'node:test'
import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdtempSync, realpathSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join, resolve } from 'node:path'
import { render, type RenderJob } from '../dist/render.js'
import { version } from '../dist/version.js'

const root = resolve(import.meta.dirname, '..')
const current = process.platform + '-' + process.arch
const binary = resolve(root, 'native', current, process.platform === 'win32' ? 'ts2lean.exe' : 'ts2lean')
const run = (args: string[], input = '') =>
  spawnSync(binary, args, {
    encoding: 'utf8',
    input,
    env: { ...process.env, TS2LEAN_NODE: process.execPath },
    timeout: 30000,
  })

test('host scriptc executable forwards arguments and exit status', () => {
  const v = run(['--version'])
  assert.equal(v.status, 0, v.error?.message ?? v.stderr)
  assert.equal(v.stdout.trim(), version)
  const noLean = run(['doctor', '--json', '--lean', 'missing lean binary ts2lean'])
  assert.equal(noLean.status, 3, noLean.stderr + noLean.stdout)
  const report = JSON.parse(noLean.stdout)
  assert.equal(report.ok, false)
  assert.equal(report.typescript, '7.0.2')
  assert.equal(report.code, 'LEAN_UNAVAILABLE')
  const invalid = run(['check', '--timeout', '0', '--json'])
  assert.equal(invalid.status, 2)
  assert.equal(JSON.parse(invalid.stdout).diagnostics[0].code, 'CONFIG_ERROR')
})

test('CLI defaults to checking the current tsconfig project', () => {
  const project = mkdtempSync(join(tmpdir(), 'ts2lean-cli-default-'))
  try {
    writeFileSync(join(project, 'src.ts'), 'export const value: number = "wrong"\n')
    writeFileSync(
      join(project, 'tsconfig.json'),
      JSON.stringify({ compilerOptions: { strict: true, noEmit: true }, include: ['src.ts'] }),
    )
    const cli = spawnSync(process.execPath, [resolve(root, 'dist/cli.js'), '--json'], {
      cwd: project,
      encoding: 'utf8',
      env: process.env,
      timeout: 30000,
    })
    assert.equal(cli.status, 1, cli.error?.message ?? cli.stderr)
    const report = JSON.parse(cli.stdout)
    assert.equal(report.command, 'check')
    assert.equal(report.project, realpathSync(join(project, 'tsconfig.json')).replaceAll('\\', '/'))
    assert.ok(report.diagnostics.some((diagnostic: { code: string }) => diagnostic.code.startsWith('TS')))
  } finally {
    rmSync(project, { recursive: true, force: true })
  }
})

test('native Lean output agrees with TypeScript on proof, trace and witness expressions', () => {
  const job: RenderJob = {
    id: 2,
    count: 1,
    goals: [
      {
        suffix: 'goal0',
        formula: ['ite', ['not', ['false']], ['=', ['%', ['var', 0], ['int', '3']], ['int', '0']], ['true']],
      },
      {
        suffix: 'goal2',
        formula: [
          '<=',
          ['liveCount', [{ event: 'acquire', id: 1, source: { file: 'x', line: 1, column: 1 } }]],
          ['int', '2'],
        ],
      },
      {
        suffix: 'feasible',
        formula: ['>=', ['var', 0], ['int', '-123456789012345678901234567890']],
        row: ['42'],
      },
      {
        suffix: 'goal1',
        formula: ['released', [{ event: 'acquire', id: 1, source: { file: 'x', line: 1, column: 1 } }]],
      },
    ],
  }
  const r = run(['--internal-render'], JSON.stringify(job))
  assert.equal(r.status, 0, r.stderr)
  assert.equal(r.stdout.replaceAll('\r\n', '\n'), render(job))
  const bad = run(
    ['--internal-render'],
    JSON.stringify({ ...job, goals: [{ suffix: 'goal1', formula: ['int', 'not an integer'] }] }),
  )
  assert.notEqual(bad.status, 0)
  assert.equal(bad.stdout, '')
})
