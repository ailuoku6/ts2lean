import { parseArgs } from 'node:util'
import { resolve, join } from 'node:path'
import { readRules } from './rule-file.js'
import { mkdir, cp, readFile } from 'node:fs/promises'
import { fileURLToPath } from 'node:url'
import type { Options, SafetyCheck } from './public-types.js'
import { doctor, verify, version } from './index.js'

const help =
  'ts2lean ' +
  version +
  '\n' +
  [
    'ts2lean [--project tsconfig.json] [--file src/price.ts] [--json]   Check the current project',
    'ts2lean check [--project tsconfig.json] [--file src/price.ts] [--json]',
    'ts2lean check --rules symbolic.json    Select annotated declarations with local domains and lengths',
    'ts2lean certify [--file src/math.ts] [--proofs trusted.json] [--compose]   Check translations and contracts',
    'ts2lean certify --rules rules.json [--compose]   Check JSON or declarative .ts rule sets (repeatable)',
    'ts2lean certify [--induct transition=initializer] [--resource acquire=release]',
    'ts2lean safety [--check nullSafety,resourceLifecycle] [same options]',
    'ts2lean safety --check heapReachability --target-object input',
    'ts2lean safety --check capacity --max-live N [--resource acquire=release]',
    'ts2lean emit [same project options]   Generate business obligations only',
    'ts2lean doctor [--lean PATH] [--json]',
    'ts2lean skill [show|path|install] [--dir .agents/skills]',
    'Proof options: --certificate (check or emit), --unroll N (0..32), --induct transition=initializer (repeatable)',
    'Options: --file repeatable, --timeout MS, --out DIR, --lean PATH or TS2LEAN_LEAN',
    'Exit codes: 0 success, 1 incomplete verification, 2 usage/config, 3 unavailable Lean',
  ].join('\n')
if (Number(process.versions.node.split('.')[0]) < 24) {
  console.error('ts2lean requires Node.js >=24.')
  process.exit(3)
}
const args = process.argv.slice(2)
const json = args.includes('--json')
try {
  const {
    values: v,
    positionals: [command, action, ...extra],
  } = parseArgs({
    args,
    allowPositionals: true,
    options: {
      proofs: { type: 'string' },
      rules: { type: 'string', multiple: true },
      certificate: { type: 'boolean' },
      compose: { type: 'boolean' },
      project: { type: 'string', short: 'p' },
      file: { type: 'string', multiple: true },
      out: { type: 'string' },
      lean: { type: 'string' },
      timeout: { type: 'string' },
      unroll: { type: 'string' },
      induct: { type: 'string', multiple: true },
      check: { type: 'string' },
      'target-object': { type: 'string' },
      'max-live': { type: 'string' },
      resource: { type: 'string', multiple: true },
      dir: { type: 'string' },
      json: { type: 'boolean' },
      help: { type: 'boolean', short: 'h' },
      version: { type: 'boolean', short: 'v' },
    },
  })
  if (v.rules && command && command !== 'certify' && command !== 'check')
    throw Error('--rules requires certify or check')
  if (command === 'check' && v.rules && (v.rules.length !== 1 || !v.rules[0].endsWith('.json')))
    throw Error('check expects one symbolic JSON manifest')
  if (extra.length || (action && command !== 'skill')) throw Error('Unexpected positional arguments')
  if (v.version) console.log(version)
  else if (v.help || command === 'help') console.log(help)
  else if (command === 'skill') {
    const src = fileURLToPath(new URL('../skills/ts2lean/', import.meta.url))
    if (!action || action === 'show') console.log(await readFile(join(src, 'SKILL.md'), 'utf8'))
    else if (action === 'path') console.log(src)
    else if (action === 'install') {
      const dest = resolve(v.dir ?? '.agents/skills', 'ts2lean')
      await mkdir(resolve(dest, '..'), { recursive: true })
      await cp(src, dest, { recursive: true, force: false, errorOnExist: true })
      console.log('Installed ' + dest)
    } else throw Error('Unknown skill action')
  } else if (command === 'doctor') {
    const d = await doctor(v.lean)
    console.log(
      json
        ? JSON.stringify(d)
        : 'ts2lean ' + version + ' · TypeScript ' + d.typescript + '\n' + (d.ok ? d.version : d.message),
    )
    process.exitCode = d.ok ? 0 : 3
  } else {
    if (v.dir) throw Error('--dir is for skill install')
    if (v.unroll !== undefined && !/^(0|[1-9][0-9]?)$/.test(v.unroll)) throw Error('Unroll must be 0..32')
    const induction = v.induct?.map((pair) => pair.split('='))
    if (
      induction &&
      (induction.some((pair) => pair.length !== 2) ||
        new Set(induction.map((p) => p[0])).size !== induction.length)
    )
      throw Error('Use --induct transition=initializer once per transition')
    const resources = v.resource?.map((pair) => pair.split('='))
    if (
      resources &&
      (resources.some((p) => p.length !== 2) || new Set(resources.map((p) => p[0])).size !== resources.length)
    )
      throw Error('Use --resource acquire=release once per acquisition')
    if (v['max-live'] !== undefined && !/^(0|[1-9][0-9]*)$/.test(v['max-live']))
      throw Error('Use a nonnegative integer for --max-live')
    const r = await verify({
      certificate: v.certificate,
      targetObject: v['target-object'],
      maxLive: v['max-live'] === undefined ? undefined : Number(v['max-live']),
      resources: resources && Object.fromEntries(resources),
      unroll: v.unroll === undefined ? undefined : Number(v.unroll),
      induct: induction && Object.fromEntries(induction),
      rules: command === 'check' ? undefined : v.rules && (await Promise.all(v.rules.map(readRules))),
      symbolic: command === 'check' && v.rules ? JSON.parse(await readFile(v.rules[0], 'utf8')) : undefined,
      command: (command ?? (v.rules ? 'certify' : 'check')) as Options['command'],
      files: v.file,
      project: v.project,
      proofFile: v.proofs,
      compose: v.compose,
      out: v.out,
      lean: v.lean,
      checks: v.check?.split(',') as SafetyCheck[] | undefined,
      timeout: v.timeout === undefined ? undefined : Number(v.timeout),
    })
    if (json) console.log(JSON.stringify(r, null, 2))
    else {
      for (const p of r.proofs)
        console.log(p.status.padEnd(15), p.id, p.witness ? JSON.stringify(p.witness) : '')
      for (const d of r.diagnostics)
        console.error([d.file, d.line, d.column].filter(Boolean).join(':'), d.code, d.message)
      console.log(r.coverage.verified + '/' + r.coverage.selected + ' verified · ' + r.artifacts)
    }
    process.exitCode = r.exitCode
  }
} catch (error) {
  const e = error instanceof Error ? error : new Error(String(error))
  if (json)
    console.log(
      JSON.stringify({ ok: false, exitCode: 2, diagnostics: [{ code: 'CONFIG_ERROR', message: e.message }] }),
    )
  else console.error('ts2lean:', e.message)
  process.exitCode = 2
}
