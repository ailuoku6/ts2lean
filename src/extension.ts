// ts2lean extension API v1 (MIT). Keep the runner independent of domain-specific compilers.
import { execFile } from 'node:child_process'
import { mkdir, mkdtemp, writeFile } from 'node:fs/promises'
import { join, resolve } from 'node:path'
import { promisify } from 'node:util'
import type { Diagnostic, Source } from './public-types.js'

export interface ExtensionUnit {
  /** Trusted Lean declarations. The host owns imports, kernel checks and the audit. */
  source: string
  obligations: readonly { theorem: string; origin?: Source }[]
  model: readonly string[]
}
export interface ProofExtension<Input> {
  apiVersion: 1
  id: string
  generate(input: Input): ExtensionUnit | Promise<ExtensionUnit>
}
export interface ExtensionOptions {
  command?: 'check' | 'emit'
  out?: string
  lean?: string
  timeout?: number
}
export interface ExtensionReport {
  schema: 'ts2lean.extension/1'
  extension: string
  toolchain: string
  status: 'verified' | 'unknown' | 'emitted' | 'unavailable'
  artifacts: string
  leanFile: string
  log?: string
  model: ExtensionUnit['model']
  obligations: ExtensionUnit['obligations']
  diagnostic?: Diagnostic
}

interface ProcessError extends Error {
  code?: string
  stdout?: string
  stderr?: string
  killed?: boolean
}
const run = promisify(execFile)
export const leanToolchain = 'leanprover/lean4:v4.33.1'
export async function inspectLean(bin = 'lean') {
  try {
    const { stdout } = await run(bin, ['--version'], { timeout: 15000, maxBuffer: 1024 * 1024 })
    const version = stdout.trim()
    if (!/^Lean \(version 4\.33\.1(?:,|\s)/.test(version))
      return {
        ok: false,
        code: 'LEAN_VERSION',
        message: 'Expected ' + leanToolchain + ', received ' + version,
        version,
      }
    return { ok: true, version }
  } catch (error) {
    const e = error as ProcessError
    return {
      ok: false,
      code: 'LEAN_UNAVAILABLE',
      message:
        e.code === 'ENOENT'
          ? 'Lean executable not found. Install ' + leanToolchain + ' or set TS2LEAN_LEAN.'
          : e.message,
    }
  }
}
export function auditOutput(stdout: string, theorems: string[]): Diagnostic | null {
  if (/(?:^|\n).*(?:error:|warning:)/.test(stdout))
    return { code: 'LEAN_FAILED', message: 'Lean reported errors or warnings' }
  const lines = stdout.split(/\r?\n/)
  for (const name of theorems) {
    // #print axioms is emitted after every generated declaration.
    const prefix = "'" + name + "' "
    const matches = lines.filter((line) => line.startsWith(prefix))
    if (matches.length !== 1)
      return { code: 'LEAN_OUTPUT', message: 'Expected one kernel axiom report for ' + name }
    const line = matches[0].slice(prefix.length)
    if (line === 'does not depend on any axioms') continue
    const m = line.match(/^depends on axioms: \[([^\]]*)\]$/)
    if (!m) return { code: 'LEAN_OUTPUT', message: 'Unrecognized axiom report for ' + name }
    const bad = m[1]
      .split(',')
      .map((x) => x.trim())
      .filter((x) => !['propext', 'Quot.sound', 'Classical.choice'].includes(x))
    if (bad.length) return { code: 'FORBIDDEN_AXIOM', message: 'Disallowed axioms ' + bad.join(', ') }
  }
  return null
}

// The generator is trusted executable code, never auto-loaded from project input.
// Reject common mistakes here. Lean checks locality, declaration kind and dependencies.
function renderUnit(unit: ExtensionUnit) {
  if (!Array.isArray(unit.obligations) || !unit.obligations.length) throw Error('Empty extension proof')
  if (
    !Array.isArray(unit.model) ||
    !unit.model.length ||
    unit.model.some((x) => typeof x !== 'string' || !x.trim())
  )
    throw Error('Describe the extension model and assumptions')
  const names = Array.from(unit.obligations, (o) => o.theorem)
  if (
    new Set(names).size !== names.length ||
    names.some(
      (n) => typeof n !== 'string' || !/^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/.test(n),
    )
  )
    throw Error('Expected unique, qualified Lean theorem names')
  if (
    typeof unit.source !== 'string' ||
    !unit.source.trim() ||
    /\b(?:sorry|admit|unsafe|native_decide|axiom|run_cmd|run_tac)\b|^\s*(?:#|import\b|prelude\b)/m.test(
      unit.source,
    )
  )
    throw Error('Expected Lean declarations without imports, directives or proof escapes')
  const check = [
    'open Lean Elab Command in',
    'run_cmd do',
    '  let env ← getEnv',
    '  for name in [' + names.map((n) => '`' + n).join(', ') + '] do',
    '    unless (env.getModuleIdxFor? name).isNone && ((env.find? name).any (fun c => c matches .thmInfo _)) do',
    '      throwError "expected local theorem {name}"',
  ]
  return {
    names,
    source: [
      'import Std',
      'import Lean.Elab.Command',
      unit.source,
      ...check,
      ...names.map((n) => '#print axioms ' + n),
      '',
    ].join('\n'),
  }
}

/** Explicit opt-in for trusted domain compilers. Generation errors reject the call.
 * Only a successful Lean invocation and complete axiom audit can produce verified. */
export async function verifyExtension<Input>(
  extension: ProofExtension<Input>,
  input: Input,
  options: ExtensionOptions = {},
): Promise<ExtensionReport> {
  const { command = 'check', timeout = 120000, lean = process.env.TS2LEAN_LEAN || 'lean' } = options
  if (
    extension.apiVersion !== 1 ||
    typeof extension.id !== 'string' ||
    !/^[a-zA-Z][\w.-]*$/.test(extension.id)
  )
    throw Error('Invalid extension id or API version')
  if (command !== 'check' && command !== 'emit') throw Error('Expected check or emit')
  if (!Number.isInteger(timeout) || timeout < 1 || timeout > 600000)
    throw Error('Timeout must be 1..600000 ms')
  const unit = structuredClone(await extension.generate(input))
  const { names, source } = renderUnit(unit)
  const out = resolve(options.out ?? '.ts2lean/extensions')
  await mkdir(out, { recursive: true })
  const artifacts = await mkdtemp(join(out, 'run-'))
  const leanFile = join(artifacts, 'Extension.lean')
  await writeFile(leanFile, source)
  const report: ExtensionReport = {
    schema: 'ts2lean.extension/1',
    extension: extension.id,
    toolchain: leanToolchain,
    status: 'unknown',
    artifacts,
    leanFile,
    model: unit.model,
    obligations: unit.obligations,
  }
  async function finish(status: ExtensionReport['status'], diagnostic?: Diagnostic) {
    report.status = status
    if (diagnostic) report.diagnostic = diagnostic
    await writeFile(join(artifacts, 'report.json'), JSON.stringify(report, null, 2) + '\n')
    return report
  }
  if (command === 'emit') return finish('emitted')
  const tool = await inspectLean(lean)
  if (!tool.ok) return finish('unavailable', { code: tool.code!, message: tool.message! })
  const log = (report.log = join(artifacts, 'lean.log'))
  let output: string
  try {
    const { stdout, stderr } = await run(lean, ['-DwarningAsError=true', leanFile], {
      timeout,
      maxBuffer: 16 * 1024 * 1024,
      windowsHide: true,
    })
    output = stdout + stderr
  } catch (error) {
    const e = error as ProcessError
    const detail = [e.stdout, e.stderr, e.message].filter(Boolean).join('\n')
    await writeFile(log, detail)
    const unavailable = e.code === 'ENOENT' || e.code === 'EACCES'
    return finish(unavailable ? 'unavailable' : 'unknown', {
      code: unavailable ? 'LEAN_UNAVAILABLE' : e.killed ? 'LEAN_TIMEOUT' : 'LEAN_FAILED',
      message: detail.slice(-2000),
    })
  }
  await writeFile(log, output)
  const issue = auditOutput(output, names)
  return issue ? finish('unknown', issue) : finish('verified')
}
