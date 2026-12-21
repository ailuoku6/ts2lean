import type { Model, Check } from './types.js'
import type { Status, Diagnostic } from './public-types.js'
interface ProcessError extends Error {
  code?: string
  stdout?: string
  stderr?: string
  killed?: boolean
}
interface ProofResult {
  status: Status
  leanFile: string
  log?: string
  theorems?: string[]
  witness?: Record<string, string | boolean>
  issue?: Check
  diagnostic?: Diagnostic
}
import { execFile, execFileSync } from 'node:child_process'
import { promisify } from 'node:util'
import type { Deduction } from './deduction.js'
import { readFile, writeFile } from 'node:fs/promises'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { finiteEvaluation } from './recursion.js'
import { reachability } from './induction.js'
import { emit } from './logic.js'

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
  for (const name of theorems) {
    // #print axioms is emitted after every generated declaration.
    const line = stdout.split(/\r?\n/).find((line) => line.startsWith("'" + name + "' "))
    if (!line) return { code: 'LEAN_OUTPUT', message: 'Missing kernel axiom report for ' + name }
    if (line.endsWith('does not depend on any axioms')) continue
    const m = line.match(/depends on axioms: \[([^\]]*)\]$/)
    if (!m) return { code: 'LEAN_OUTPUT', message: 'Unrecognized axiom report for ' + name }
    const bad = m[1]
      .split(',')
      .map((x) => x.trim())
      .filter((x) => !['propext', 'Quot.sound', 'Classical.choice'].includes(x))
    if (bad.length) return { code: 'FORBIDDEN_AXIOM', message: 'Disallowed axioms ' + bad.join(', ') }
  }
  return null
}
export async function prove(
  ir: Model | Deduction,
  id: number,
  {
    lean,
    timeout,
    dir,
    emitOnly = false,
  }: { lean: string; timeout: number; dir: string; emitOnly?: boolean },
): Promise<ProofResult> {
  let source: string
  let generated: Pick<ReturnType<typeof emit>, 'theorems' | 'expected'>
  if ('declarations' in ir) {
    const ns = 'ts2lean.F' + id
    const header = ir.core
      ? await readFile(new URL('../formal/Core.lean', import.meta.url), 'utf8')
      : 'import Std\nset_option autoImplicit false'
    source =
      [header, 'namespace ' + ns, 'set_option maxHeartbeats 600000', ...ir.declarations, 'end ' + ns].join(
        '\n\n',
      ) + '\n'
    const theorems = ir.theoremNames.map((name) => ns + '.' + name)
    if (ir.core)
      theorems.unshift('TsCore.sound', 'TsCore.deterministic', 'TsCore.allResults', 'TsCore.foldInvariant')
    generated = { theorems, expected: { status: 'verified' } }
  } else {
    const job = emit(ir, id)
    generated = job
    const binary = fileURLToPath(
      new URL(
        '../native/' +
          process.platform +
          '-' +
          process.arch +
          '/' +
          (process.platform === 'win32' ? 'ts2lean.exe' : 'ts2lean'),
        import.meta.url,
      ),
    )
    try {
      source = execFileSync(binary, ['--internal-render'], {
        input: JSON.stringify(job.job),
        encoding: 'utf8',
        windowsHide: true,
        timeout: 30000,
        maxBuffer: 16 * 1024 * 1024,
      })
    } catch (error) {
      const e = error as ProcessError
      return {
        status: ['ENOENT', 'EACCES'].includes(e.code ?? '') ? 'unavailable' : 'unknown',
        leanFile: join(dir, 'F' + id + '.lean'),
        diagnostic: { code: 'NATIVE_RENDER_FAILED', message: e.message },
      }
    }
    if (!source.length) throw Error('Native Lean renderer returned no output')
    for (const [i, r] of ir.recurrences.entries()) {
      const result = finiteEvaluation(r, 'ts2lean.F' + id + '_tail' + i)
      source += result.source
      generated.theorems.push(...result.theorems)
    }
    if (ir.induction && generated.expected.status === 'verified') {
      const result = reachability(ir, id)
      source += result.source
      generated.theorems.push(result.theorem)
    }
  }
  const leanFile = join(dir, 'F' + id + '.lean'),
    log = join(dir, 'F' + id + '.log')
  await writeFile(
    join(dir, 'F' + id + '.ir.json'),
    JSON.stringify(
      { schema: 'declarations' in ir ? 'ts2lean.deduction/1' : 'ts2lean.ir/1', ...ir },
      null,
      2,
    ) + '\n',
  )
  await writeFile(leanFile, source)
  if (emitOnly) return { status: 'emitted', leanFile, theorems: generated.theorems }
  try {
    const { stdout, stderr } = await run(lean, ['-DwarningAsError=true', leanFile], {
      timeout,
      maxBuffer: 4 * 1024 * 1024,
      windowsHide: true,
    })
    await writeFile(log, stdout + stderr)
    const issue = auditOutput(stdout, generated.theorems)
    if (issue) return { status: 'unknown', leanFile, log, diagnostic: issue }
    return { ...generated.expected, theorems: generated.theorems, leanFile, log }
  } catch (error) {
    const e = error as ProcessError
    const output = (e.stdout ?? '') + (e.stderr ?? '') + '\n' + e.message
    await writeFile(log, output)
    const unavailable = ['ENOENT', 'EACCES'].includes(e.code ?? '')
    const code = unavailable
      ? 'LEAN_UNAVAILABLE'
      : e.killed
        ? 'LEAN_TIMEOUT'
        : /sorryAx/.test(output)
          ? 'FORBIDDEN_AXIOM'
          : 'LEAN_FAILED'
    return {
      status: unavailable ? 'unavailable' : 'unknown',
      leanFile,
      log,
      diagnostic: { code, message: output.slice(-8000) },
    }
  }
}
