import { renderIntervals } from './symbolic-rules.js'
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
  leanModule?: string
  issue?: Check
  diagnostic?: Diagnostic
}
import { execFile, execFileSync } from 'node:child_process'
import { promisify } from 'node:util'
import type { Deduction } from './deduction.js'
import { readFile, writeFile, rename } from 'node:fs/promises'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { finiteEvaluation } from './recursion.js'
import { reachability } from './induction.js'
import { emit } from './logic.js'

const run = promisify(execFile)
import { auditOutput } from './extension.js'
export { inspectLean, leanToolchain, auditOutput } from './extension.js'
export async function prove(
  ir: Model | Deduction,
  id: number,
  {
    lean,
    timeout,
    dir,
    emitOnly = false,
    interval,
  }: { lean: string; timeout: number; dir: string; emitOnly?: boolean; interval?: [number, number] },
): Promise<ProofResult> {
  let source: string
  let generated: Pick<ReturnType<typeof emit>, 'theorems' | 'expected'>
  if ('declarations' in ir) {
    const ns = 'ts2lean.F' + id
    const header =
      ir.core || ir.program
        ? await readFile(
            new URL(ir.program ? '../formal/Certificate.lean' : '../formal/Core.lean', import.meta.url),
            'utf8',
          )
        : 'import Std\nset_option autoImplicit false'
    // Scope the embedded core by target so two independently checked files
    // from this run can also be imported into a single downstream Lean proof.
    const begin = 'namespace ' + ns
    let prelude = ir.program ? header.replace('import Std', 'import Std\n' + begin) : header + '\n' + begin
    const ruleTheorems: string[] = []
    if (ir.program?.at(-1)?.policy) {
      for (const file of ['RuleKernel', 'RuleCertificate', 'ProductRange']) {
        const code = await readFile(new URL('../formal/' + file + '.lean', import.meta.url), 'utf8')
        const qual = file === 'RuleKernel' ? 'RuleKernel' : 'RuleCert'
        prelude += '\n' + code.replace(/^import Std\r?\n/, '')
        for (const m of code.matchAll(/^#print axioms (\w+)/gm))
          ruleTheorems.push(ns + '.' + qual + '.' + m[1])
      }
    }
    source = [prelude, 'set_option maxHeartbeats 600000', ...ir.declarations, 'end ' + ns].join('\n\n') + '\n'
    const theorems = ir.theoremNames.map((name) => ns + '.' + name)
    if (ir.program)
      theorems.unshift(
        ...[
          'square_nonneg',
          'compile_correct',
          'link',
          'sound',
          'iterate_correct',
          'replay_correct',
          'ownership_erasure',
        ].map((n) => ns + '.TsCert.' + n),
      )
    theorems.push(...ruleTheorems)
    if (ir.core)
      theorems.unshift('TsCore.sound', 'TsCore.deterministic', 'TsCore.allResults', 'TsCore.foldInvariant')
    generated = { theorems, expected: { status: 'verified' } }
  } else {
    const job = emit(ir, id, interval)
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
    if (interval) {
      const lemma = await readFile(new URL('../formal/ProductRange.lean', import.meta.url), 'utf8')
      source = renderIntervals(job.job, interval, lemma.replace(/^import Std\r?\n/, ''))
      generated.theorems.unshift('RuleCert.product_range')
    } else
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
      {
        schema:
          'declarations' in ir
            ? ir.program
              ? 'ts2lean.certificate-ir/1'
              : 'ts2lean.deduction/1'
            : 'ts2lean.ir/1',
        ...ir,
      },
      null,
      2,
    ) + '\n',
  )
  await writeFile(leanFile, source)
  if (emitOnly) return { status: 'emitted', leanFile, theorems: generated.theorems }
  try {
    const leanModule = 'program' in ir && ir.program ? join(dir, 'F' + id + '.olean') : undefined
    const args = leanModule ? ['--root=' + dir, '-o', leanModule + '.pending'] : []
    const { stdout, stderr } = await run(lean, ['-DwarningAsError=true', ...args, leanFile], {
      timeout,
      maxBuffer: 4 * 1024 * 1024,
      windowsHide: true,
    })
    await writeFile(log, stdout + stderr)
    const issue = auditOutput(stdout, generated.theorems)
    if (issue) return { status: 'unknown', leanFile, log, diagnostic: issue }
    if (leanModule) await rename(leanModule + '.pending', leanModule)
    return {
      ...generated.expected,
      theorems: generated.theorems,
      leanFile,
      log,
      ...(leanModule ? { leanModule } : {}),
    }
  } catch (error) {
    const e = error as ProcessError
    const output = (e.stdout ?? '') + (e.stderr ?? '') + '\n' + e.message
    await writeFile(log, output)
    const unavailable = ['ENOENT', 'EACCES'].includes(e.code ?? '')
    // Lean may insert a recovery declaration containing sorryAx after the
    // original error. Point to the first failed certificate obligation.
    const errors = 'program' in ir && ir.program ? output.match(/^.*?:\d+:\d+: error.*$/m) : null
    const code = unavailable
      ? 'LEAN_UNAVAILABLE'
      : e.killed
        ? 'LEAN_TIMEOUT'
        : /sorryAx/.test(output) && !errors
          ? 'FORBIDDEN_AXIOM'
          : 'LEAN_FAILED'
    const message = errors ? output.slice(errors.index, errors.index! + 2000) : output.slice(-8000)
    return {
      status: unavailable ? 'unavailable' : 'unknown',
      leanFile,
      log,
      diagnostic: { code, message },
    }
  }
}
