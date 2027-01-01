import { manifest, closure } from './proof/manifest.js'
import { requireCompilation, refineLoops } from './proof/compile.js'
import { validatePlan, type ProofPlan } from './proof/plan.js'
import { replay } from './proof/replay.js'
import { printGoals } from './proof/print-goals.js'
import { problem, propose, SolverError, type Proposal } from './proof/solver.js'
import type { Model, Check } from './core/formula.js'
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
  reused?: string
  log?: string
  theorems?: string[]
  witness?: Record<string, string | boolean>
  leanModule?: string
  issue?: Check
  diagnostic?: Diagnostic
}
import { execFile, execFileSync } from 'node:child_process'
import { promisify } from 'node:util'
import type { Deduction } from './proof/output.js'
import { readFile, writeFile, rename } from 'node:fs/promises'
import { join, dirname } from 'node:path'
import { fileURLToPath } from 'node:url'
import { finiteEvaluation } from './proof/recursion.js'
import { reachability } from './proof/induction.js'
import { emit } from './proof/bundle.js'
import { sha256 } from './core/digest.js'

// Disk files are not a trust anchor. Keep only successful kernel receipts
// from this process. Re-render and compare all audit inputs before reuse.
const receipts = new Map<string, { leanFile: string; log: string; outputDigest: string }>()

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
    cache,
    plan,
  }: {
    lean: string
    timeout: number
    dir: string
    emitOnly?: boolean
    interval?: [number, number]
    plan: ProofPlan
    cache?: { key: string; parent: string }
  },
): Promise<ProofResult> {
  validatePlan(plan)
  requireCompilation(plan, ir)
  const scalar = 'declarations' in ir ? ir.primary : ir
  let solution: Proposal | undefined
  if (!emitOnly && scalar && !('declarations' in scalar)) {
    const started = Date.now()
    try {
      if (scalar.recurrences.length) ir = await refineLoops(plan, ir, lean, timeout)
      solution = await propose(
        'declarations' in ir ? scalar : ir,
        lean,
        Math.max(1, timeout - (Date.now() - started)),
        interval,
      )
    } catch (e) {
      if (!(e instanceof SolverError)) throw e
      return {
        status: e.code === 'LEAN_UNAVAILABLE' ? 'unavailable' : 'unknown',
        leanFile: join(dir, 'F' + id + '.lean'),
        diagnostic: { code: e.code, message: e.message },
      }
    }
    timeout = Math.max(1, timeout - (Date.now() - started))
    requireCompilation(plan, ir)
    await writeFile(
      join(dir, 'F' + id + '.solver.json'),
      JSON.stringify(
        { schema: 'ts2lean.solve/1', coreDigest: plan.checked.coreDigest, ...solution },
        null,
        2,
      ) + '\n',
    )
  }
  const rendered = await renderProof(ir, id, dir, interval, solution)
  if ('failure' in rendered) return rendered.failure
  const { source, generated } = rendered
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
  const { bundle, visible } = manifest(
    ir,
    id,
    source,
    generated.theorems,
    generated.expected.status,
    plan,
    interval,
    solution,
    emitOnly,
  )
  if (visible && generated.expected.witness) {
    const witness = generated.expected.witness
    generated.expected.witness = Object.fromEntries(
      ir.vars.flatMap((v, i) => (visible.has(i) ? [[v.name, witness[v.name]]] : [])),
    )
  }
  await writeFile(join(dir, 'F' + id + '.bundle.json'), JSON.stringify(bundle, null, 2) + '\n')
  async function receipt(output: string, evidence: 'cached' | 'fresh') {
    closure(bundle, generated.theorems)
    const checked = generated.theorems.map((theorem) => {
      const line = output.split(/\r?\n/).find((s) => s.startsWith("'" + theorem + "' "))!
      const axioms =
        line
          .match(/depends on axioms: \[([^\]]*)\]/)?.[1]
          .split(',')
          .map((s) => s.trim()) ?? []
      return { theorem, axioms }
    })
    await writeFile(
      join(dir, 'F' + id + '.audit.json'),
      JSON.stringify(
        { evidence, sourceDigest: bundle.sourceDigest, outputDigest: sha256(output), checked },
        null,
        2,
      ) + '\n',
    )
  }
  const cacheKey =
    cache && !emitOnly && !('program' in ir && ir.program)
      ? sha256(JSON.stringify([cache, lean, source, generated.theorems]))
      : undefined
  const cached = cacheKey && receipts.get(cacheKey)
  if (cached) {
    try {
      const [old, output] = await Promise.all([
        readFile(cached.leanFile, 'utf8'),
        readFile(cached.log, 'utf8'),
      ])
      if (
        old === source &&
        sha256(output) === cached.outputDigest &&
        !auditOutput(output, generated.theorems)
      ) {
        await receipt(output, 'cached')
        return {
          ...generated.expected,
          theorems: generated.theorems,
          leanFile: cached.leanFile,
          log: cached.log,
          reused: dirname(cached.log),
        }
      }
    } catch {
      /* missing or changed evidence must be rebuilt */
    }
  }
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
    if ((await readFile(leanFile, 'utf8')) !== source)
      return {
        status: 'unknown',
        leanFile,
        log,
        diagnostic: { code: 'STALE_PROOF', message: 'Lean source changed during checking' },
      }
    const issue = auditOutput(stdout + stderr, generated.theorems)
    if (issue) return { status: 'unknown', leanFile, log, diagnostic: issue }
    await receipt(stdout + stderr, 'fresh')
    if (cacheKey && generated.expected.status !== 'unknown') {
      if (receipts.size >= 1024) receipts.delete(receipts.keys().next().value!)
      receipts.set(cacheKey, { leanFile, log, outputDigest: sha256(stdout + stderr) })
    }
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
    let message = errors ? output.slice(errors.index, errors.index! + 2000) : output.slice(-8000)
    if (!unavailable && !e.killed && !('declarations' in ir)) {
      const first = output.match(/^.*?:(\d+):\d+: error.*$/m)
      if (first) {
        const line = Number(first[1])
        const name = source
          .split('\n')
          .slice(0, line)
          .reverse()
          .find((s) => s.startsWith('theorem '))
          ?.split(' ')[1]
        const detail = name?.endsWith('_empty')
          ? 'Search found no feasible witness and Lean could not prove the input domain empty.'
          : 'Lean could not establish ' + (name ?? 'the requested theorem') + '.'
        message = detail + '\n' + output.slice(first.index, first.index! + 4000)
      }
    }
    return {
      status: unavailable ? 'unavailable' : 'unknown',
      leanFile,
      log,
      diagnostic: { code, message },
    }
  }
}

async function library(name: 'Tactics' | 'ProductRange') {
  return (
    (await readFile(new URL('../formal/' + name + '.lean', import.meta.url), 'utf8')).replace(
      /^import Std\r?\n/,
      '',
    ) + '\n'
  )
}

async function offlineLibrary() {
  const code = await readFile(new URL('../formal/Solver.lean', import.meta.url), 'utf8')
  const helpers = await readFile(new URL('../formal/Offline.lean.inc', import.meta.url), 'utf8')
  const body = code.match(/^namespace TsSolver[\s\S]*?^end TsSolver/m)?.[0]
  if (!body) throw Error('Missing Lean solver definitions')
  return body + '\n' + helpers
}

async function renderProof(
  ir: Model | Deduction,
  id: number,
  dir: string,
  interval?: [number, number],
  solution?: Proposal,
): Promise<
  | { failure: ProofResult }
  | { source: string; generated: Pick<ReturnType<typeof emit>, 'theorems' | 'expected'> }
> {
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
    const seeds = (proof: Deduction) => proof.declarations.some((d) => d.includes('ts_feasible'))
    if (seeds(ir)) {
      const shared = ir.primary && 'declarations' in ir.primary && seeds(ir.primary)
      prelude += '\n' + (shared ? 'open scoped TsSearch' : await library('Tactics'))
    }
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
    const job = emit(ir, id, solution)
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
    const product = !solution || interval || solution.hints.length
    if (product || ir.induction) {
      let header = product ? await library('ProductRange') : ''
      if (!solution) header += (await library('Tactics')) + (await offlineLibrary())
      source = printGoals(
        job.job,
        solution?.hints ?? [],
        header,
        solution ? undefined : problem({ ...ir, goals: [] }, interval),
        !solution && ir.recurrences.length > 0,
        ir.induction?.steps,
      )
      if (product) generated.theorems.unshift('RuleCert.product_box', 'RuleCert.product_range')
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
          failure: {
            status: ['ENOENT', 'EACCES'].includes(e.code ?? '') ? 'unavailable' : 'unknown',
            leanFile: join(dir, 'F' + id + '.lean'),
            diagnostic: { code: 'NATIVE_RENDER_FAILED', message: e.message },
          },
        }
      }
    if (!source.length) throw Error('Native Lean renderer returned no output')
    if (ir.evidence?.length) {
      const library = await readFile(new URL('../formal/Text.lean', import.meta.url), 'utf8')
      source += '\n' + library.replace(/^import Std\r?\n/, '') + '\n'
      for (const [i, e] of ir.evidence.entries()) {
        const name = 'ts2lean.F' + id + '_recompute' + i
        source += replay(e, name)
        generated.theorems.push(name)
      }
    }
    if (solution && ir.recurrences.length) source += '\n' + (await library('Tactics'))
    for (const [i, r] of ir.recurrences.entries()) {
      const result = finiteEvaluation(r, 'ts2lean.F' + id + '_tail' + i, !solution)
      source += result.source
      generated.theorems.push(...result.theorems)
    }
    if (ir.induction && generated.expected.status === 'verified') {
      const result = reachability(ir, id)
      source += result.source
      generated.theorems.push(result.theorem)
    }
  }
  if ('declarations' in ir && ir.primary) {
    const primary = await renderProof(ir.primary, id, dir, interval, solution)
    if ('failure' in primary) return primary
    source = primary.source + '\n' + source.replace(/^import Std\r?\n/, '')
    generated.theorems.unshift(...primary.generated.theorems)
    generated.expected = primary.generated.expected
  }
  return { source, generated }
}
