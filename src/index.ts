export { verifyExtension } from './extension.js'
export type { ExtensionUnit, ExtensionReport, ExtensionOptions, ProofExtension } from './extension.js'
import type { Options, Proof, Report } from './public-types.js'
import type { Kind, Model } from './types.js'
export type * from './public-types.js'
import { version as typescript } from 'typescript'
import path from 'node:path'
import { mkdir, mkdtemp, writeFile } from 'node:fs/promises'
import { at, withProject, Failure } from './project.js'
import { deduce, type Deduction } from './deduction.js'
import { compile } from './compiler.js'
import { inspectLean, leanToolchain, prove } from './lean.js'

import { version } from './version.js'
export { version }
const tools = { version, typescript, lean: leanToolchain }
export const doctor = async (lean = process.env.TS2LEAN_LEAN || 'lean') => ({
  ...tools,
  ts2leanVersion: version,
  ...(await inspectLean(lean)),
})
export async function verify(options: Options = {}): Promise<Report> {
  const command = options.command ?? 'check'
  const lean = options.lean ?? (process.env.TS2LEAN_LEAN || 'lean')
  if (
    options.unroll !== undefined &&
    (!Number.isInteger(options.unroll) || options.unroll < 0 || options.unroll > 32)
  )
    throw Error('Unroll must be 0..32')
  if (
    options.induct &&
    (command === 'safety' ||
      Object.entries(options.induct).some(
        ([name, init]) =>
          typeof init !== 'string' || ![name, init].every((x) => /^[a-zA-Z_$][\w$]*$/.test(x)),
      ))
  )
    throw Error('Use named transition and initializer functions with check or emit')
  const timeout = options.timeout ?? 120000
  if (!Number.isInteger(timeout) || timeout < 1 || timeout > 600000)
    throw Error('Timeout must be 1..600000 ms')
  if (!['check', 'safety', 'emit'].includes(command)) throw Error('Unknown verification command')
  if (command !== 'safety' && options.checks) throw Error('--check is only valid with safety')
  const kinds: Kind[] =
    command === 'safety'
      ? [...new Set(options.checks ?? (['nullSafety', 'resourceLifecycle'] as const))]
      : ['business']
  if (
    kinds.includes('capacity')
      ? !Number.isSafeInteger(options.maxLive) || options.maxLive! < 0
      : options.maxLive !== undefined
  )
    throw Error('Select capacity with a nonnegative --max-live')
  if (
    kinds.includes('heapReachability')
      ? !options.targetObject || !/^[a-zA-Z_$][\w$]*$/.test(options.targetObject)
      : options.targetObject !== undefined
  )
    throw Error('Select heapReachability with --target-object parameter')
  if (options.resources) {
    const names = Object.entries(options.resources).flat()
    if (
      command !== 'safety' ||
      new Set(names).size !== names.length ||
      names.some(
        (x) =>
          typeof x !== 'string' ||
          !/^[a-zA-Z_$][\w$]*$/.test(x) ||
          ['setInterval', 'clearInterval', 'setTimeout', 'clearTimeout'].includes(x),
      )
    )
      throw Error('Select distinct external acquisition and release functions with safety')
  }
  if (
    !kinds.length ||
    kinds.some(
      (x) =>
        !['business', 'nullSafety', 'resourceLifecycle', 'capacity', 'heapReachability'].includes(x) ||
        (command === 'safety' && x === 'business'),
    )
  )
    throw Error('Supported safety checks are nullSafety, resourceLifecycle, capacity and heapReachability')
  const tasks: { ir: Model | Deduction; p: Proof; id: number }[] = [],
    proofs: Proof[] = []
  const report: Report = {
    schema: 'ts2lean.report/1',
    tool: tools,
    command,
    proofs,
    diagnostics: [],
    project: '',
    compilerOptions: { strictNullChecks: true, skipLibCheck: false },
    artifacts: '',
    ok: false,
    exitCode: 1,
    coverage: {
      selected: 0,
      verified: 0,
      counterexample: 0,
      unknown: 0,
      vacuous: 0,
      invalid: 0,
      unsupported: 0,
      unavailable: 0,
      emitted: 0,
    },
  }
  withProject(
    { ...options, command },
    ({ targets, checker, diagnostics, config, compilerOptions, lemmas }) => {
      report.project = config
      report.compilerOptions = {
        strictNullChecks: compilerOptions.strictNullChecks ?? compilerOptions.strict ?? true,
        skipLibCheck: !!compilerOptions.skipLibCheck,
      }
      report.diagnostics.push(...diagnostics)
      for (const t of targets)
        for (const kind of kinds) {
          const p: Proof = {
            status: 'unknown',
            id:
              path.relative(path.dirname(config), t.source.file).replaceAll('\\', '/') +
              '#' +
              t.name +
              ':' +
              kind,
            kind,
            source: t.source,
            assumptions: t.tags.filter((t) => t.tag === 'requires').map((t) => t.text),
            claims: kind === 'business' ? t.tags.filter((t) => t.tag === 'prove').map((t) => t.text) : [kind],
          }
          if (kind === 'business') {
            const contracts = t.tags
              .filter((t) =>
                ['assert', 'pure', 'modifies', 'invariant', 'decreases', 'lemma'].includes(t.tag),
              )
              .map((t) => ({ tag: t.tag, text: t.text, source: at(t.node) }))
            if (contracts.length) p.contracts = contracts
          }
          proofs.push(p)
          if (diagnostics.length) {
            p.status = 'invalid'
            continue
          }
          try {
            const ir =
              (kind === 'business' ? deduce(t, checker, lemmas) : undefined) ??
              compile(t, checker, kind, options.unroll, options, compilerOptions)
            p.model = [...new Set(ir.models)]
            p.inputs = ir.vars
            if ('dependencies' in ir) p.dependencies = ir.dependencies
            if ('induction' in ir && ir.induction)
              p.induction = {
                initial: t.tags.find((tag) => tag.tag === 'initial')!.text,
                invariants: p.assumptions,
              }
            tasks.push({ ir, p, id: proofs.length - 1 })
          } catch (e) {
            if (!(e instanceof Failure)) throw e
            p.status =
              e.code === 'INVALID_CONTRACT'
                ? 'invalid'
                : e.code === 'EXPANSION_LIMIT'
                  ? 'unknown'
                  : 'unsupported'
            report.diagnostics.push({
              proofId: p.id,
              code: e.code,
              message: e.message,
              ...(t.errorAt ?? e.source),
            })
          }
        }
    },
  )
  if (!proofs.length && !report.diagnostics.length)
    report.diagnostics.push({ code: 'EMPTY_PROOF', message: 'No verification targets selected' })
  const parent = path.resolve(options.out ?? path.join(path.dirname(report.project), '.ts2lean', 'runs'))
  await mkdir(parent, { recursive: true })
  const dir = await mkdtemp(path.join(parent, 'run-'))
  report.artifacts = dir
  const emitOnly = command === 'emit'
  const tool = tasks.length && !emitOnly ? await inspectLean(lean) : null
  if (tool && !tool.ok) {
    for (const { p } of tasks) p.status = 'unavailable'
    report.diagnostics.push({ code: tool.code!, message: tool.message! })
  } else {
    // A per-target Lean process isolates failures and timeouts. Cap parallelism.
    const pending = [...tasks]
    async function worker() {
      while (pending.length) {
        const { ir, p, id } = pending.shift()!
        const { issue, diagnostic, ...result } = await prove(ir, id, { dir, lean, timeout, emitOnly })
        Object.assign(p, result)
        if (issue) {
          p.violation = { code: issue.code, source: issue.source, events: issue.events, exit: issue.exit }
          p.diagnostic = {
            code: issue.code,
            ...issue.source,
            message:
              issue.code === 'UNROLL_LIMIT'
                ? 'Lean checked a path reaching the unfolding limit. Increase --unroll or use an inductive proof.'
                : 'Lean checked a witness violating ' + issue.code,
          }
        } else if (diagnostic) p.diagnostic = { ...p.source, ...diagnostic }
        else if (p.status === 'vacuous')
          p.diagnostic = {
            ...p.source,
            code: 'VACUOUS_PRECONDITION',
            message: 'No input satisfies the precondition',
          }
      }
    }
    await Promise.all([worker(), worker()])
    for (const p of proofs) if (p.diagnostic) report.diagnostics.push({ proofId: p.id, ...p.diagnostic })
  }
  report.coverage.selected = proofs.length
  for (const key of [
    'verified',
    'counterexample',
    'unknown',
    'vacuous',
    'invalid',
    'unsupported',
    'unavailable',
    'emitted',
  ] as const)
    report.coverage[key] = proofs.filter((p) => p.status === key).length
  report.ok =
    !report.diagnostics.length &&
    proofs.length > 0 &&
    proofs.every((p) => p.status === (emitOnly ? 'emitted' : 'verified'))
  report.exitCode = report.ok ? 0 : report.coverage.unavailable ? 3 : 1
  await writeFile(path.join(dir, 'report.json'), JSON.stringify(report, null, 2) + '\n')
  return report
}
