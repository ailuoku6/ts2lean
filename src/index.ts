import { InvalidCore, ExpansionLimit } from './core/validate.js'
export {
  verifyModelRules,
  type ModelRules,
  type ModelRule,
  type LifetimeEvent,
  type TrustedLibrary,
} from './model-rules.js'
export type { SymbolicRule, SymbolicRules } from './symbolic-types.js'
import { symbolicRules } from './symbolic-types.js'
export * from './rules.js'
export { readRules } from './rule-file.js'
import { defineRules, type RuleSet } from './rules.js'
export type { ExtensionReport, ExtensionOptions } from './extension.js'
import type { Options, Proof, Report } from './public-types.js'
export type * from './public-types.js'
import path from 'node:path'
import { readFile, mkdir, mkdtemp, writeFile } from 'node:fs/promises'
import { compose } from './composition.js'
import { sha256 } from './core/digest.js'
import type { Certified } from './proof/output.js'
import { inspectLean, leanToolchain, prove } from './lean.js'
import { resolveLeanToolchain } from './lean-bootstrap.js'

import { version, typescript } from './version.js'
import { compileProject } from './provider.js'
import { protocol, type Kind } from './protocol/request.js'
import { prepare, ProofFailure } from './prepare.js'
import type { ProofIR } from './proof/output.js'
export { version }
const tools = { version, typescript, lean: leanToolchain }
export const doctor = async (lean?: string) => {
  try {
    const executable = lean ?? process.env.TS2LEAN_LEAN ?? (await resolveLeanToolchain())
    return { ...tools, ts2leanVersion: version, ...(await inspectLean(executable)) }
  } catch (error) {
    return {
      ...tools,
      ts2leanVersion: version,
      ok: false,
      code: 'LEAN_DOWNLOAD_FAILED',
      message: 'Could not install Lean ' + leanToolchain + '. ' + (error as Error).message,
    }
  }
}
export async function verify(options: Options = {}): Promise<Report> {
  const command = options.command ?? (options.rules !== undefined ? 'certify' : 'check')
  if (options.symbolic !== undefined) {
    if (command !== 'check' || options.rules || options.induct || options.unroll !== undefined)
      throw Error('Use symbolic rules with check and declaration-local bounds')
    options = { ...options, symbolic: symbolicRules(options.symbolic) }
  }
  if (options.certificate && (command === 'safety' || options.symbolic || options.unroll !== undefined))
    throw Error('Translation requires unbounded business contracts without symbolic rules')
  const sets: RuleSet[] = []
  if (options.rules !== undefined) {
    if (command !== 'certify') throw Error('Use rules with certify')
    if (options.proofFile || options.induct)
      throw Error('Use declarative rules separately from proof scripts and --induct')
    const input: readonly RuleSet[] = Array.isArray(options.rules)
      ? options.rules
      : [options.rules as RuleSet]
    if (!input.length) throw Error('Empty rule set list')
    for (const raw of input) {
      if (raw && 'mode' in raw) throw Error('Use verify({symbolic}) or verifyModelRules for this mode')
      const set = defineRules(raw)
      if (sets.some((x) => x.id === set.id)) throw Error('Duplicate rule set ' + set.id)
      sets.push(set)
    }
  }
  let lean = options.lean ?? process.env.TS2LEAN_LEAN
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
  if (!['check', 'safety', 'emit', 'certify'].includes(command)) throw Error('Unknown verification command')
  if (command !== 'safety' && options.checks) throw Error('--check is only valid with safety')
  if (options.compose && command !== 'certify') throw Error('Use --compose with certify')
  const scripts = new Map<string, string>()
  if (command === 'certify' && options.unroll !== undefined) throw Error('certify does not use --unroll')
  if (options.proofFile !== undefined) {
    if (command !== 'certify') throw Error('--proofs requires certify')
    const file = JSON.parse(await readFile(options.proofFile, 'utf8'))
    if (!file || typeof file !== 'object' || Array.isArray(file)) throw Error('Expected a proof script map')
    for (const [key, code] of Object.entries(file)) {
      if (
        typeof code !== 'string' ||
        !code.trim() ||
        /\b(?:axiom|sorry|admit|unsafe|native_decide|run_cmd|run_tac|import|theorem|def)\b|^\s*#/m.test(code)
      )
        throw Error('Expected Lean tactics for ' + key)
      scripts.set(key, code)
    }
  }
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
      (command !== 'safety' && command !== 'certify') ||
      new Set(names).size !== names.length ||
      names.some(
        (x) =>
          typeof x !== 'string' ||
          !/^[a-zA-Z_$][\w$]*$/.test(x) ||
          ['setInterval', 'clearInterval', 'setTimeout', 'clearTimeout'].includes(x),
      )
    )
      throw Error('Select distinct external acquisition and release functions with safety or certify')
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
  const tasks: { ir: ProofIR; proofPlan: import('./proof/plan.js').ProofPlan; p: Proof; id: number }[] = [],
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
  const { project, files, induct, symbolic, certificate, resources, targetObject, unroll } = options
  const batch = await compileProject({
    schema: protocol,
    options: { project, files, induct, symbolic, certificate, resources, targetObject, unroll, command },
    kinds,
    sets,
  })
  if (batch.schema !== protocol || !/^[0-9a-f]{64}$/.test(batch.inputDigest))
    throw Error('Invalid compiler response')
  const snapshots = new Map(batch.ruleSources)
  const projectInputDigest = batch.inputDigest
  report.project = batch.config
  report.compilerOptions = batch.compilerOptions
  report.diagnostics.push(...batch.diagnostics)
  for (const output of batch.outputs) {
    const { target } = output
    const { id, kind, source, assumptions, claims, contracts } = target
    if (!kinds.includes(kind)) throw Error('Unrequested verification kind')
    const p: Proof = { id, kind, source, assumptions, claims, status: 'unknown' }
    if (contracts) p.contracts = contracts
    if (target.symbolic) {
      const { domain, unroll, id } = target.symbolic
      if (!options.symbolic?.rules.some((rule) => rule.id === id)) throw Error('Unrequested symbolic rule')
      p.symbolic = { extension: options.symbolic.id, id, domain, unroll }
      if (domain) p.assumptions.unshift('@domain ' + domain.join(' '))
    }
    if (target.rule) {
      const { extension, id } = target.rule
      const set = sets.find((x) => x.id === extension)
      const rule = set?.rules.find((r) => r.id === id)
      if (!rule || !set) throw Error('Unrequested rule')
      p.id += ':' + extension + '/' + rule.id
      p.rule = {
        extension,
        declaration: rule,
        sha256: sha256(JSON.stringify({ rule, mappings: set.mappings })),
        scope: 'normalized',
      }
      const pre =
        rule.kind === 'machine'
          ? rule.invariant
          : rule.kind === 'pageInvariant'
            ? rule.predicate
            : rule.requires
      p.assumptions = pre ? [pre.file + '#' + pre.export] : []
      p.claims = [JSON.stringify(rule)]
    }

    proofs.push(p)
    if ('invalidProject' in output) {
      p.status = 'invalid'
      continue
    }
    try {
      if ('error' in output) throw new ProofFailure(output.error.code, output.error.message)
      if (output.unit.configDigest !== projectInputDigest)
        throw new InvalidCore('Inconsistent compiler input digest')
      const { ir, strategy, proofPlan } = prepare(
        output.unit,
        kind,
        { ...options, command },
        scripts,
        p.symbolic,
      )
      p.model = [...new Set(ir.models)]
      p.inputs = ir.vars
      if ('dependencies' in ir) p.dependencies = ir.dependencies
      if (('induction' in ir && ir.induction) || ('program' in ir && ir.program?.at(-1)?.seed)) {
        const rule = p.rule?.declaration
        const initial =
          rule?.kind === 'machine'
            ? JSON.stringify(rule.init)
            : rule?.kind === 'pageInvariant'
              ? 'hook initializer'
              : target.initial!
        p.induction = { initial, invariants: p.assumptions }
      }
      p.coreDigest = proofPlan.checked.coreDigest
      p.strategy = strategy
      tasks.push({ ir, proofPlan, p, id: proofs.length - 1 })
    } catch (e) {
      if (!(e instanceof ProofFailure || e instanceof InvalidCore)) throw e
      const code = e instanceof InvalidCore ? 'INTERNAL_IR' : e.code
      p.status =
        code === 'INVALID_CONTRACT'
          ? 'invalid'
          : code === 'EXPANSION_LIMIT' || code === 'INTERNAL_IR'
            ? 'unknown'
            : 'unsupported'
      report.diagnostics.push({
        proofId: p.id,
        code,
        message: e.message,
        ...('error' in output ? output.error : target.errorAt),
      })
    }
  }
  if (scripts.size && !report.diagnostics.length) {
    const used = new Set(
      tasks.flatMap(({ ir }) =>
        'program' in ir && ir.program
          ? ir.program.flatMap((d) => d.posts.map((_, i) => d.key + '#' + i))
          : [],
      ),
    )
    for (const key of scripts.keys())
      if (!used.has(key)) throw Error('Proof script does not match a selected contract: ' + key)
  }
  if (!proofs.length && !report.diagnostics.length)
    report.diagnostics.push({ code: 'EMPTY_PROOF', message: 'No verification targets selected' })
  const parent = path.resolve(options.out ?? path.join(path.dirname(report.project), '.ts2lean', 'runs'))
  await mkdir(parent, { recursive: true })
  const dir = await mkdtemp(path.join(parent, 'run-'))
  report.artifacts = dir
  const emitOnly = command === 'emit'
  let tool: Awaited<ReturnType<typeof inspectLean>> | null = null
  if (tasks.length && !emitOnly) {
    try {
      lean ??= await resolveLeanToolchain()
      tool = await inspectLean(lean)
    } catch (error) {
      tool = {
        ok: false,
        code: 'LEAN_DOWNLOAD_FAILED',
        message: 'Could not install Lean ' + leanToolchain + '. ' + (error as Error).message,
      }
    }
  }
  if (tool && !tool.ok) {
    for (const { p } of tasks) p.status = 'unavailable'
    report.diagnostics.push({ code: tool.code!, message: tool.message! })
  } else {
    // A per-target Lean process isolates failures and timeouts. Cap parallelism.
    const pending = [...tasks]
    async function worker() {
      while (pending.length) {
        const { ir, p, id, proofPlan } = pending.shift()!
        await writeFile(path.join(dir, 'F' + id + '.core.json'), JSON.stringify(proofPlan, null, 2) + '\n')
        const strategy = p.strategy
        const cacheKey = sha256(
          JSON.stringify({
            schema: 'ts2lean.proof-cache/2',
            core: p.coreDigest,
            models: proofPlan.models,
            input: projectInputDigest,
            ir,
            strategy,
            proofSlot: id,
            command,
            options: {
              unroll: options.unroll,
              induct: options.induct,
              checks: options.checks,
              resources: options.resources,
              maxLive: options.maxLive,
              targetObject: options.targetObject,
              symbolic: options.symbolic,
              rules: sets,
              proofScripts: [...scripts],
            },
            tool: { ts2lean: version, typescript, lean: tool?.version ?? 'emit', backend: 'lean-kernel' },
          }),
        )
        let checked: Awaited<ReturnType<typeof prove>>
        try {
          checked = await prove(ir, id, {
            dir,
            plan: proofPlan,
            cache: { key: cacheKey, parent },
            lean: lean!,
            timeout,
            emitOnly,
            interval: p.symbolic?.domain,
          })
        } catch (error) {
          if (!(error instanceof InvalidCore || error instanceof ExpansionLimit)) throw error
          p.status = 'unknown'
          p.diagnostic = {
            ...p.source,
            code: error instanceof InvalidCore ? 'INTERNAL_IR' : 'EXPANSION_LIMIT',
            message: error.message,
          }
          continue
        }
        const { issue, diagnostic, reused, ...result } = checked
        Object.assign(p, result, {
          cache: { hit: !!reused, key: cacheKey, ...(reused ? { sourceArtifacts: reused } : {}) },
        })
        if (issue) {
          p.violation = { code: issue.code, source: issue.source, events: issue.events, exit: issue.exit }
          p.diagnostic = {
            code: issue.code,
            ...issue.source,
            message:
              issue.code === 'UNROLL_LIMIT'
                ? 'Lean checked a path reaching the unfolding limit. Increase --unroll or use an inductive proof.'
                : issue.code === 'MODEL_PRECONDITION'
                  ? 'A prerequisite of the selected model failed. No contract violation was established.'
                  : 'Lean checked a witness violating ' + issue.code,
          }
        } else if (diagnostic) p.diagnostic = { ...p.source, ...diagnostic }
        else if (p.status === 'vacuous')
          p.diagnostic = {
            ...p.source,
            code: 'VACUOUS_PRECONDITION',
            message: 'No input satisfies the precondition',
          }
        if ('declarations' in ir && ir.program && diagnostic?.code !== 'NATIVE_RENDER_FAILED') {
          const ns = 'ts2lean.F' + id + '.'
          if (p.rule) {
            const root = ir.program.at(-1)!
            p.rule.theorem = ns + root.id + '_checked'
            if (root.events) {
              p.rule.events = root.events
              p.rule.mappingIndices = root.mappingIndices
            }
            if (root.seed) p.rule.history = ns + root.id + '_invariant'
          }
          p.certificate = {
            schema: 'ts2lean.certificate/1',
            semanticCore: ns + 'TsCert.compile_correct',
            kernelChecked: p.status === 'verified',
            leanSha256: sha256(await readFile(p.leanFile!, 'utf8')),
            functions: ir.program.map((f) => ({
              id: f.id,
              key: f.key,
              source: f.source,
              sha256: f.sha256,
              definition: ns + f.id,
              translation: ns + f.id + '_translation',
              claims: f.posts.map((x, i) => ({ source: x.source, theorem: ns + f.id + '_correct' + i })),
            })),
          }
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
  if (options.symbolic)
    await writeFile(path.join(dir, 'rules.json'), JSON.stringify(options.symbolic, null, 2))
  if (sets.length || options.symbolic) {
    if (sets.length) await writeFile(path.join(dir, 'rules.json'), JSON.stringify(sets, null, 2) + '\n')
    for (const p of proofs)
      for (const f of p.certificate?.functions ?? []) snapshots.set(f.source.file, f.sha256)
    report.ruleSources = [...snapshots].map(([file, sha256]) => ({ file, sha256 }))
    for (const [file, digest] of snapshots) {
      const current = await readFile(file, 'utf8').catch(() => undefined)
      if (current === undefined || sha256(current.replace(/^\uFEFF/, '')) !== digest) {
        report.ok = false
        report.diagnostics.push({
          code: 'STALE_RULE_INPUT',
          file,
          message: 'Source changed during rule verification',
        })
      }
    }
  }
  if (report.ok && options.compose) {
    try {
      report.composition = await compose(
        report,
        tasks.map(({ id, ir }) => ({ id, ir: ir as Certified })),
        lean!,
        timeout,
      )
    } catch (e) {
      report.ok = false
      report.diagnostics.push({ code: 'COMPOSITION_FAILED', message: (e as Error).message })
    }
  }
  report.exitCode = report.ok ? 0 : report.coverage.unavailable ? 3 : 1
  await writeFile(path.join(dir, 'report.json'), JSON.stringify(report, null, 2) + '\n')
  return report
}

export { loweringUnit, verifyLowering, type LoweringPair } from './transforms.js'
export const certificateFeatures = [
  'safeInteger',
  'data',
  'iteration',
  'composition',
  'region',
  'settled',
  'events',
  'lowering',
  'rules',
  'modelRules',
  'symbolicRules',
] as const
