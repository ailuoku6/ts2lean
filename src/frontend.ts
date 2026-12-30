import type { ScriptcBodies } from './lowering/scriptc.js'
import { sha256 } from './core/digest.js'
import { UnsupportedModel } from './core/regex.js'
import type { Checker, CompilerOptions } from 'typescript/unstable/sync'
import type { Options, Proof } from './public-types.js'
import type { BoundRule } from './rule-ir.js'
import type { Target, Kind } from './types.js'
import { lowerProgram } from './lowering/program.js'
import { validate, ExpansionLimit, InvalidCore } from './core/validate.js'
import { plan, type ProofPlan } from './proof/plan.js'
import { compilePlan } from './proof/compile.js'
import { Failure } from './project.js'
import type { ProofIR } from './proof/output.js'
export type { ProofIR } from './proof/output.js'
export type ProofStrategy = NonNullable<Proof['strategy']>
export interface FrontendSelection {
  domain?: [number, number]
  unroll?: number
}
export interface FrontendRequest {
  command: Options['command']
  kind: Kind
  target: Target
  checker: Checker
  certified: Map<string, Target>
  bodies: ScriptcBodies
  config: string
  inputDigest: string
  scripts: Map<string, string>
  resources?: Record<string, string>
  binding?: BoundRule
  selection?: FrontendSelection
  unroll?: number
  options: Options
  compilerOptions: CompilerOptions
}

// Only snapshots extracted by this process enter the cache. The complete
// project digest and structured program are part of the key. The snapshots
// are frozen and carry the validator's private capability.
const snapshots = new Map<string, ReturnType<typeof validate>>()
function checkedSnapshot(unit: ReturnType<typeof lowerProgram>) {
  const key = sha256(JSON.stringify(unit))
  const cached = snapshots.get(key)
  if (cached) return cached
  const checked = validate(unit)
  if (snapshots.size >= 128) snapshots.delete(snapshots.keys().next().value!)
  snapshots.set(key, checked)
  return checked
}
export function lowerFrontendTarget(request: FrontendRequest): {
  ir: ProofIR
  strategy: ProofStrategy
  proofPlan: ProofPlan
} {
  const {
    command,
    kind,
    target,
    checker,
    certified,
    config,
    resources,
    binding,
    selection,
    unroll,
    options,
    compilerOptions,
  } = request
  const translation = command === 'certify' || !!options.certificate
  try {
    const unit = lowerProgram(
      target,
      request.bodies,
      checker,
      certified,
      config,
      kind !== 'business',
      resources,
      binding,
      translation ? undefined : (selection?.unroll ?? unroll),
      ['business', 'nullSafety'].includes(kind)
        ? undefined
        : { target: kind === 'heapReachability' ? options.targetObject : undefined },
      compilerOptions,
    )
    unit.configDigest = request.inputDigest
    const proofPlan = plan(checkedSnapshot(unit), kind, translation, options.maxLive, {
      interval: selection?.domain,
      unroll: selection?.unroll ?? unroll,
    })
    if (translation && proofPlan.checked.unit.types.some((t) => t.kind === 'text'))
      throw new Failure(target.fn, 'UNSUPPORTED_TYPE', 'No translation model for strings')
    const ir = compilePlan(proofPlan, command === 'certify', request.scripts, resources)
    if (!ir) {
      if (!translation && unit.program.some((d) => d.lemma)) {
        const reason = unit.program.some((d) => d.args.some((a) => a !== 'Int'))
          ? 'Modular lemma parameters must be bigint'
          : unit.program.some((d) => d.id !== unit.root && !d.lemma)
            ? 'Dependencies must declare @lemma'
            : 'Unsupported modular lemma body or mixed proof strategies'
        throw new Failure(target.fn, 'UNSUPPORTED_EXPRESSION', reason)
      }
      throw new Failure(
        target.fn,
        'UNSUPPORTED_EXPRESSION',
        translation
          ? 'Cannot check the requested strategy and translation together'
          : 'No Core proof strategy supports this program and scope',
      )
    }
    return { ir, proofPlan, strategy: command === 'certify' ? 'certificate' : proofPlan.strategy }
  } catch (e) {
    if (
      !translation &&
      e instanceof Failure &&
      ['CERTIFICATE_CYCLE', 'CERTIFICATE_DEPENDENCY'].includes(e.code)
    )
      e.code = 'UNSUPPORTED_EXPRESSION'
    if (e instanceof UnsupportedModel) throw new Failure(target.fn, 'UNSUPPORTED_EXPRESSION', e.message)
    if (e instanceof InvalidCore || e instanceof ExpansionLimit)
      throw new Failure(target.fn, e instanceof InvalidCore ? 'INTERNAL_IR' : 'EXPANSION_LIMIT', e.message)
    throw e
  }
}
