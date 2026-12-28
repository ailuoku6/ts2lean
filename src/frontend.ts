import type { Checker, CompilerOptions } from 'typescript/unstable/sync'
import type { Options, Proof } from './public-types.js'
import type { BoundRule } from './rule-ir.js'
import type { Target, Kind, Model } from './types.js'
import { certify, type Certified } from './certify.js'
import { compile } from './compiler.js'
import { deduce, type Deduction } from './deduction.js'

/** Backend IRs are lowering products of the shared type-checked project target. */
export type ProofIR = Model | Deduction | Certified
export type ProofStrategy = NonNullable<Proof['strategy']>
export interface FrontendSelection {
  unroll?: number
}
export interface FrontendRequest {
  command: Options['command']
  kind: Kind
  target: Target
  checker: Checker
  lemmas: Map<string, Target>
  certified: Map<string, Target>
  config: string
  scripts: Map<string, string>
  resources?: Record<string, string>
  binding?: BoundRule
  selection?: FrontendSelection
  unroll?: number
  options: Options
  compilerOptions: CompilerOptions
}
/** Canonical input passed from the shared TypeScript Program to every strategy. */
export type TypedFrontendIR = FrontendRequest

/** Lower the checked project target once, then mark the backend proof strategy. */
export function lowerFrontendTarget(request: TypedFrontendIR): {
  ir: ProofIR
  strategy: ProofStrategy
} {
  const {
    command,
    kind,
    target,
    checker,
    lemmas,
    certified,
    config,
    scripts,
    resources,
    binding,
    selection,
    unroll,
    options,
    compilerOptions,
  } = request
  const ir =
    command === 'certify'
      ? certify(target, checker, certified, config, scripts, resources, binding)
      : ((kind === 'business' && !selection ? deduce(target, checker, lemmas) : undefined) ??
        compile(target, checker, kind, selection?.unroll ?? unroll, options, compilerOptions))
  const strategy: ProofStrategy =
    'program' in ir && ir.program
      ? 'certificate'
      : 'induction' in ir && ir.induction
        ? 'structural'
        : 'scalar'
  return { ir, strategy }
}
