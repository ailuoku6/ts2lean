import type { StructuredProgram } from './protocol/program.js'
import type { CoreUnit } from './core/cfg.js'
import type { Kind } from './protocol/request.js'
import type { Options, Proof } from './public-types.js'
import { UnsupportedModel } from './core/regex.js'
import { validate, ExpansionLimit, InvalidCore } from './core/validate.js'
import { plan, type ProofPlan } from './proof/plan.js'
import { compilePlan } from './proof/compile.js'
import type { ProofIR } from './proof/output.js'

export class ProofFailure extends Error {
  constructor(
    readonly code: string,
    message: string,
  ) {
    super(message)
  }
}
export function prepare(
  unit: StructuredProgram | CoreUnit,
  kind: Kind,
  options: Pick<Options, 'command' | 'certificate' | 'maxLive' | 'resources' | 'unroll'>,
  scripts = new Map<string, string>(),
  selection?: Pick<NonNullable<Proof['symbolic']>, 'domain' | 'unroll'>,
): {
  ir: ProofIR
  strategy: NonNullable<Proof['strategy']>
  proofPlan: ProofPlan
} {
  const { command, unroll, resources } = options
  const translation = command === 'certify' || !!options.certificate
  try {
    const proofPlan = plan(validate(unit), kind, translation, options.maxLive, {
      interval: selection?.domain,
      unroll: selection?.unroll ?? unroll,
    })
    if (translation && proofPlan.checked.unit.types.some((t) => t.kind === 'text'))
      throw new ProofFailure('UNSUPPORTED_TYPE', 'No translation model for strings')
    const ir = compilePlan(proofPlan, command === 'certify', scripts, resources)
    if (!ir) {
      if (!translation && unit.program.some((d) => d.lemma)) {
        const reason = unit.program.some((d) => d.args.some((a) => a !== 'Int'))
          ? 'Modular lemma parameters must be bigint'
          : unit.program.some((d) => d.id !== proofPlan.checked.unit.program.at(-1)!.id && !d.lemma)
            ? 'Dependencies must declare @lemma'
            : 'Unsupported modular lemma body or mixed proof strategies'
        throw new ProofFailure('UNSUPPORTED_EXPRESSION', reason)
      }
      throw new ProofFailure(
        'UNSUPPORTED_EXPRESSION',
        translation
          ? 'Cannot check the requested strategy and translation together'
          : 'No Core proof strategy supports this program and scope',
      )
    }
    return { ir, proofPlan, strategy: command === 'certify' ? 'certificate' : proofPlan.strategy }
  } catch (e) {
    if (e instanceof UnsupportedModel) throw new ProofFailure('UNSUPPORTED_EXPRESSION', e.message)
    if (e instanceof InvalidCore || e instanceof ExpansionLimit)
      throw new ProofFailure(e instanceof InvalidCore ? 'INTERNAL_IR' : 'EXPANSION_LIMIT', e.message)
    throw e
  }
}
