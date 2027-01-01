import path from 'node:path'
import { sha256 } from '../src/protocol/digest.js'
import type { RuleRef } from '../src/protocol/rules.js'
import { protocol, type Compilation, type Request, type TargetInfo } from '../src/protocol/request.js'
import type { BoundRule } from './rule-ir.js'
import type { Target } from './types.js'
import { at, withProject, Failure } from './project.js'
import { compileBodies } from './scriptc.js'
import { lowerProgram } from './program.js'
import { selections } from './symbolic-rules.js'
export type { Compilation, Request }
export { parseRules } from './rule-file.js'

export async function compile(request: Request): Promise<Compilation> {
  if (request.schema !== protocol) throw Error('Unsupported compiler request')
  const { options, kinds, sets } = request
  const translation = options.command === 'certify' || !!options.certificate
  return withProject(
    options,
    async ({
      resolveRule,
      ruleSources,
      targets,
      checker,
      diagnostics,
      config,
      inputDigest,
      compilerOptions,
      certified,
    }) => {
      const report: Compilation = {
        schema: protocol,
        config,
        inputDigest,
        diagnostics: [...diagnostics],
        outputs: [],
        ruleSources: [],
        compilerOptions: {
          strictNullChecks: compilerOptions.strictNullChecks ?? compilerOptions.strict ?? true,
          skipLibCheck: !!compilerOptions.skipLibCheck,
        },
      }
      const entries: { t: Target; binding?: BoundRule; extension?: string }[] = targets.map((t) => ({ t }))
      for (const set of sets)
        for (const rule of set.rules) {
          const ref = rule.kind === 'machine' ? rule.step : rule.target
          const t = resolveRule(ref)
          const file = path.resolve(path.dirname(config), ref.file)
          if (!t || (options.files?.length && !options.files.some((x) => path.resolve(x) === file))) {
            report.diagnostics.push({
              code: 'RULE_TARGET',
              file,
              message: set.id + '/' + rule.id + ': missing, overloaded or unselected target ' + ref.export,
            })
            continue
          }
          // A selected re-export still carries its implementation's own obligations.
          if (t.tags.length && !entries.some((e) => e.t === t && !e.binding)) entries.push({ t })
          const resolve = (ref: RuleRef) => {
            const d = resolveRule(ref)
            if (!d)
              throw new Failure(
                t.fn,
                'INVALID_CONTRACT',
                'Cannot resolve rule export ' + ref.file + '#' + ref.export,
              )
            return d
          }
          entries.push({ t, binding: { rule, resolve, mappings: set.mappings }, extension: set.id })
        }
      const bodies =
        diagnostics.length || !entries.length
          ? new Map()
          : await compileBodies(
              sets.length ? [...certified.values()] : entries.map((e) => e.t),
              certified,
              checker,
              compilerOptions,
              {
                unroll: options.unroll,
                trace: kinds.some((kind) => !['business', 'nullSafety'].includes(kind)),
                boundedTargets: new Set(targets.filter((t) => selections.get(t)?.unroll !== undefined)),
              },
            )
      for (const { t, binding, extension } of entries)
        for (const kind of kinds) {
          const p: TargetInfo = {
            errorAt: t.errorAt ?? at(t.fn),
            initial: t.tags.find((x) => x.tag === 'initial')?.text,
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
          const selection = selections.get(t)

          if (selection) {
            const { rule, domain, unroll } = selection
            p.symbolic = { id: rule.id, domain, unroll }
          }
          if (binding) p.rule = { extension: extension!, id: binding.rule.id }
          if (kind === 'business') {
            const contracts = t.tags
              .filter((t) =>
                ['assert', 'pure', 'modifies', 'invariant', 'decreases', 'lemma'].includes(t.tag),
              )
              .map((t) => ({ tag: t.tag, text: t.text, source: at(t.node) }))
            if (contracts.length) p.contracts = contracts
          }

          if (diagnostics.length) {
            report.outputs.push({ target: p, invalidProject: true })
            continue
          }
          try {
            const unit = lowerProgram(
              t,
              bodies,
              checker,
              certified,
              config,
              kind !== 'business',
              options.resources,
              binding,
              translation ? undefined : (selection?.unroll ?? options.unroll),
              ['business', 'nullSafety'].includes(kind)
                ? undefined
                : { target: kind === 'heapReachability' ? options.targetObject : undefined },
              compilerOptions,
            )
            unit.configDigest = inputDigest
            report.outputs.push({ target: p, unit })
          } catch (e) {
            if (!(e instanceof Failure)) throw e
            const code =
              !translation && ['CERTIFICATE_CYCLE', 'CERTIFICATE_DEPENDENCY'].includes(e.code)
                ? 'UNSUPPORTED_EXPRESSION'
                : e.code
            report.outputs.push({
              target: p,
              error: { code, message: e.message, ...(t.errorAt ?? e.source) },
            })
          }
        }
      for (const [file, sf] of ruleSources) report.ruleSources.push([file, sha256(sf.text)])
      return report
    },
  )
}
