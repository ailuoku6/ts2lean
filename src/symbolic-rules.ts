import * as ts from 'typescript/unstable/ast'
import type { Checker } from 'typescript/unstable/sync'
import type { Tag, Target, IR } from './types.js'
import { print, render, type RenderJob } from './render.js'

import type { SymbolicRule } from './symbolic-types.js'
interface Selection {
  rule: SymbolicRule
  domain?: [number, number]
  unroll?: number
}
export const selections = new WeakMap<Target, Selection>()

// Only explicitly selected declarations can use the shorthand dialect.
// All guards come from the declaration. No domain can be supplied by a tactic.
export function normalize(target: Target, fn: ts.FunctionDeclaration, rule: SymbolicRule, checker: Checker) {
  const one = (name: string) => {
    const tags = target.tags.filter((x) => x.tag === name)
    if (tags.length > 1 || tags.some((t) => !t.text)) throw Error('Invalid @' + name)
    return tags[0] as Tag | undefined
  }
  const domain = one('domain'),
    length = one('length'),
    unroll = one('unroll')
  const selection: Selection = { rule, unroll: rule.unroll }
  if (domain) {
    const parts = domain.text.split(/\s+/)
    if (
      parts.length !== 2 ||
      !parts.every((x) => /^-?\d+$/.test(x) && Number.isSafeInteger(Number(x))) ||
      +parts[0] > +parts[1]
    )
      throw Error('Expected ordered safe integer @domain')
    selection.domain = [+parts[0], +parts[1]]
  }
  if (unroll) {
    if (!/^\d+$/.test(unroll.text) || +unroll.text > 32) throw Error('Expected @unroll 0..32')
    if (rule.unroll !== undefined && rule.unroll !== +unroll.text) throw Error('Conflicting @unroll')
    selection.unroll = +unroll.text
  }
  const guards: Tag[] = []
  if (length) {
    if (!/^\d+$/.test(length.text) || +length.text > 64) throw Error('Expected @length 0..64')
    for (const p of fn.parameters) {
      const type = checker.getTypeAtLocation(p)
      if (type && checker.isArrayType(type) && ts.isIdentifier(p.name))
        guards.push({
          tag: 'requires',
          text: p.name.text + '.length === ' + Number(length.text),
          node: length.node,
        })
    }
    if (!guards.length) throw Error('@length requires an array parameter')
  }
  if (rule.syntax === 'expression' && fn.parameters.some((p) => p.name.getText() === 'result'))
    throw Error('Reserved parameter result')
  const tags = target.tags.filter((t) => !['domain', 'length', 'unroll'].includes(t.tag))
  for (const t of tags)
    if (t.tag === 'prove' && rule.syntax === 'expression') t.text = 'result => (' + t.text + ')'
  target.tags.splice(0, target.tags.length, ...guards, ...tags)
  selections.set(target, selection)
}

// Build the tactics from the closed IR, before rendering. The native
// printer remains unchanged. Every original goal and witness is retained.
export function renderIntervals(job: RenderJob, [lo, hi]: [number, number], lemma: string) {
  render(job) // Validate the entire closed job, including every integer and witness.
  const ordinary: RenderJob['goals'] = []
  const prefix = 'ts2lean.F' + job.id + '_'
  const variables = Array.from({ length: job.count }, (_, i) => '_v' + i)
  const bind = variables.length ? ' (' + variables.join(' ') + ' : Int)' : ''
  let source = '\nset_option maxHeartbeats 600000\n' + lemma + '\n'
  for (const goal of job.goals) {
    const name = prefix + goal.suffix
    const hints = new Set<string>()
    function visit(t: IR) {
      if (t[0] === '*' && t[1][0] === 'var' && t[2][0] === 'var')
        hints.add(
          '    try have := RuleCert.product_range ' +
            print(t[1]) +
            ' ' +
            print(t[2]) +
            ' (' +
            lo +
            ') (' +
            hi +
            ') (by omega) (by omega)',
        )
      for (const arg of t.slice(1)) if (Array.isArray(arg) && typeof arg[0] === 'string') visit(arg as IR)
    }
    if (!goal.row) visit(goal.formula)
    if (!hints.size) {
      ordinary.push(goal)
    } else {
      source +=
        'theorem ' +
        name +
        bind +
        ' : ' +
        print(goal.formula) +
        ' := by\n  first\n  | intros\n' +
        [...hints].join('\n') +
        '\n    omega\n  | first | decide | omega | grind | (simp_all <;> omega)\n#print axioms ' +
        name +
        '\n\n'
    }
  }
  return render({ ...job, goals: ordinary }) + source
}
