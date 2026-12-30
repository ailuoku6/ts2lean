import type { IR, Model } from '../core/formula.js'
import { decodeText } from '../core/text.js'
import { print } from '../render.js'
// Each constructor is a source return path. Its premises are only the input
// domain, branch guard and prior reachability. The invariant is NOT a premise.
// All variable and declaration names below are generated numeric indices.
export function reachability(model: Model, id: number) {
  const { arity, initial, invariant, steps, base } = model.induction!
  const names = model.vars.map((_, i) => '_v' + i)
  const state = names.slice(0, arity)
  const prefix = 'ts2lean.F' + id
  const reach = prefix + '_Reach'
  const theorem = prefix + '_invariant'
  const vector = (xs: IR[]) => xs.map((x) => '(' + print(x) + ')').join(' ')
  const hasDomain = model.domain[0] !== 'true'
  const sample = model.vars.map((v) => String(v.literals?.[0] ?? v.values?.[0] ?? 0))
  for (const [i, v] of model.vars.entries())
    if (v.kind === 'utf16Length') sample[i] = String(decodeText(BigInt(sample[i - 1])).length)
  const definition = [
    'inductive ' + reach + ' : ' + 'Int → '.repeat(arity) + 'Prop where',
    '  | init : ' + reach + ' ' + vector(initial),
  ]
  const proof = [
    'theorem ' +
      theorem +
      ' (' +
      state.join(' ') +
      ' : Int) (h : ' +
      reach +
      ' ' +
      state.join(' ') +
      ') : ' +
      print(invariant) +
      ' := by',
    '  induction h with',
    '  | init => exact ' +
      prefix +
      '_goal' +
      base +
      ' ' +
      sample.map((v) => '(' + v + ') ').join('') +
      (hasDomain ? '(by decide)' : ''),
  ]
  for (const [i, s] of steps.entries()) {
    const bind = names.join(' ')
    definition.push(
      '  | step' +
        i +
        ' (' +
        bind +
        ' : Int) (dom : ' +
        print(model.domain) +
        ') (guard : ' +
        print(s.path) +
        ') (prev : ' +
        reach +
        ' ' +
        state.join(' ') +
        ') : ' +
        reach +
        ' ' +
        vector(s.next),
    )
    proof.push(
      '  | step' +
        i +
        ' ' +
        bind +
        ' dom guard prev ih => exact ' +
        prefix +
        '_goal' +
        s.goal +
        ' ' +
        bind +
        (hasDomain ? ' dom' : '') +
        ' ih guard',
    )
  }
  return { theorem, source: '\n' + [...definition, '', ...proof, '#print axioms ' + theorem, ''].join('\n') }
}
