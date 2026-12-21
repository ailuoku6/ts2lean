import type { Node } from 'typescript/unstable/ast'
import type { IR, Model, Value } from './types.js'
import { requireModel as need } from './project.js'
import { zero, yes, int, ite } from './logic.js'
import { print } from './render.js'

// Flatten the state in exactly the order used by inputs(). The transition must
// preserve its representation, even when a record literal reorders its fields.
export function stateVector(shape: Value, value: Value, node: Node): IR[] {
  need(
    shape.kind === value.kind && shape.tag === zero && value.tag === zero,
    node,
    'Inductive state needs a stable non-null shape',
  )
  if (shape.kind === 'record' && value.kind === 'record') {
    need(
      !shape.sparse && !shape.methods && !value.methods && shape.fields.size === value.fields.size,
      node,
      'State fields changed or require a variable layout',
    )
    return [...shape.fields].flatMap(([key, field]) => {
      const next = value.fields.get(key)
      need(next, node, 'Missing state field ' + key)
      return stateVector(field, next, node)
    })
  }
  need(!value.x || !value.scale, node, 'Inductive state needs integer storage')
  need(value.x, node, 'Expected scalar state or a plain record of scalars')
  return [value.kind === 'boolean' ? ite(value.x, int(1), zero) : value.x]
}

export function specialize(predicate: IR, args: IR[], node: Node): IR {
  const memo = new Map<IR, IR>()
  function visit(t: IR): IR {
    if (t[0] === 'var') {
      need(t[1] < args.length, node, 'Invariant must depend on state alone', 'INVALID_CONTRACT')
      return args[t[1]]
    }
    const cached = memo.get(t)
    if (cached) return cached
    need(t[0] !== 'released' && t[0] !== 'liveCount', node, 'State invariants must be pure')
    const r = t.map((x) => (Array.isArray(x) ? visit(x as IR) : x)) as IR
    memo.set(t, r)
    return r
  }
  return visit(predicate)
}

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
  const hasDomain = model.domain !== yes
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
      model.vars.map((v) => '(' + String(v.literals?.[0] ?? v.values?.[0] ?? 0) + ') ').join('') +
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
