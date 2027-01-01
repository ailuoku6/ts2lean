import type { Recurrence } from '../core/formula.js'
import { equation } from './solver.js'
import { offlineLiteral } from './recurrence.js'
import { print } from '../render.js'
export function finiteEvaluation(r: Recurrence, name: string, deferred = false) {
  const args = Array.from({ length: r.arity }, (_, i) => '_v' + i)
  const params = args.join(' ')
  const bind = ' (' + params + ' : Int)'
  const rel = name + '_Eval'
  const sort = r.boolean ? 'Prop' : 'Int'
  const columns = ' [' + args.join(',') + ']'
  const input = deferred ? offlineLiteral(equation(r)) + columns : ''
  const spec = deferred
    ? '(ts_term ' + offlineLiteral(['loop', equation(r), args.map((_, i) => ['var', i])]) + columns + ')'
    : print(r.summary)
  const definitions = ['inductive ' + rel + ' : ' + 'Int → '.repeat(r.arity) + sort + ' → Prop where']
  const proof = ['theorem ' + name + bind + ' : ' + rel + ' ' + params + ' (' + spec + ') := by']
  const solve = 'by first | rfl | omega | grind'
  const rank = deferred ? '(ts_rank ' + input + ')' : args[r.rank]
  const algebra = deferred ? 'by ts_induct ' + input : 'by ts_step ' + rank
  for (const [i, c] of r.cases.entries()) {
    const guard = print(c.guard)
    const rule = 'rule' + i
    const head = '  | ' + rule + bind + ' (h : ' + guard + ')'
    const conclusion = ' : ' + rel + ' ' + params
    proof.push('  by_cases h' + i + ' : ' + guard)
    const apply = rel + '.' + rule + ' ' + params + ' h' + i
    if (Array.isArray(c.result)) {
      const value = print(c.result)
      definitions.push(head + conclusion + ' (' + value + ')')
      proof.push(
        '  · have he : (' + value + ') = (' + spec + ') := ' + solve,
        '    exact Eq.mp (congrArg (' + rel + ' ' + params + ') he) (' + apply + ')',
      )
    } else {
      const next = c.result.args.map((a) => '(' + print(a) + ')').join(' ')
      const { add } = c.result
      const fold = (value: string) => (add ? '(' + print(add) + ' + (' + value + '))' : value)
      definitions.push(
        head +
          ' (out : ' +
          sort +
          ') (child : ' +
          rel +
          ' ' +
          next +
          ' out)' +
          conclusion +
          ' ' +
          fold('out'),
      )
      const after = fold('(fun ' + bind + ' => ' + spec + ') ' + next)
      proof.push(
        '  · have he : (' + after + ') = (' + spec + ') := ' + algebra,
        '    exact Eq.mp (congrArg (' +
          rel +
          ' ' +
          params +
          ') he) (' +
          apply +
          ' _ (' +
          name +
          ' ' +
          next +
          '))',
      )
    }
  }
  proof.push(
    '  all_goals first | omega | grind',
    'termination_by ' + rank + '.toNat',
    'decreasing_by all_goals first | omega | grind',
    '#print axioms ' + name,
  )
  const theorems = [name]
  for (const [i, g] of r.safety.entries()) {
    const lemma = name + '_safe' + i
    theorems.push(lemma)
    proof.push('theorem ' + lemma + bind + ' : ' + print(g) + ' := ' + solve, '#print axioms ' + lemma)
  }
  return { theorems, source: '\n' + [...definitions, ...proof, ''].join('\n') }
}
