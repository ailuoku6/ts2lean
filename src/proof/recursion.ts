import type { Recurrence } from '../core/formula.js'
import { print } from '../render.js'
export function finiteEvaluation(r: Recurrence, name: string) {
  const args = Array.from({ length: r.arity }, (_, i) => '_v' + i)
  const params = args.join(' ')
  const bind = ' (' + params + ' : Int)'
  const rel = name + '_Eval'
  const sort = r.boolean ? 'Prop' : 'Int'
  const spec = print(r.summary)
  const definitions = ['inductive ' + rel + ' : ' + 'Int → '.repeat(r.arity) + sort + ' → Prop where']
  const proof = ['theorem ' + name + bind + ' : ' + rel + ' ' + params + ' (' + spec + ') := by']
  const solve = 'by first | rfl | omega | grind'
  const rank = args[r.rank]
  // Int.tdiv truncates toward zero. Convert only after proving both
  // products nonnegative. The checked identity covers the additive fold.
  const triangular = r.summary[0] === '+' && r.summary[2][0] === 'ite' && r.summary[2][2][0] === '/'
  const algebra = `by
      have pos : ${rank} > 0 := by omega
      have eqn : Int.tdiv (${rank}*(${rank}+1)) 2 = ${rank} + Int.tdiv ((${rank}-1)*(${rank}-1+1)) 2 := by
        have h1 : 0 ≤ ${rank}*(${rank}+1) := Int.mul_nonneg (by omega) (by omega)
        have h2 : 0 ≤ (${rank}-1)*(${rank}-1+1) := Int.mul_nonneg (by omega) (by omega)
        have h3 : ${rank}*(${rank}+1) = (${rank}-1)*(${rank}-1+1)+2*${rank} := by grind
        rw [Int.tdiv_eq_ediv_of_nonneg h1, Int.tdiv_eq_ediv_of_nonneg h2]
        omega
      by_cases unit : ${rank} = 1
      · subst ${rank}; first | rfl | omega | grind
      · first | omega | grind`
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
        '  · have he : (' + after + ') = (' + spec + ') := ' + (triangular ? algebra : solve),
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
    'termination_by ' + args[r.rank] + '.toNat',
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
