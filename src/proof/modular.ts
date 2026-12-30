import { structuralTerms } from './terms.js'
import { clauses, type ProofPlan } from './plan.js'
import type { Deduction } from './output.js'
import { InvalidCore, ExpansionLimit } from '../core/validate.js'

export function modular(plan: ProofPlan): Deduction {
  const u = plan.checked.unit
  const { run } = structuralTerms(plan)
  const declarations: string[] = [],
    theoremNames: string[] = []
  function theorem(name: string, claim: string, proof: string) {
    declarations.push(
      'theorem ' +
        name +
        ' ' +
        claim +
        ' := by\n  ' +
        proof.replaceAll('\n', '\n  ') +
        '\n#print axioms ' +
        name,
    )
    theoremNames.push(name)
  }
  for (const [index, d] of u.program.entries()) {
    const f = u.functions[index],
      contract = u.contracts[index]
    const names = f.params.map((_, i) => '_x' + i)
    const bind = names.map((x) => '(' + x + ' : Int)').join(' ')
    const pre =
      clauses(plan, d.id, 'preSafety')
        .map((g) => run(contract.requires[g.index].fn, names))
        .join(' ∧ ') || 'True'
    if (contract.requires.length) {
      const sample = (x: number) => 'exact ⟨' + names.map(() => x).join(', ') + ', by decide⟩'
      theorem(
        d.id + '_feasible',
        ': ' + (names.length ? '∃ ' + names.join(' ') + ' : Int, ' : '') + pre,
        names.length ? 'first | ' + sample(0) + ' | ' + sample(1) + ' | omega' : 'decide',
      )
    }
    const uses: string[] = []
    const expected = plan.obligations.filter((o) => o.owner === d.id && o.kind === 'lemma')
    const result = run(f.id, names, (child, args, guards) => {
      const callee = u.program[child].id
      const position = expected.findIndex((g) => g.kind === 'lemma' && g.callee === callee)
      if (position < 0) throw new InvalidCore('Unplanned lemma application')
      expected.splice(position, 1)
      const terms = args.join(' ')
      const spec = callee + '_spec ' + terms + ' (by first | trivial | assumption | omega | grind)'
      const conclusion = guards.length
        ? u.contracts[child].ensures
            .map((o) => run(o.fn, [...args, '(' + callee + ' ' + terms + ')']))
            .join(' ∧ ')
        : ''
      const claim = guards.length
        ? ' : ' +
          guards.join(' → ') +
          ' → ' +
          conclusion +
          ' := by intro ' +
          guards.map((_, i) => 'h' + i).join(' ') +
          '; exact ' +
          spec
        : ' := ' + spec
      uses.push('have fact' + uses.length + claim)
      return '(' + callee + ' ' + terms + ')'
    })
    if (expected.length) throw new InvalidCore('Omitted lemma application')
    const ref = '(' + d.id + ' ' + names.join(' ') + ')'
    const post = clauses(plan, d.id, 'post')
      .map((g) => run(contract.ensures[g.index].fn, [...names, ref]))
      .join(' ∧ ')
    declarations.push('def ' + d.id + ' ' + bind + ' : Int := ' + result)
    theorem(
      d.id + '_spec',
      bind + ' (_h : ' + pre + ') : ' + post,
      [...uses, 'try unfold ' + d.id, 'first | rfl | assumption | omega | grind | (simp_all <;> grind)'].join(
        '\n',
      ),
    )
    declarations.push('attribute [irreducible] ' + d.id)
  }
  if (declarations.join('').length > 500000) throw new ExpansionLimit('Modular proof size exceeded')
  return {
    declarations,
    theoremNames,
    core: false,
    models: [
      'The kernel checks each bigint implementation and call precondition before its opaque summary is used.',
    ],
    vars: u.program[u.root].names.map((name) => ({ name, kind: 'Int' })),
    dependencies: u.program.slice(0, -1).map((d) => d.key),
  }
}
