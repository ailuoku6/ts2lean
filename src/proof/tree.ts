import { InvalidCore } from '../core/validate.js'
import { structuralTerms } from './terms.js'
import { clauses, type ProofPlan } from './plan.js'
import type { Deduction } from './output.js'

export function treeInduction(plan: ProofPlan): Deduction {
  const u = plan.checked.unit
  const root = u.functions[u.root]
  const fold = root.blocks[root.entry].instructions[0]?.op
  if (fold?.kind !== 'fold') throw new InvalidCore('Missing structural recursion')
  const { run } = structuralTerms(plan)
  const constructors: string[] = [],
    equations: string[] = []
  for (const [i, arm] of fold.arms.entries()) {
    const args = arm.fields.map((_, j) => '_a' + j)
    const types = arm.fields.map((f) => (f.child ? 'Tree' : 'Int'))
    constructors.push('  | c' + i + ' : ' + [...types, 'Tree'].join(' → '))
    const result = run(
      arm.fn,
      args.map((x, j) => (arm.fields[j].child ? '(fold ' + x + ')' : x)),
    )
    equations.push('  | .c' + i + ' ' + args.join(' ') + ' => ' + result)
  }
  const posts = clauses(plan, u.program[u.root].id, 'post').map((o) =>
    run(u.contracts[u.root].ensures[o.index].fn, ['x', '(fold x)']),
  )
  return {
    core: false,
    declarations: [
      'inductive Tree where\n' +
        constructors.join('\n') +
        '\n\ndef fold : Tree → Int\n' +
        equations.join('\n'),
      'theorem structural (x : Tree) : ' +
        posts.join(' ∧ ') +
        ' := by\n  induction x <;> simp only [fold] <;> first | omega | grind | assumption\n#print axioms structural',
    ],
    theoremNames: ['structural'],
    vars: [{ name: u.bindings[root.params[0]].name, kind: 'Tree' }],
    dependencies: [],
    models: [
      'Finite acyclic tagged trees. Each recursive call descends to a direct child. Physical stack limits are excluded.',
    ],
  }
}
