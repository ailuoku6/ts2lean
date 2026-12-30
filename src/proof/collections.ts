import { structuralTerms } from './terms.js'
import { clauses, type ProofPlan } from './plan.js'
import type { Deduction } from './output.js'

export function collections(plan: ProofPlan): Deduction {
  const u = plan.checked.unit
  const main = u.functions[u.root],
    contract = u.contracts[u.root]
  const owner = u.program[u.root].id
  const { run, type } = structuralTerms(plan)
  const params = main.blocks[main.entry].params
  const args = params.map((_, i) => '_x' + i)
  const generic = u.types.some((t) => t.kind === 'opaque')
  let context =
    (generic ? '(A : Type) ' : '') +
    params.map((p, i) => '(' + args[i] + ' : ' + type(p.type) + ')').join(' ')
  const value = run(main.id, args)
  const declarations: string[] = [],
    theoremNames: string[] = []
  let core = false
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
  const pre = clauses(plan, owner, 'preSafety')
    .map((o) => run(contract.requires[o.index].fn, args))
    .join(' ∧ ')
  if (pre) {
    const witnesses = params.map((p) => {
      const k = u.types[p.type].kind
      return k === 'array' ? '[]' : k === 'set' ? '(fun _ => False)' : k === 'map' ? '(fun _ => none)' : '0'
    })
    theorem(
      'inputs_feasible',
      ': ∃ ' + context + ', ' + pre,
      'refine ⟨' + witnesses.join(', ') + ', ?_⟩\nfirst | decide | (simp <;> grind) | grind',
    )
    context += ' (_h : ' + pre + ')'
  }
  const xs = params.findIndex((p) => u.types[p.type].kind === 'array')
  for (const o of clauses(plan, owner, 'post')) {
    const claim = (v: string) => run(contract.ensures[o.index].fn, [...args, v])
    const post = claim(value)
    const proof = ['first', '| rfl', '| apply List.length_filter_le', '| (simp <;> grind)', '| grind']
    if (value.startsWith('(List.foldl ')) {
      core = true
      proof.push(
        '| (apply TsCore.foldInvariant (fun _acc : Int => ' +
          claim('_acc') +
          ') <;> intros <;> first | omega | grind)',
      )
    }
    if (xs >= 0) proof.push('| (induction ' + args[xs] + ' <;> simp_all <;> grind)')
    theorem('goal' + theoremNames.length, context + ' : ' + post, proof.join('\n'))
  }
  return {
    core,
    declarations,
    theoremNames,
    vars: params.map((p, i) => ({ name: u.bindings[main.params[i]].name, kind: type(p.type) })),
    dependencies: [],
    models: [
      'Finite dense lists and extensional Map, Set and dictionary operations. No concrete witness is inferred from a functional store.',
    ],
  }
}
