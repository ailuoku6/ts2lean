import { offlineLiteral as literal } from './recurrence.js'
import { print, render, type RenderJob } from '../render.js'
import type { Hint, problem } from './solver.js'

// Pure serialization. The solver returns no tactic strings. Validate all
// goals (including those printed here) through the closed job validator.
export function printGoals(
  job: RenderJob,
  hints: Hint[],
  library: string,
  offline?: ReturnType<typeof problem>,
  deferred = false,
  steps: readonly { goal: number }[] = [],
) {
  render(job)
  const groups = new Map<string, string[]>()
  for (const [goal, x, y, ends] of hints) {
    const key = 'goal' + goal
    const calls = groups.get(key) ?? []
    calls.push(
      '    try have := RuleCert.product_box _v' +
        x +
        ' _v' +
        y +
        ' ' +
        ends.map((v) => '(' + v + ')').join(' ') +
        ' (by omega) (by omega)',
    )
    groups.set(key, calls)
  }
  const ordinary: RenderJob['goals'] = []
  const variables = Array.from({ length: job.count }, (_, i) => '_v' + i).join(' ')
  let body = ''
  for (const goal of job.goals) {
    const pending = goal.suffix === 'feasible' && !goal.row
    const calls = groups.get(goal.suffix)
    const step = steps.some(({ goal: index }) => goal.suffix === 'goal' + index)
    if (!offline && !calls && !step) {
      ordinary.push(goal)
      continue
    }
    const name = 'ts2lean.F' + job.id + '_' + goal.suffix
    const bind = variables && !pending ? ' (' + variables + ' : Int)' : ''
    const exists = pending && variables ? '∃ ' + variables + ' : Int, ' : ''
    const proof = offline
      ? pending
        ? '  ts_find ' + literal(offline)
        : '  first | ts_box ' +
          literal(goal.formula) +
          ' [' +
          variables.split(' ').join(',') +
          '] | decide | omega | grind | (simp_all <;> omega)'
      : !calls
        ? // Merged transitions contain nested conditionals. Split on their
          // guards before asking omega to eliminate the arithmetic.
          '  first | (intros; grind (splits := 32)) | omega | (simp_all <;> omega)'
        : '  first\n  | intros\n' +
          calls!.join('\n') +
          '\n    omega\n  | first | decide | omega | grind | (simp_all <;> omega)'
    body +=
      'theorem ' +
      name +
      bind +
      ' : ' +
      exists +
      (deferred
        ? '(ts_term ' + literal(goal.formula) + ' [' + variables.split(' ').join(',') + '])'
        : print(goal.formula)) +
      ' := by\n' +
      proof +
      '\n#print axioms ' +
      name +
      '\n\n'
  }
  const head = (offline ? 'import Lean\n' : '') + render({ ...job, goals: ordinary })
  const budget = offline ? 8000000 : 600000
  return head + '\nset_option maxHeartbeats ' + budget + '\n' + library + '\n' + body
}
