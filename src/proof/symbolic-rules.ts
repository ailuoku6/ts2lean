import type { IR } from '../core/formula.js'
import { print, render, type RenderJob } from '../render.js'
import { conjuncts, type Bounds } from './constraints.js'

// Inspect only top-level implication premises. Lean must establish both
// operand intervals in the original context before the hint can be used.
export function productHints(job: RenderJob, interval?: [number, number]) {
  const byGoal = new Map<string, string[]>()
  for (const goal of job.goals) {
    if (goal.row) continue
    let target = goal.formula
    const bounds: Bounds = new Map()
    while (target[0] === 'implies') {
      conjuncts(target[1], bounds)
      target = target[2]
    }
    const hints = new Set<string>()
    function visit(t: IR) {
      if (hints.size >= 16) return
      if (t[0] === '*' && t[1][0] === 'var' && t[2][0] === 'var') {
        const x = bounds.get(t[1][1]),
          y = bounds.get(t[2][1])
        const args = [x?.lo, x?.hi, y?.lo, y?.hi]
        const pair = print(t[1]) + ' ' + print(t[2])
        const suffix = ' (by omega) (by omega)'
        if (args.every((n) => n !== undefined && n.toString().length <= 64)) {
          hints.add(
            '    try have := RuleCert.product_box ' +
              pair +
              args.map((n) => ' (' + n + ')').join('') +
              suffix,
          )
        } else if (interval) {
          hints.add(
            '    try have := RuleCert.product_range ' +
              pair +
              ' (' +
              interval[0] +
              ') (' +
              interval[1] +
              ')' +
              suffix,
          )
        }
      }
      for (const arg of t.slice(1)) if (Array.isArray(arg) && typeof arg[0] === 'string') visit(arg as IR)
    }
    visit(target)
    if (hints.size) byGoal.set(goal.suffix, [...hints])
  }
  return byGoal
}

export function renderIntervals(job: RenderJob, byGoal: ReturnType<typeof productHints>, lemma: string) {
  render(job) // Validate the entire closed job, including every integer and witness.
  const ordinary: RenderJob['goals'] = []
  const prefix = 'ts2lean.F' + job.id + '_'
  const variables = Array.from({ length: job.count }, (_, i) => '_v' + i)
  const bind = variables.length ? ' (' + variables.join(' ') + ' : Int)' : ''
  let source = '\nset_option maxHeartbeats 600000\n' + lemma + '\n'
  for (const goal of job.goals) {
    const name = prefix + goal.suffix
    const hints = byGoal.get(goal.suffix)
    if (!hints) {
      ordinary.push(goal)
    } else {
      source +=
        'theorem ' +
        name +
        bind +
        ' : ' +
        print(goal.formula) +
        ' := by\n  first\n  | intros\n' +
        hints.join('\n') +
        '\n    omega\n  | first | decide | omega | grind | (simp_all <;> omega)\n#print axioms ' +
        name +
        '\n\n'
    }
  }
  return render({ ...job, goals: ordinary }) + source
}
