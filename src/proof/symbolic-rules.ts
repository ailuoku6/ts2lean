import type { IR } from '../core/formula.js'
import { print, render, type RenderJob } from '../render.js'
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
