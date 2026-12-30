import type { IR } from './core/formula.js'
export interface Goal {
  suffix: string
  formula: IR
  row?: string[]
}
export interface RenderJob {
  id: number
  count: number
  goals: Goal[]
}

const infix: Record<string, string> = {
  '+': '+',
  '-': '-',
  '*': '*',
  '<': '<',
  '<=': '≤',
  '>': '>',
  '>=': '≥',
  '=': '=',
  and: '∧',
  or: '∨',
  implies: '→',
  '!=': '≠',
}
export function print([op, a, b, c]: IR): string {
  switch (op) {
    case 'liveCount':
    case 'released': {
      let live = '([] : List Nat)'
      for (const { event, id } of a)
        live = event === 'acquire' ? '(' + id + ' :: ' + live + ')' : '(List.erase ' + live + ' ' + id + ')'
      return op === 'liveCount' ? '(Int.ofNat (List.length ' + live + '))' : '(' + live + ' = [])'
    }
    case 'int':
      return '(' + a + ' : Int)'
    case 'var':
      return '_v' + a
    case 'true':
      return 'True'
    case 'false':
      return 'False'
    case 'not':
      return '(¬ ' + print(a) + ')'
    case 'ite':
      return '(if ' + print(a) + ' then ' + print(b) + ' else ' + print(c) + ')'
    case '/':
      return '(Int.tdiv ' + print(a) + ' ' + print(b) + ')'
    case '%':
      return '(Int.tmod ' + print(a) + ' ' + print(b) + ')'
    default:
      if (!Object.hasOwn(infix, op)) throw Error('Invalid IR operator')
      return '(' + print(a) + ' ' + infix[op] + ' ' + print(b) + ')'
  }
}

// A closed IR crosses the native boundary. Never include TypeScript source
// names, annotation text, or user-provided tactics in generated Lean.
export function render(job: RenderJob): string {
  if (
    !Number.isInteger(job.id) ||
    job.id < 0 ||
    !Number.isInteger(job.count) ||
    job.count < 0 ||
    job.count > 64 ||
    !Array.isArray(job.goals) ||
    job.goals.length > 64000
  )
    throw Error('Invalid native render job')
  let remaining = 64000
  function validate(ir: IR, depth: number): void {
    if (--remaining < 0 || depth > 256 || !Array.isArray(ir)) throw Error('Invalid native IR')
    const [op, a, b, c] = ir
    if (op === 'int') {
      if (ir.length !== 2 || typeof a !== 'string' || !/^-?[0-9]+$/.test(a) || a.length > 64000)
        throw Error('Invalid integer')
    } else if (op === 'var') {
      if (ir.length !== 2 || !Number.isInteger(a) || a < 0 || a >= job.count) throw Error('Invalid variable')
    } else if (op === 'true' || op === 'false') {
      if (ir.length !== 1) throw Error('Invalid boolean')
    } else if (op === 'released' || op === 'liveCount') {
      if (!Array.isArray(a) || a.length > 4096) throw Error('Invalid trace')
      for (const e of a) {
        if (
          !Number.isInteger(e.id) ||
          e.id < 1 ||
          e.id > 4096 ||
          (e.event !== 'acquire' && e.event !== 'release')
        )
          throw Error('Invalid event')
      }
    } else if (op === 'not') {
      validate(a, depth + 1)
    } else if (op === 'ite') {
      validate(a, depth + 1)
      validate(b, depth + 1)
      validate(c, depth + 1)
    } else {
      if (!Object.hasOwn(infix, op) && op !== '/' && op !== '%') throw Error('Invalid IR operator')
      validate(a, depth + 1)
      validate(b, depth + 1)
    }
  }
  for (const goal of job.goals) {
    if (typeof goal.suffix !== 'string' || !/^(counterexample|feasible|empty|goal[0-9]+)$/.test(goal.suffix))
      throw Error('Invalid theorem suffix')
    if (goal.row !== undefined) {
      if (!Array.isArray(goal.row) || goal.row.length !== job.count) throw Error('Invalid witness')
      for (const x of goal.row)
        if (typeof x !== 'string' || !/^-?[0-9]+$/.test(x) || x.length > 64000)
          throw Error('Invalid witness integer')
    }
    validate(goal.formula, 0)
  }

  const names: string[] = []
  for (let i = 0; i < job.count; i++) names.push('_v' + i)
  const bind = names.length ? ' (' + names.join(' ') + ' : Int)' : ''
  let source =
    'import Std\nset_option autoImplicit false\nset_option maxRecDepth 2048\n' +
    'set_option maxHeartbeats 400000\n\n'
  for (const goal of job.goals) {
    const name = 'ts2lean.F' + job.id + '_' + goal.suffix
    let params = bind
    let formula = print(goal.formula)
    let tactic = 'first | decide | omega | grind | (simp_all <;> omega)'
    if (goal.row) {
      params = ''
      if (names.length) formula = '∃ ' + names.join(' ') + ' : Int, ' + formula
      const values: string[] = []
      for (const x of goal.row) values.push('(' + x + ' : Int)')
      // The closed witness can exceed Lean's Decidable instance search budget
      // for many alias constraints. Simplify the same goal before retrying.
      tactic =
        (values.length ? 'refine ⟨' + values.join(', ') + ', ?_⟩\n  ' : '') +
        'first | decide | (simp <;> decide)'
    }
    source +=
      'theorem ' +
      name +
      params +
      ' : ' +
      formula +
      ' := by\n  ' +
      tactic +
      '\n#print axioms ' +
      name +
      '\n\n'
  }
  return source
}
