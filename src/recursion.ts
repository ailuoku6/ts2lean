import * as ts from 'typescript/unstable/ast'
import type { Checker } from 'typescript/unstable/sync'
import type { Recurrence, IR, Value, State } from './types.js'
import { parameters, scalar, symbol, truth } from './values.js'
import { expressions } from './expressions.js'
import { requireModel as need, Failure } from './project.js'
import { zero, yes, neg, and, implies, ite, int } from './logic.js'
import { print } from './render.js'

// Extract a finite set of guarded return and recursive rules. No source code
// names or snippets are used by the Lean backend. In particular the candidate
// summary is only a conjecture until Lean proves a finite evaluation exists.
export function recurrence(
  fn: ts.FunctionDeclaration,
  checker: Checker,
  step: (n: ts.Node) => void,
): Recurrence | undefined {
  if (
    !fn.body ||
    !fn.name ||
    !fn.parameters.length ||
    !fn.parameters.every((p) => p.type?.kind === ts.SyntaxKind.BigIntKeyword)
  )
    return
  const self = (n: ts.CallExpression) => {
    if (!ts.isIdentifier(n.expression)) return false
    const decl = symbol(checker, n.expression)?.valueDeclaration?.resolve()
    return decl && decl.pos === fn.pos && decl.getSourceFile().fileName === fn.getSourceFile().fileName
  }
  let recursive = false
  function scan(n: ts.Node) {
    if (ts.isCallExpression(n) && self(n)) recursive = true
    else n.forEachChild(scan)
  }
  scan(fn.body)
  if (!recursive) return
  const names = parameters(fn)
  const boolean = fn.type?.kind === ts.SyntaxKind.BooleanKeyword
  need(
    (boolean || fn.type?.kind === ts.SyntaxKind.BigIntKeyword) && names.length <= 32,
    fn,
    'Tail recursion needs an explicit bigint or boolean return type',
  )
  const env = new Map<string, Value>(names.map((name, i) => [name, scalar('bigint', ['var', i])]))
  const safety: IR[] = [],
    cases: Recurrence['cases'] = []
  const expr = expressions(
    (s, goal) => safety.push(implies(s.path, goal)),
    (n) => {
      throw new Failure(
        n,
        'UNSUPPORTED_RECURSION',
        'Expected a direct recursive call or additive fold. Try --unroll for other forms.',
      )
    },
    step,
  )
  const state = (path: IR): State => ({
    path,
    env,
    checker,
    events: [],
    mutable: new Set(),
    completion: 'normal',
  })
  function result(n: ts.Expression, path: IR) {
    step(n)
    if (ts.isParenthesizedExpression(n)) return result(n.expression, path)
    if (ts.isConditionalExpression(n)) {
      const guard = truth(expr(n.condition, state(path)), n.condition)
      result(n.whenTrue, and(path, guard))
      result(n.whenFalse, and(path, neg(guard)))
    } else if (
      (ts.isCallExpression(n) && self(n)) ||
      (!boolean &&
        ts.isBinaryExpression(n) &&
        n.operatorToken.kind === ts.SyntaxKind.PlusToken &&
        ts.isCallExpression(n.right) &&
        self(n.right))
    ) {
      const call = ts.isCallExpression(n) ? n : n.right
      need(
        ts.isCallExpression(call) && !call.questionDotToken && call.arguments.length === names.length,
        n,
        'Recursive arity mismatch',
      )
      const term = ts.isBinaryExpression(n) ? expr(n.left, state(path)) : undefined
      need(!term || (term.kind === 'bigint' && term.tag === zero), n, 'Expected a total bigint summand')
      const args = call.arguments.map((arg) => {
        const x = expr(arg, state(path))
        need(x.kind === 'bigint' && x.tag === zero, arg, 'Tail arguments must be bigint')
        return x.x
      })
      cases.push({ guard: path, result: { args, add: term?.x } })
    } else {
      const v = expr(n, state(path))
      need(v.kind === (boolean ? 'boolean' : 'bigint') && v.tag === zero, n, 'Unexpected tail result')
      cases.push({ guard: path, result: v.x })
    }
  }
  function walk(stmts: readonly ts.Statement[], path: IR): void {
    const [n, ...rest] = stmts
    need(n, fn, 'All tail paths must return')
    step(n)
    if (ts.isBlock(n)) return walk([...n.statements, ...rest], path)
    if (ts.isReturnStatement(n) && n.expression) return result(n.expression, path)
    need(ts.isIfStatement(n), n, 'Expected if/return for tail induction. Use --unroll for other bodies.')
    const guard = truth(expr(n.expression, state(path)), n.expression)
    walk([n.thenStatement, ...rest], and(path, guard))
    walk(n.elseStatement ? [n.elseStatement, ...rest] : rest, and(path, neg(guard)))
  }
  walk(fn.body.statements, yes)
  return summarize(cases, names.length, boolean, safety, fn)
}

export function summarize(
  cases: Recurrence['cases'],
  arity: number,
  boolean: boolean,
  safety: IR[],
  fn: ts.Node,
): Recurrence {
  const base = cases.find((c) => Array.isArray(c.result))?.result
  need(base && Array.isArray(base), fn, 'No finite return rule', 'EXPANSION_LIMIT')
  const indices = Array.from({ length: arity }, (_, i) => i)
  const step = cases.find((c) => !Array.isArray(c.result))?.result
  need(step && !Array.isArray(step), fn, 'Expected a recursive step', 'EXPANSION_LIMIT')
  const same = (x: IR, i: number) => x[0] === 'var' && x[1] === i
  const dec = indices.find((i) => {
    const a = step.args[i]
    return a[0] === '-' && same(a[1], i) && a[2][0] === 'int' && a[2][1] === '1'
  })
  const rank = dec ?? indices.find((i) => !same(step.args[i], i)) ?? -1
  need(rank >= 0, fn, 'No changing argument for induction', 'EXPANSION_LIMIT')
  // For a countdown, try a closed form for a constant-stride accumulator.
  // Incorrect guesses fail the generated base/step equations in Lean.
  let summary = base
  if (dec !== undefined && !boolean) {
    const x: IR = ['var', dec]
    const triangular: IR = ite(['>', x, zero], ['/', ['*', x, ['+', x, int(1)]], int(2)], zero)
    if (step.add && same(step.add, dec)) summary = ['+', base, triangular]
    if (step.add && step.add[0] === 'int')
      summary = ['+', base, ['*', ite(['>', x, zero], x, zero), step.add]]
    if (base[0] === 'var') {
      const update = step.args[base[1]]
      if (update[0] === '+' && same(update[1], base[1]) && same(update[2], dec))
        summary = ['+', base, triangular]
    }
  }
  if (dec !== undefined && base[0] === 'var') {
    const x: IR = ['var', dec],
      positive: IR = ['>', x, zero]
    const next = step.args[base[1]]
    if (base[1] === dec) summary = ite(positive, zero, x)
    else if ((next[0] === '+' || next[0] === '-') && same(next[1], base[1]) && next[2][0] === 'int') {
      summary = [next[0], base, ['*', ite(positive, x, zero), next[2]]]
    }
  }
  return { arity, rank, summary, safety, cases, boolean }
}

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
