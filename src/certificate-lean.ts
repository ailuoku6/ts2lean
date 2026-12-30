import type { Policy } from './core/program.js'
import { typeOf, domain, range, project, witness as sample } from './proof/layout.js'
import { candidate, precondition, type Definition, type Term } from './core/program.js'

const trace = (t: Extract<Term, { kind: 'region' }>) =>
  '[' + t.ops.map((op) => '.' + op.join(' ')).join(',') + ']'
// Two renderings. The source term retains strict argument evaluation and
// checked calls. No result is taken from the target when interpreting a call.
function source(t: Term): string {
  switch (t.kind) {
    case 'store':
    case 'entry':
    case 'address':
    case 'fold':
    case 'collection':
    case 'trace':
    case 'iterate':
    case 'assert':
    case 'math':
    case 'builtin':
      throw new Error('Unsupported translation model')
    case 'region':
      return '(.check (ownership ' + trace(t) + ') ' + source(t.body) + ')'
    case 'domain':
      return '(.val (decide (' + t.inputs.flatMap((i) => domain(t.sorts[i], 'x' + i)).join(' ∧ ') + ')))'
    case 'array':
    case 'record': {
      const refs = t.values.map((_, i) => 'p' + i)
      const packed =
        t.kind === 'record' ? '(' + refs.concat('()').join(',') + ')' : '[' + refs.join(',') + ']'
      return t.values.reduceRight(
        (body, a, i) =>
          '(.bind ' + source(a) + ' (fun (p' + i + ' : ' + typeOf(a.sort) + ') => ' + body + '))',
        '(.val ' + packed + ')',
      )
    }
    case 'field':
      return '(.bind ' + source(t.a) + ' (fun obj => .val obj' + project(t.i) + '))'
    case 'length':
      return '(.bind ' + source(t.a) + ' (fun xs => .val (Int.ofNat xs.length)))'
    case 'read':
      return (
        '(.bind ' +
        source(t.a) +
        ' (fun xs => .bind ' +
        source(t.index) +
        ' (fun idx => .check (decide (0 ≤ idx ∧ idx < Int.ofNat xs.length)) (.val (xs[idx.toNat]?.getD ' +
        sample(t.sort, 0) +
        ')))))'
      )
    case 'settle':
      return (
        '(.bind ' +
        source(t.a) +
        ' (fun settled => tsAwait settled (fun ' +
        t.name +
        ' => ' +
        source(t.yes) +
        ') ' +
        source(t.no) +
        '))'
      )
    case 'literal':
      return `(.val (${t.text} : ${typeOf(t.sort)}))`
    case 'variable':
      return `(.val ${t.text})`
    case 'binary': {
      if (t.op === '!==') return `(.branch ${source({ ...t, op: '===' })} (.val false) (.val true))`
      const a = source(t.a),
        b = source(t.b)
      const op: Record<string, string> = {
        '+': 'add',
        '-': 'sub',
        '*': 'mul',
        '/': 'div',
        '%': 'rem',
        '<': 'lt',
        '<=': 'le',
        '>': 'gt',
        '>=': 'ge',
        '===': t.a.sort === 'Bool' ? 'iffB' : 'eq',
      }
      const result = `(.bin .${op[t.op]} ${a} ${b})`
      if (t.sort !== 'Number') return result
      const exact = t.op === '/' ? 'Int.tmod left right = 0 ∧ ' : ''
      return `(.bind ${a} (fun left => .bind ${b} (fun right => .bind (.bin .${op[t.op]} (.val left) (.val right)) (fun z => .check (decide (${exact}${range('z')})) (.val z)))))`
    }
    case 'if':
      return `(.branch ${source(t.test)} ${source(t.yes)} ${source(t.no)})`
    case 'let':
      return `(.bind ${source(t.arg)} (fun (${t.name} : ${typeOf(t.arg.sort)}) => ${source(t.body)}))`
    case 'call': {
      const refs = t.args.map((_, i) => 'a' + i).join(' ')
      return t.args.reduceRight(
        (s, arg, i) => `(.bind ${source(arg)} (fun (a${i} : ${typeOf(arg.sort)}) => ${s}))`,
        `(${t.callee}_call ${refs})`,
      )
    }
  }
}

function native(t: Term): string {
  switch (t.kind) {
    case 'store':
    case 'entry':
    case 'address':
    case 'fold':
    case 'collection':
    case 'trace':
    case 'iterate':
    case 'assert':
    case 'math':
    case 'builtin':
      throw new Error('Unsupported translation model')
    case 'region':
      return native(t.body)
    case 'domain':
      return '(decide (' + t.inputs.flatMap((i) => domain(t.sorts[i], 'x' + i)).join(' ∧ ') + '))'
    case 'array':
      return '[' + t.values.map(native).join(',') + ']'
    case 'record':
      return '(' + t.values.map(native).concat('()').join(',') + ')'
    case 'field':
      return '(' + native(t.a) + ')' + project(t.i)
    case 'length':
      return '(Int.ofNat (' + native(t.a) + ').length)'
    case 'read':
      return '((' + native(t.a) + ')[(' + native(t.index) + ').toNat]?.getD ' + sample(t.sort, 0) + ')'
    case 'settle':
      return (
        '(match ' +
        native(t.a) +
        ' with | some ' +
        t.name +
        ' => ' +
        native(t.yes) +
        ' | none => ' +
        native(t.no) +
        ')'
      )
    case 'literal':
      return t.sort === 'Bool' ? t.text : `(${t.text} : Int)`
    case 'variable':
      return t.text
    case 'binary': {
      const a = native(t.a),
        b = native(t.b)
      switch (t.op) {
        case '+':
        case '-':
        case '*':
          return `(${a} ${t.op} ${b})`
        case '/':
          return `(Int.tdiv ${a} ${b})`
        case '%':
          return `(Int.tmod ${a} ${b})`
        case '<':
        case '>':
        case '<=':
        case '>=':
          return `(decide (${a} ${t.op} ${b}))`
        case '===':
          return `(decide (${a} = ${b}))`
        case '!==':
          return `(if decide (${a} = ${b}) then false else true)`
        default:
          throw Error('Unexpected operator')
      }
    }
    case 'if':
      return `(if ${native(t.test)} then ${native(t.yes)} else ${native(t.no)})`
    case 'let':
      return `(let ${t.name} := ${native(t.arg)}; ${native(t.body)})`
    case 'call':
      return `(${t.callee} ${t.args.map(native).join(' ')})`
  }
}

// Instantiate previously proved summaries on actual arguments. Even a call
// under a branch supplies only an implication, never an unconditional fact.
function facts(term: Term, program: Definition[], out: string[], lets = ''): void {
  const go = (t: Term) => facts(t, program, out, lets)
  switch (term.kind) {
    case 'record':
    case 'array':
      term.values.forEach(go)
      break
    case 'read':
      go(term.index)
      go(term.a)
      break
    case 'field':
    case 'length':
      go(term.a)
      break
    case 'let':
      go(term.arg)
      facts(term.body, program, out, lets + `let ${term.name} := ${native(term.arg)}; `)
      break
    case 'if':
      go(term.test)
      go(term.yes)
      go(term.no)
      break
    case 'binary':
      go(term.a)
      go(term.b)
      break
    case 'call': {
      term.args.forEach(go)
      const child = program.find((d) => d.id === term.callee)!
      const args = term.args.map(native).join(' ')
      child.posts.forEach((_, i) =>
        out.push(`have fact${out.length} := (${lets}${child.id}_spec${i} ${args})`),
      )
      break
    }
  }
}

// Only generated binders, checked terms and fixed constructors enter Lean.
function policyTree(p: Policy, ty: string): string {
  const leaf = (t: Term) => '(fun (result : ' + ty + ') => ' + source(t) + ')'
  switch (p.kind) {
    case 'test':
      return '(.test ' + leaf(p.atom) + ')'
    case 'all':
    case 'any':
      return p.items
        .map((x) => policyTree(x, ty))
        .reduceRight(
          (right, left) => '(.' + (p.kind === 'all' ? 'both' : 'either') + ' ' + left + ' ' + right + ')',
        )
    case 'when':
      return '(.guarded ' + leaf(p.guard) + ' ' + policyTree(p.then, ty) + ')'
    case 'forall':
    case 'exists':
      return (
        '(.' +
        (p.kind === 'forall' ? 'every' : 'witness') +
        ' (fun (' +
        p.name +
        ' : ' +
        p.type +
        ') => ' +
        policyTree(p.body, ty) +
        '))'
      )
  }
}

export function generateProofs(program: Definition[], proofs: Map<string, string>) {
  const declarations = [
    'open TsCert',
    'set_option linter.unusedVariables false',
    'set_option linter.unusedSimpArgs false',
    'set_option maxRecDepth 4096',
  ]
  const theoremNames: string[] = []
  const theorem = (name: string, goal: string, proof: string) => {
    declarations.push(
      `theorem ${name} ${goal} := by\n  ${proof.replaceAll('\n', '\n  ')}\n#print axioms ${name}`,
    )
    theoremNames.push(name)
  }
  const rules = ['safe', 'value', 'Op.ready', 'Op.apply', 'tsAwait']
  const summaries: string[] = []
  const functions: string[] = []
  for (const d of program) {
    // Printed Lean is tied to the exact input snapshot used for this definition.
    declarations.push('-- ' + d.id + ' source SHA-256 ' + d.sha256)
    const f = d.id,
      ty = typeOf(d.body.sort),
      value = d.iteration ? candidate(d)! : d.body
    const bind = d.args.map((a, i) => `(x${i} : ${typeOf(a)})`).join(' ')
    const args = d.args.map((_, i) => 'x' + i).join(' ')
    const pre = `(${f}_pre ${args})`,
      src = `(${f}_src ${args})`,
      fn = `(${f} ${args})`
    const hp = `(h : ${pre} = true)`
    const define = (name: string, t: Term, extra = '') => {
      declarations.push(
        `def ${name}_src ${bind} ${extra} : Expr ${typeOf(t.sort)} := ${source(t)}`,
        `def ${name} ${bind} ${extra} : ${typeOf(t.sort)} := ${native(t)}`,
      )
    }
    const predicate = precondition(d)
    define(f + '_pre', predicate)
    if (!d.iteration) define(f, d.body)
    d.posts.forEach((post, i) => define(f + '_post' + i, post.term, `(result : ${ty})`))
    const cases = d.args
      .map((s, i) => (typeof s === 'object' && 'promise' in s ? 'cases x' + i : undefined))
      .filter(Boolean)
      .join(' <;> ')
    const hints: string[] = []
    const auto = (terms: Term[], defs: string[], script?: string) => {
      const lines: string[] = [...hints]
      for (const t of terms) facts(t, program, lines)
      if (script)
        return [...lines, 'simp only [' + [...defs, ...summaries].join(', ') + '] at *', script].join('\n')
      const simp = [...defs, ...summaries, ...rules, 'Int.tdiv_mul_add_tmod', 'Int.mul_tdiv_add_tmod'].join(
        ', ',
      )
      const finish = 'first | rfl | assumption | decide | apply square_nonneg | omega | grind'
      const expand = functions.length
        ? `\n| (simp [${[simp, ...functions].join(', ')}] at * <;> (${finish}))`
        : ''
      return [
        ...lines,
        cases
          ? cases + ' <;> (simp [' + simp + '] at * <;> (' + finish + '))'
          : `first\n| (simp [${simp}] at * <;> (${finish}))${expand}`,
      ]
        .filter(Boolean)
        .join('\n')
    }
    const preSrc = `(${f}_pre_src ${args})`
    theorem(f + '_pre_safe', `${bind} : safe ${preSrc}`, auto([predicate], [f + '_pre_src']))
    theorem(
      f + '_pre_link',
      `${bind} : run ${preSrc} = some ${pre}`,
      `exact link _ _ (${f}_pre_safe ${args}) rfl`,
    )
    if (d.args.length) {
      const witness = (i: number) => d.args.map((a) => sample(a, i)).join(', ')
      theorem(
        f + '_feasible',
        `: ∃ ${bind}, ${pre} = true`,
        `first\n| exact ⟨${witness(0)}, by decide⟩\n| exact ⟨${witness(1)}, by decide⟩\n| (simp [${[f + '_pre', ...functions].join(', ')}] <;> first | omega | grind)`,
      )
    } else theorem(f + '_feasible', `: ${pre} = true`, 'decide')
    for (const [i, b] of (d.products ?? []).entries()) {
      const name = f + '_bounds' + i
      const range = (idx: number) => `(${b.min} ≤ x${idx} ∧ x${idx} ≤ ${b.max})`
      theorem(
        name,
        `${bind} ${hp} : ${range(b.left)} ∧ ${range(b.right)}`,
        auto([predicate], [f + '_pre', ...functions]),
      )
      hints.push(
        `have product${i} := RuleCert.product_range x${b.left} x${b.right} (${b.min}) (${b.max}) (${name} ${args} h).1 (${name} ${args} h).2`,
      )
    }
    if (d.iteration) {
      const it = d.iteration
      if (it.infer) throw Error('Inferred recurrences have no translation certificate')
      const wrap = (t: Term) => '(fun (state : Int) => ' + source(t) + ')'
      const start = source(it.start),
        guard = wrap(it.guard),
        step = wrap(it.step),
        exit = wrap(d.body)
      const rank = '(fun (state : Int) => (' + native(it.rank) + ').toNat)'
      const domain = it.start.sort === 'Number' ? range('state') + ' ∧ ' : ''
      const inv =
        '(fun (state : Int) => ' +
        domain +
        'safe ' +
        source(it.inv) +
        ' ∧ value ' +
        source(it.inv) +
        ' = true ∧ safe ' +
        source(it.rank) +
        ')'
      declarations.push(
        `def ${f}_src ${bind} : Expr ${ty} := .bind ${start} (fun state => iterateE ${guard} ${step} ${exit} (${rank} state) state)`,
        `def ${f} ${bind} : ${ty} := ${native(value)}`,
      )
      theorem(
        f + '_iteration',
        `${bind} ${hp} : run ${src} = some ${fn}`,
        `have hs : safe ${start} := by
  ${auto([it.start], [f + '_pre']).replaceAll('\n', '\n  ')}
unfold ${f}_src
rw [run, link _ _ hs rfl, Option.bind_some]
apply iterate_correct ${guard} ${step} ${exit} ${inv} ${rank} ${fn}
all_goals intros <;> simp [${[f, f + '_pre', ...rules, ...functions, ...summaries].join(', ')}] at * <;> first | rfl | omega | grind`,
      )
    }
    if (d.body.kind === 'region') {
      theorem(f + '_ownership', ': ownership ' + trace(d.body) + ' = true', 'decide')
      rules.push(f + '_ownership')
    }
    theorem(
      f + '_safe',
      `${bind} ${hp} : safe ${src}`,
      d.iteration
        ? `exact ((compile_correct _ _).mp (${f}_iteration ${args} h)).1`
        : auto([d.body], [f + '_src', f + '_pre']),
    )
    theorem(
      f + '_translation',
      `${bind} ${hp} : run ${src} = some ${fn}`,
      d.iteration
        ? `exact ${f}_iteration ${args} h`
        : cases
          ? `apply link _ _ (${f}_safe ${args} h)\n${cases} <;> rfl`
          : `exact link _ _ (${f}_safe ${args} h) rfl`,
    )
    d.posts.forEach(({ term }, i) => {
      const name = f + '_post' + i
      const post = `(${name} ${args} ${fn})`
      const postSrc = `(${name}_src ${args} ${fn})`
      const goal = `${bind} ${hp}`
      const defs = [f + '_pre', f]
      const scoped: Term = { kind: 'let', name: 'result', arg: value, body: term, sort: 'Bool' }
      theorem(name + '_safe', `${goal} : safe ${postSrc}`, auto([scoped], [name + '_src', ...defs]))
      theorem(
        name + '_link',
        `${goal} : run ${postSrc} = some ${post}`,
        `exact link _ _ (${name}_safe ${args} h) rfl`,
      )
      theorem(
        f + '_spec' + i,
        `${goal} : ${post} = true`,
        auto([scoped], [name, ...defs], proofs.get(d.key + '#' + i)),
      )
      theorem(
        f + '_correct' + i,
        `${bind} : Satisfies ${preSrc} ${src} (${name}_src ${args})`,
        `exact sound (${f}_pre_link ${args}) (${f}_translation ${args}) (${name}_link ${args}) (${f}_spec${i} ${args})`,
      )
      summaries.push(name)
    })
    if (d.policy) {
      const policy = '(' + f + '_policy ' + args + ')'
      declarations.push(
        'def ' +
          f +
          '_policy ' +
          bind +
          ' : RuleKernel.Rule (' +
          ty +
          ' → Expr Bool) := ' +
          policyTree(d.policy, ty),
      )
      theorem(
        f + '_vc',
        bind +
          ' ' +
          hp +
          ' : RuleKernel.VC RuleCert.backend (RuleKernel.lower (fun p => p ' +
          fn +
          ') ' +
          policy +
          ')',
        auto(
          [],
          [
            f + '_policy',
            'RuleKernel.lower',
            'RuleKernel.VC',
            'RuleCert.backend',
            f + '_pre',
            f,
            ...functions,
          ],
        ),
      )
      theorem(
        f + '_checked',
        bind + ' : RuleCert.Checked ' + preSrc + ' ' + src + ' ' + policy,
        'exact RuleCert.checked (' +
          f +
          '_pre_link ' +
          args +
          ') (' +
          f +
          '_translation ' +
          args +
          ') (' +
          f +
          '_vc ' +
          args +
          ')',
      )
    }
    if (d.seed) {
      const st = typeOf(d.args[0]),
        ev = typeOf(d.args[1])
      const pred = `(fun (s : ${st}) => ∀ e : ${ev}, ${f}_pre s e = true)`
      const init = native(d.seed)
      const solve = `simp [${[f, f + '_pre', ...functions, ...rules, ...summaries].join(', ')}] at * <;> first | rfl | omega | grind`
      theorem(
        f + '_initial',
        `: run ${source(d.seed)} = some ${init} ∧ ${pred} ${init}`,
        `constructor
· apply link _ _ _ rfl
  ${solve}
· intro e
  ${solve}`,
      )
      theorem(
        f + '_invariant',
        `(events : List ${ev}) : replay ${f}_src ${init} events = some (events.foldl ${f} ${init}) ∧ ${pred} (events.foldl ${f} ${init})`,
        `apply replay_correct ${f}_src ${f} ${pred} _ _ _ ${f}_initial.2
intro s e h
constructor
· exact ${f}_translation s e (h e)
· intro next
  have prior := h e
  ${solve}`,
      )
      if (d.policy) {
        declarations.push(
          `def ${f}_history : Prop := ∀ events : List ${ev}, replay ${f}_src ${init} events = some (events.foldl ${f} ${init}) ∧ ${pred} (events.foldl ${f} ${init})`,
        )
        theorem(f + '_history_ok', ': ' + f + '_history', 'exact ' + f + '_invariant')
      }
    }
    if (d.iteration) continue
    declarations.push(`def ${f}_call ${bind} : Expr ${ty} := .bind ${preSrc} (fun ok => .check ok ${src})`)
    theorem(
      f + '_call_safe',
      `${bind} : safe (${f}_call ${args}) ↔ ${pre} = true`,
      `simp only [${f}_call, safe]\nchange (safe ${preSrc} ∧ ${pre} = true ∧ safe ${src}) ↔ _\nexact ⟨fun h => h.2.1, fun h => ⟨${f}_pre_safe ${args}, h, ${f}_safe ${args} h⟩⟩`,
    )
    theorem(
      f + '_call_value',
      `${bind} : value (${f}_call ${args}) = ${fn}`,
      cases ? cases + ' <;> rfl' : 'rfl',
    )
    rules.push(f + '_call_safe', f + '_call_value')
    summaries.push(f + '_pre')
    functions.push(f)
  }
  return { declarations, theoremNames }
}
