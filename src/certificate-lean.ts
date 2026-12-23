import type { Definition, Term } from './certify.js'

// Two renderings. The source term retains strict argument evaluation and
// checked calls. No result is taken from the target when interpreting a call.
function source(t: Term): string {
  switch (t.kind) {
    case 'literal':
      return `(.val (${t.text} : ${t.sort}))`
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
      return `(.bin .${op[t.op]} ${a} ${b})`
    }
    case 'if':
      return `(.branch ${source(t.test)} ${source(t.yes)} ${source(t.no)})`
    case 'let':
      return `(.bind ${source(t.arg)} (fun (${t.name} : ${t.arg.sort}) => ${source(t.body)}))`
    case 'call': {
      const refs = t.args.map((_, i) => 'a' + i).join(' ')
      return t.args.reduceRight(
        (s, arg, i) => `(.bind ${source(arg)} (fun (a${i} : ${arg.sort}) => ${s}))`,
        `(${t.callee}_call ${refs})`,
      )
    }
  }
}

function native(t: Term): string {
  switch (t.kind) {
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
  const rules = ['safe', 'value', 'Op.ready', 'Op.apply']
  const summaries: string[] = []
  const functions: string[] = []
  for (const d of program) {
    // Printed Lean is tied to the exact input snapshot used for this definition.
    declarations.push('-- ' + d.id + ' source SHA-256 ' + d.sha256)
    const f = d.id,
      ty = d.body.sort
    const bind = d.args.map((a, i) => `(x${i} : ${a})`).join(' ')
    const args = d.args.map((_, i) => 'x' + i).join(' ')
    const pre = `(${f}_pre ${args})`,
      src = `(${f}_src ${args})`,
      fn = `(${f} ${args})`
    const hp = `(h : ${pre} = true)`
    const define = (name: string, t: Term, extra = '') => {
      declarations.push(
        `def ${name}_src ${bind} ${extra} : Expr ${t.sort} := ${source(t)}`,
        `def ${name} ${bind} ${extra} : ${t.sort} := ${native(t)}`,
      )
    }
    define(f + '_pre', d.pre)
    define(f, d.body)
    d.posts.forEach((post, i) => define(f + '_post' + i, post.term, `(result : ${ty})`))
    const auto = (terms: Term[], defs: string[], script?: string) => {
      const lines: string[] = []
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
      return [...lines, `first\n| (simp [${simp}] at * <;> (${finish}))${expand}`].filter(Boolean).join('\n')
    }
    const preSrc = `(${f}_pre_src ${args})`
    theorem(f + '_pre_safe', `${bind} : safe ${preSrc}`, auto([d.pre], [f + '_pre_src']))
    theorem(
      f + '_pre_link',
      `${bind} : run ${preSrc} = some ${pre}`,
      `exact link _ _ (${f}_pre_safe ${args}) rfl`,
    )
    if (d.args.length) {
      const witness = (i: number) =>
        d.args.map((a) => (a === 'Int' ? String(i) : i ? 'true' : 'false')).join(', ')
      theorem(
        f + '_feasible',
        `: ∃ ${bind}, ${pre} = true`,
        `first\n| exact ⟨${witness(0)}, by decide⟩\n| exact ⟨${witness(1)}, by decide⟩\n| (simp [${[f + '_pre', ...functions].join(', ')}] <;> first | omega | grind)`,
      )
    } else theorem(f + '_feasible', `: ${pre} = true`, 'decide')
    theorem(f + '_safe', `${bind} ${hp} : safe ${src}`, auto([d.body], [f + '_src', f + '_pre']))
    theorem(
      f + '_translation',
      `${bind} ${hp} : run ${src} = some ${fn}`,
      `exact link _ _ (${f}_safe ${args} h) rfl`,
    )
    d.posts.forEach(({ term }, i) => {
      const name = f + '_post' + i
      const post = `(${name} ${args} ${fn})`
      const postSrc = `(${name}_src ${args} ${fn})`
      const goal = `${bind} ${hp}`
      const defs = [f + '_pre', f]
      const scoped: Term = { kind: 'let', name: 'result', arg: d.body, body: term, sort: 'Bool' }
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
    declarations.push(`def ${f}_call ${bind} : Expr ${ty} := .bind ${preSrc} (fun ok => .check ok ${src})`)
    theorem(
      f + '_call_safe',
      `${bind} : safe (${f}_call ${args}) ↔ ${pre} = true`,
      `simp only [${f}_call, safe]\nchange (safe ${preSrc} ∧ ${pre} = true ∧ safe ${src}) ↔ _\nexact ⟨fun h => h.2.1, fun h => ⟨${f}_pre_safe ${args}, h, ${f}_safe ${args} h⟩⟩`,
    )
    theorem(f + '_call_value', `${bind} : value (${f}_call ${args}) = ${fn}`, 'rfl')
    rules.push(f + '_call_safe', f + '_call_value')
    summaries.push(f + '_pre')
    functions.push(f)
  }
  return { declarations, theoremNames }
}
