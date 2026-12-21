import assert from 'node:assert/strict'
import { readFileSync, writeFileSync } from 'node:fs'
import { join, dirname } from 'node:path'
import { test } from 'node:test'
import { verify, type Proof } from '../dist/index.js'
import {
  pair,
  fn,
  checked,
  failedGoal,
  kernel,
  fixture,
  core,
  unsupported,
  invalid,
  assertion,
} from './pair-helpers.ts'

type Loop = {
  init?: string
  inv?: string
  rank?: string
  body?: string
  guard?: string
  exit?: string
  value?: string
  post?: string
}
function loop({
  init = 'let i=n',
  inv = 'i>=0n',
  rank = 'i',
  body = 'i--',
  guard = 'i>0n',
  exit = '',
  value = 'i',
  post = 'r===0n',
}: Loop) {
  return fn(
    'n:bigint',
    post,
    `
    ${init}
    /** @invariant ${inv}
     * @decreases ${rank} */
    while(${guard}){${body}}
    ${exit}
    return ${value}
  `,
    '@requires n>=0n',
  )
}

// The theorem emitted for a loop states existence of a run. A wrong annotation
// can invalidate wp even when execution would return the right answer. Refute
// precisely the wp premise at a concrete initial, step or exit state.
function loopPair(
  name: string,
  good: Loop,
  change: Loop,
  n: number,
  phase: 'init' | 'step' | 'exit',
  state = String(n),
) {
  const ok = loop(good),
    bad = loop({ ...good, ...change })
  pair('P0-07 ' + name, ok, bad, {
    obligation: /apply TsCore.sound/,
    check: (p) => {
      const src = readFileSync(p.leanFile!, 'utf8')
      const m = /theorem total (.+?) : ∃ t, TsCore.Runs (.+) t ∧ (.+) t := by/.exec(src)
      assert.ok(m)
      let depth = 0
      const end = m[2].split('').findIndex((c) => {
        if (c === '(') depth++
        if (c === ')') depth--
        return depth === 0
      })
      assert.ok(end > 0)
      const cmd = m[2].slice(0, end + 1),
        init = m[2].slice(end + 1).trim()
      const fail =
        phase === 'init'
          ? 'exact (by decide : ¬ _) h.1'
          : `have bad := h.2.${phase === 'step' ? 1 : 2} ${state} (by decide) (by decide)
  first | omega | grind`
      kernel(
        join(dirname(p.leanFile!), 'wp.lean'),
        core +
          `
theorem denied : ¬ (∀ ${m[1]}, TsCore.wp ${cmd} ${m[3]} ${init}) := by
  intro h
  specialize h ${n} (by decide)
  simp only [TsCore.wp] at h
  ${fail}
#print axioms denied
`,
        ['denied'],
      )
    },
  })
}
loopPair('initialization', {}, { init: 'let i=n-1n' }, 0, 'init')
loopPair('invariant preservation', {}, { body: 'i-=2n' }, 1, 'step')
loopPair('guard boundary', {}, { guard: 'i>=0n' }, 0, 'step')
loopPair('zero iteration exit', {}, { value: 'i+1n' }, 0, 'exit')
loopPair('strict descent', {}, { body: 'i=i' }, 1, 'step')
loopPair('rank increase', {}, { body: 'i++' }, 1, 'step')
loopPair('negative rank truncates to zero', {}, { rank: '-i' }, 1, 'step')
loopPair('prefix decrement', { body: '--i' }, { body: '++i' }, 1, 'step')
loopPair('assignment', { body: 'i=i-1n' }, { body: 'i=i+1n' }, 1, 'step')
loopPair('branch left', { body: 'if(i>1n)i-=2n;else i--' }, { body: 'if(i>1n)i+=2n;else i--' }, 2, 'step')
loopPair('branch right', { body: 'if(i>1n)i-=2n;else i--' }, { body: 'if(i>1n)i-=2n;else i++' }, 1, 'step')
loopPair('missing else is identity', { body: 'if(i>1n)i--; i--' }, { body: 'if(i>1n)i--' }, 1, 'step')
loopPair(
  'multiple invariants',
  { inv: 'i>=0n\n     * @invariant i<=n' },
  { inv: 'i>=0n\n     * @invariant i<n' },
  1,
  'init',
)
loopPair(
  'post-loop guard',
  { exit: '/** @assert i===0n */' },
  { exit: '/** @assert i>0n */' },
  1,
  'exit',
  '0',
)
loopPair(
  'second post-loop guard',
  { exit: '/** @assert i===0n\n     * @assert i<=0n */' },
  { exit: '/** @assert i===0n\n     * @assert i<0n */' },
  1,
  'exit',
  '0',
)
const registers = {
  init: 'let i=n, acc=0n',
  inv: 'i>=0n && i+acc===n',
  body: 'i--;acc+=1n',
  value: 'acc',
  post: 'r===n',
}
loopPair('accumulator update', registers, { body: 'i--;acc-=1n' }, 1, 'step', '(1,0)')
loopPair(
  'register update order',
  { ...registers, body: 'i--;acc=n-i' },
  { body: 'acc=n-i;i--' },
  1,
  'step',
  '(1,0)',
)
loopPair(
  'third register projection',
  {
    init: 'let i=n,step=1n,acc=0n',
    inv: 'i>=0n && i+acc===n && step===1n',
    body: 'i-=step;acc+=step',
    value: 'acc',
    post: 'r===n',
  },
  { value: 'step' },
  2,
  'exit',
  '(0,1,2)',
)
const basic = loop({})
for (const [reason, bad] of [
  ['missing rank', basic.replace('@decreases i', '')],
  ['missing invariant', basic.replace('@invariant i>=0n', '')],
  ['duplicate rank', basic.replace('@decreases i', '@decreases i\n * @decreases n')],
  ['nonregister write', loop({ body: 'n--' })],
  ['break', loop({ body: 'break' })],
  ['empty body', loop({ body: '' })],
  ['missing final return', basic.replace('return i', 'i++;return i')],
]) {
  pair('P0-07 reject ' + reason, basic, bad, unsupported)
}
pair('P0-07 reject boolean rank', basic, loop({ rank: 'i>0n' }), invalid)

const claim = (body: string) => fn('n:bigint', 'r===n', body)
const beforeReturn = (expr: string) => claim(`let x=n; x++\n/** @assert ${expr} */\nreturn n`)
pair('P0-08 intermediate value', beforeReturn('x>n'), beforeReturn('x>0n'), assertion)
pair(
  'P0-08 assertion before assignment',
  claim('let x=n\n/** @assert x===n */\nx++;return n'),
  claim('let x=n\n/** @assert x!==n */\nx++;return n'),
  assertion,
)
pair(
  'P0-08 assertion only on continuing paths',
  claim('if(n<=0n)return n\n/** @assert n>0n */\nreturn n'),
  claim('if(n<0n)return n\n/** @assert n>0n */\nreturn n'),
  assertion,
)
pair('P0-08 nonboolean assertion', beforeReturn('x>n'), beforeReturn('x'), invalid)
pair(
  'P0-08 nested assertion',
  beforeReturn('x>n'),
  claim('if(n>0n){\n/** @assert false */\nreturn n}\nreturn n'),
  { reject: 'unsupported', code: 'UNSUPPORTED_TARGET', message: /Nested/ },
)
const lemma = fn('n:bigint', 'r>=n', 'return n+1n', '@lemma')
pair('P0-08 lemma body', lemma, lemma.replace('n+1n', 'n-1n'), {
  obligation: /theorem f0_spec/,
  check: (p) => refuteLemma(p, 'f0'),
})
pair('P0-08 lemma requires a claim', lemma, lemma.replace('@prove r => r>=n', ''), invalid)

const lib = `/** @lemma
 * @requires n>=0n
 * @prove r=>r>=n */
export function inc(n:bigint):bigint{return n+1n}`
const caller = (body: string, pre = '@requires n>=0n') => fn('n:bigint', 'r>=n', 'return ' + body, pre)
const use = caller('raise(n)')
const callFailure = {
  obligation: /have fact0 := f0_spec/,
  check: (p: Proof) => refuteLemma(p, 'fact0', '(-1)'),
}
const local = "import {inc as raise} from './helper.js'"
const files = { 'helper.ts': lib }
pair('P0-09 caller precondition', use, caller('raise(n)', ''), callFailure, local, files)
pair(
  'P0-09 second call precondition',
  caller('raise(raise(n))'),
  caller('raise(raise(n)-100n)'),
  { obligation: /have fact1 := f0_spec/, check: (p) => refuteLemma(p, 'fact1') },
  local,
  files,
  (p) => assert.equal(p.dependencies?.length, 1),
)
pair(
  'P0-09 caller postcondition',
  use,
  caller('raise(n)-2n'),
  { obligation: /theorem f1_spec/, check: (p) => refuteLemma(p, 'f1') },
  local,
  files,
)
pair(
  'P0-09 explicit cyclic dependency',
  use,
  caller('a(n)'),
  { ...unsupported, message: /Recursive/ },
  local + "\nimport {a} from './cycle.js'",
  {
    ...files,
    'cycle.ts': `/** @lemma
 * @prove r=>r>=n */
export function a(n:bigint):bigint{return b(n)}
/** @lemma
 * @prove r=>r>=n */
export function b(n:bigint):bigint{return a(n)}`,
  },
)
pair(
  'P0-09 direct self recursion',
  lemma,
  lemma.replace('(n:bigint){return n+1n}', '(n:bigint):bigint{return TARGET(n)}'),
  { ...unsupported, message: /Recursive/ },
)
pair(
  'P0-09 unproved dependency',
  lemma,
  lemma.replace('n+1n', 'plain(n)'),
  { ...unsupported, message: /@lemma/ },
  'function plain(n:bigint){return n+1n}',
)
pair('P0-09 impossible precondition', lemma, lemma.replace('@lemma', '@lemma\n * @requires n>0n && n<0n'), {
  obligation: /f0_feasible/,
  check: (p) => refuteLemma(p, 'feasible'),
})
pair(
  'P0-10 declaration only',
  lemma,
  lemma.replace('n+1n', 'opaque(n)'),
  { ...unsupported, message: /implementation/ },
  "import {opaque} from './decl.js'",
  { 'decl.d.ts': '/** @lemma */ export declare function opaque(n:bigint):bigint' },
)
for (const [kind, source, path] of [
  ['relative', './helper.js', 'helper.ts'],
  ['npm', 'arith', 'node_modules/arith/index.ts'],
]) {
  test('P0-10 ' + kind + ' alias and body mutation', async () => {
    const opts = fixture(`import {inc as raise} from '${source}'\n${use.replace('TARGET', 'call')}`, {
      [path]: lib,
    })
    const before = await verify(opts)
    assert.equal(before.coverage.selected, 1)
    checked(before.proofs[0])
    assert.ok(before.proofs[0].dependencies?.[0].replaceAll('\\', '/').includes(path + '#'))
    writeFileSync(join(dirname(opts.project), path), lib.replace('n+1n', 'n-1n'))
    const after = await verify(opts)
    assert.equal(after.coverage.verified, 0)
    failedGoal(after.proofs[0])
    refuteLemma(after.proofs[0], 'f0')
    assert.match(readFileSync(after.proofs[0].leanFile!, 'utf8'), /def f0 .+_x0 - /)
  })
}

// Isolate counterproofs from failed declarations. Use the extracted specs,
// argument expressions and function definitions, without importing any facts.
function refuteLemma(p: Proof, which: 'f0' | 'f1' | 'fact0' | 'fact1' | 'feasible', input = '0') {
  const src = readFileSync(p.leanFile!, 'utf8')
  const defs = src.match(/^def f\d+ .*$/gm)!.join('\n')
  function spec(id: string) {
    const match = new RegExp('theorem ' + id + '_spec \\(_x0 : Int\\) \\(_h : (.+?)\\) : (.+) := by').exec(
      src,
    )
    assert.ok(match)
    return { pre: match[1], post: match[2] }
  }
  let goal: string, script: string
  if (which === 'feasible') {
    const feasible = /theorem f0_feasible : (.+) := by/.exec(src)
    assert.ok(feasible)
    goal = feasible[1]
    script = 'omega'
  } else {
    const local = spec(which === 'f0' ? 'f0' : 'f1')
    let claim = local.post
    if (which.startsWith('fact')) {
      const arg = new RegExp('have ' + which + ' := f0_spec (.+) \\(by first').exec(src)
      assert.ok(arg)
      claim = spec('f0').pre.replaceAll('_x0', '(' + arg[1] + ')')
    }
    goal = `∀ _x0 : Int, ${local.pre} → ${claim}`
    script = `intro h; have bad := h ${input} (by decide); contradiction`
  }
  kernel(
    join(dirname(p.leanFile!), 'lemma.lean'),
    `import Std
set_option autoImplicit false
${defs}
theorem refuted : ¬ (${goal}) := by
  ${script}
#print axioms refuted
`,
    ['refuted'],
  )
}

pair(
  'P0-08 second assertion is enforced',
  beforeReturn('x>n\n * @assert x===n+1n'),
  beforeReturn('x>n\n * @assert x===n'),
  assertion,
)
pair(
  'P0-08 intermediate boolean expression',
  claim('const ok=n>=0n\n/** @assert iff(ok,n>=0n) */\nreturn n'),
  claim('const ok=n>=0n\n/** @assert iff(ok,n>0n) */\nreturn n'),
  assertion,
)
pair(
  'P0-09 single precondition witness at one',
  lemma.replace('@lemma', '@lemma\n * @requires n===1n'),
  lemma.replace('@lemma', '@lemma\n * @requires n===1n').replace('n+1n', 'n-1n'),
  { obligation: /theorem f0_spec/, check: (p) => refuteLemma(p, 'f0', '1') },
)
pair(
  'P0-09 zero argument lemma',
  fn('', 'r===1n', 'return 1n', '@lemma'),
  fn('', 'r===1n', 'return 0n', '@lemma'),
  {
    obligation: /theorem f0_spec/,
    check: (p) => {
      const src = readFileSync(p.leanFile!, 'utf8')
      const def = /^def f0 .*$/m.exec(src)
      const goal = /theorem f0_spec +\(_h : True\) : (.*) := by/.exec(src)
      assert.ok(def && goal)
      kernel(
        join(dirname(p.leanFile!), 'zero.lean'),
        `import Std
${def[0]}
theorem refuted : ¬ (${goal[1]}) := by decide
#print axioms refuted
`,
        ['refuted'],
      )
    },
  },
)
pair(
  'P0-09 expansion limit',
  lemma,
  lemma.replace(
    'return n+1n',
    Array.from(
      { length: 25 },
      (_, i) => 'const x' + i + '=' + (i ? 'x' + (i - 1) + '+x' + (i - 1) : 'n'),
    ).join('\n') + '\nreturn x24',
  ),
  { reject: 'unknown', code: 'EXPANSION_LIMIT', message: /Structural term too large/ },
)
pair('P0-09 non-bigint parameters', lemma, fn('n:string', 'r===n', 'return n', '@lemma'), {
  ...unsupported,
  message: /must be bigint/,
})
pair('P0-09 reject mixed strategy', basic, basic.replace('@requires', '@lemma\n * @requires'), {
  ...unsupported,
  message: /modular lemma/,
})
