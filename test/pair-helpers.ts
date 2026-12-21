import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { mkdirSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { dirname, join } from 'node:path'
import { test } from 'node:test'
import { verify, type Proof } from '../dist/index.js'
import { auditOutput } from '../dist/lean.js'

export const core = readFileSync(new URL('../formal/Core.lean', import.meta.url), 'utf8')
export function kernel(file: string, program: string, names: string[]) {
  writeFileSync(file, program)
  let log: string
  try {
    log = execFileSync(process.env.TS2LEAN_LEAN || 'lean', ['-DwarningAsError=true', file], {
      encoding: 'utf8',
      timeout: 30000,
      stdio: 'pipe',
    })
  } catch (e) {
    throw Error(file + '\n' + (e as { stdout: string }).stdout, { cause: e })
  }
  assert.equal(auditOutput(log, names), null, log)
}

type Files = Record<string, string>
export function fixture(source: string, files: Files = {}) {
  const dir = mkdtempSync(join(tmpdir(), 'ts2lean-pair-'))
  const main = join(dir, 'main.ts')
  const project = join(dir, 'tsconfig.json')
  writeFileSync(
    project,
    JSON.stringify({
      compilerOptions: { target: 'es2022', module: 'nodenext', strict: true, types: [], noEmit: true },
      include: ['*.ts'],
    }),
  )
  for (const [name, body] of Object.entries({ ...files, 'main.ts': source })) {
    const path = join(dir, name)
    mkdirSync(dirname(path), { recursive: true })
    writeFileSync(path, body)
  }
  return { project, files: [main] }
}

export function checked(p: Proof) {
  assert.equal(p.status, 'verified', p.id + ' ' + JSON.stringify(p.diagnostic)?.slice(0, 650))
  assert.ok(p.theorems?.length, p.id)
  assert.equal(auditOutput(readFileSync(p.log!, 'utf8'), p.theorems), null)
}

export function failedGoal(p: Proof) {
  assert.equal(p.status, 'unknown', JSON.stringify(p.diagnostic)?.slice(0, 450))
  const log = readFileSync(p.log!, 'utf8')
  // Lean may print sorryAx during error recovery for a failed declaration.
  // Never reuse that declaration in the separate refutation file.
  assert.equal(
    p.diagnostic?.code,
    log.includes('sorryAx') ? 'FORBIDDEN_AXIOM' : 'LEAN_FAILED',
    log.slice(0, 500),
  )
  assert.doesNotMatch(readFileSync(p.leanFile!, 'utf8'), /\b(sorry|admit|axiom|sorryAx)\b/)
  const errors = log.split('\n').filter((l) => l.includes('error:'))
  assert.ok(
    errors.length &&
      errors.every((l) =>
        /error: (`grind` failed|Tactic `assumption` failed|simp_all made no progress|unsolved goals|omega could not prove|tactic 'decide' proved)/i.test(
          l,
        ),
      ),
    errors.join('\n'),
  )
  assert.doesNotMatch(log, /timeout|maximum recursion depth|heartbeats/i)
}

// Prove the negative case separately, specializing the actual generated
// proposition at a concrete input. A tactic failure alone is insufficient.
// Keep any inductive definitions, never the failed proof or its recovery axioms.
function refute(p: Proof, witness: string, proof?: string) {
  failedGoal(p)
  const ir = JSON.parse(readFileSync(p.leanFile!.replace(/\.lean$/, '.ir.json'), 'utf8')) as {
    declarations: string[]
  }
  const declarations = ir.declarations
  const goal = declarations.at(-1)!
  const header = goal.split(' := by\n')[0]
  const parts = /^theorem (?:goal\d+|structural) (.+\)) : (\(.+\))$/.exec(header)
  assert.ok(parts, header)
  const tree = header.startsWith('theorem structural')
  const definitions = declarations
    .slice(0, -1)
    .filter((x) => x.startsWith('inductive '))
    .join('\n')
  const program = `import Std
set_option autoImplicit false
${definitions}
theorem refuted : ¬ (∀ ${parts[1]}, ${parts[2]}) := by
  intro h
  specialize h ${witness}
  ${proof ?? (tree ? 'simp [fold] at h' : 'first | exact (by decide : ¬ _) h | (simp at h <;> grind) | grind')}
#print axioms refuted
`
  kernel(join(dirname(p.leanFile!), 'refute.lean'), program, ['refuted'])
}

type Expect =
  | { input: string; proof?: string }
  | { violation: string; inspect?: (p: Proof) => void }
  | { reject: 'unsupported' | 'invalid' | 'unknown' | 'vacuous'; code: string; message?: RegExp }
  | { obligation: RegExp; check: (p: Proof) => void }
const registered = new Set<string>()
export function pair(
  name: string,
  good: string,
  bad: string,
  expect: Expect,
  setup = '',
  files: Files = {},
  inspect?: (p: Proof) => void,
) {
  assert.match(name, /^P0-(0[1-9]|1[0-5]) /)
  assert.ok(!registered.has(name), name)
  registered.add(name)
  assert.notEqual(good, bad, name)
  test(name, async () => {
    const program = [setup, good.replaceAll('TARGET', 'positive'), bad.replaceAll('TARGET', 'negative')].join(
      '\n',
    )
    const r = await verify(fixture(program, files))
    const summary = JSON.stringify(r.diagnostics).slice(0, 700)
    assert.deepEqual(
      r.proofs.map((p) => p.id),
      ['main.ts#positive:business', 'main.ts#negative:business'],
      summary,
    )
    const [pos, neg] = r.proofs
    assert.equal(pos.status, 'verified', summary)
    assert.equal(r.diagnostics.length, 1, summary)
    checked(pos)
    inspect?.(pos)
    assert.equal(r.exitCode, 1, summary)
    assert.equal(r.ok, false)
    if ('input' in expect) refute(neg, expect.input, expect.proof)
    else if ('violation' in expect) {
      assert.equal(neg.status, 'counterexample', summary)
      assert.equal(neg.violation?.code, expect.violation)
      assert.ok(neg.witness)
      assert.ok(neg.theorems?.length)
      assert.equal(auditOutput(readFileSync(neg.log!, 'utf8'), neg.theorems), null)
      expect.inspect?.(neg)
    } else if ('reject' in expect) {
      assert.equal(neg.status, expect.reject, summary)
      const d = r.diagnostics.find((d) => d.proofId === neg.id)
      assert.equal(d?.code, expect.code, summary)
      if (expect.message) assert.match(d!.message, expect.message)
    } else {
      failedGoal(neg)
      assert.match(readFileSync(neg.leanFile!, 'utf8'), expect.obligation)
      expect.check(neg)
    }
  })
}

export function fn(params: string, post: string, body: string, tags = '', types = '') {
  return `/** ${tags}
 * @prove r => ${post} */
export function TARGET${types}(${params}){${body}}`
}
export const contract = { violation: 'CONTRACT_FAILED' }
export const frame = { violation: 'FRAME_VIOLATION' }
export const assertion = { violation: 'ASSERT_FAILED' }
export const invalid = { reject: 'invalid', code: 'INVALID_CONTRACT' } as const
export const unsupported = { reject: 'unsupported', code: 'UNSUPPORTED_EXPRESSION' } as const
