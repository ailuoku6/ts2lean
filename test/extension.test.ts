import { test } from 'node:test'
import assert from 'node:assert/strict'
import { mkdtempSync, readFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { createHash } from 'node:crypto'
import { defineRules, verifyModelRules, type ExtensionOptions } from '../dist/index.js'
import { auditOutput } from '../dist/lean.js'

const out = mkdtempSync(join(tmpdir(), 'ts2lean-extension-'))
function library(source: string, names: string[], options: ExtensionOptions = {}) {
  return verifyModelRules(
    {
      apiVersion: 1,
      id: 'example.counter',
      mode: 'model',
      rules: [
        {
          kind: 'library',
          id: 'counter',
          sha256: createHash('sha256').update(source).digest('hex'),
          theorems: names,
        },
      ],
    },
    { out, ...options, library: { source, model: ['Natural-number counter with a fixed increment'] } },
  )
}
function counter(delta: number, options?: ExtensionOptions) {
  return library(
    `namespace Counter
def next (x : Nat) := x + ${delta}
theorem grows (x : Nat) : next x > x := by unfold next; omega
end Counter`,
    ['Counter.grows'],
    options,
  )
}
test('trusted library derives a local theorem and rejects a changed transition', async () => {
  const good = await counter(1)
  assert.equal(good.status, 'verified', good.diagnostic?.message)
  assert.deepEqual(JSON.parse(readFileSync(join(good.artifacts, 'report.json'), 'utf8')), good)
  assert.match(readFileSync(good.log!, 'utf8'), /'Counter.grows'/)
  const bad = await counter(0)
  assert.notEqual(bad.artifacts, good.artifacts)
  assert.equal(bad.status, 'unknown')
  assert.equal(bad.diagnostic?.code, 'LEAN_FAILED')
  assert(!bad.rules?.ok)
})
test('emission does not certify and missing Lean cannot pass', async () => {
  const opts = { out, lean: join(out, 'missing') }
  const emitted = await counter(1, { ...opts, command: 'emit' })
  assert.equal(emitted.status, 'emitted')
  assert.match(readFileSync(emitted.leanFile, 'utf8'), /#print axioms Counter.grows/)
  assert.equal((await counter(1, opts)).status, 'unavailable')
})
function custom(source: string, ...names: string[]) {
  return library(source, names)
}
test('model declarations cannot contain executable callbacks or precomputed verdicts', () => {
  const data = {
    apiVersion: 1,
    mode: 'model',
    id: 'sample',
    rules: [{ kind: 'capacity', id: 'cap', limit: 1, guarded: true }],
  }
  for (const extra of [{ apiVersion: 2 }, { generate: () => {} }, { status: 'verified' }])
    assert.throws(() => defineRules({ ...data, ...extra } as never))
})
test('non-local names and definitions cannot satisfy obligations', async () => {
  for (const [source, name] of [
    ['def flag := true', 'flag'],
    ['def flag := true', 'Nat.add_comm'],
    ['def flag := true', 'missing'],
  ])
    assert.equal((await custom(source, name)).status, 'unknown')
})
test('bad metadata, escapes and repeated audit lines are rejected', async () => {
  const proof = 'theorem valid : True := by trivial'
  await assert.rejects(custom(proof), /list length/)
  await assert.rejects(custom(proof, 'valid', 'valid'), /Invalid model rule/)
  await assert.rejects(custom(proof, 'valid\n#eval 2'), /Invalid model rule/)
  for (const source of [
    'axiom valid : False',
    'theorem valid : False := by sorry',
    proof + '\n#print axioms valid',
    'import Std\n' + proof,
  ])
    await assert.rejects(custom(source, 'valid'), /declarations/)
  const line = "'valid' does not depend on any axioms"
  assert.equal(auditOutput(line + '\n' + line, ['valid'])?.code, 'LEAN_OUTPUT')
  assert.equal(auditOutput("'valid' depends on axioms: [extra]", ['valid'])?.code, 'FORBIDDEN_AXIOM')
})
