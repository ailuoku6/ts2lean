import { test } from 'node:test'
import assert from 'node:assert/strict'
import { mkdtempSync, readFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { verifyExtension, type ProofExtension } from '../dist/index.js'
import { auditOutput } from '../dist/lean.js'

const out = mkdtempSync(join(tmpdir(), 'ts2lean-extension-'))
const ext: ProofExtension<number> = {
  apiVersion: 1,
  id: 'example.counter',
  generate(delta) {
    if (!Number.isSafeInteger(delta) || delta < 0) throw Error('invalid transition')
    return {
      model: ['Natural-number counter with a fixed increment'],
      source: `namespace Counter
def next (x : Nat) := x + ${delta}
theorem grows (x : Nat) : next x > x := by unfold next; omega
end Counter`,
      obligations: [{ theorem: 'Counter.grows', origin: { file: 'counter.ts', line: 3, column: 1 } }],
    }
  },
}
test('trusted extension derives a local theorem and rejects a changed transition', async () => {
  const good = await verifyExtension(ext, 1, { out })
  assert.equal(good.status, 'verified', good.diagnostic?.message)
  assert.deepEqual(JSON.parse(readFileSync(join(good.artifacts, 'report.json'), 'utf8')), good)
  assert.match(readFileSync(good.log!, 'utf8'), /'Counter.grows'/)
  const bad = await verifyExtension(ext, 0, { out })
  assert.notEqual(bad.artifacts, good.artifacts)
  assert.equal(bad.status, 'unknown')
  assert.equal(bad.diagnostic?.code, 'LEAN_FAILED')
  await assert.rejects(verifyExtension(ext, -1, { out }), /invalid transition/)
})
test('emission does not certify and missing Lean cannot pass', async () => {
  const opts = { out, lean: join(out, 'missing') }
  const emitted = await verifyExtension(ext, 1, { ...opts, command: 'emit' })
  assert.equal(emitted.status, 'emitted')
  assert.match(readFileSync(emitted.leanFile, 'utf8'), /#print axioms Counter.grows/)
  assert.equal((await verifyExtension(ext, 1, opts)).status, 'unavailable')
})
function custom(source: string, ...names: string[]) {
  return verifyExtension(
    {
      ...ext,
      generate: () => ({
        source,
        model: ['Example'],
        obligations: names.map((theorem) => ({ theorem })),
        status: 'verified',
      }),
    },
    1,
    { out },
  )
}
test('untrusted status, non-local names and definitions cannot satisfy obligations', async () => {
  for (const [source, name] of [
    ['def flag := true', 'flag'],
    ['def flag := true', 'Nat.add_comm'],
    ['def flag := true', 'missing'],
  ])
    assert.equal((await custom(source, name)).status, 'unknown')
})
test('bad metadata, escapes and repeated audit lines are rejected', async () => {
  const proof = 'theorem valid : True := by trivial'
  await assert.rejects(verifyExtension({ ...ext, apiVersion: 2 as 1 }, 1, { out }), /version/)
  await assert.rejects(custom(proof), /Empty/)
  await assert.rejects(custom(proof, 'valid', 'valid'), /unique/)
  await assert.rejects(custom(proof, 'valid\n#eval 2'), /unique/)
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
