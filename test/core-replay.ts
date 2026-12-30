// Run in a fresh Node process. The project loader has already gone away,
// and no compiler object or cached module can help reconstruct the proof.
import { registerHooks } from 'node:module'
import { join } from 'node:path'
import { readFileSync, readdirSync } from 'node:fs'
import assert from 'node:assert/strict'

const artifacts = process.argv[2]
assert.ok(artifacts)
registerHooks({
  resolve(specifier, ctx, next) {
    assert.doesNotMatch(specifier, /^(?:typescript|@scriptc\/compiler|tsc-ts)(?:\/|$)/)
    const resolved = next(specifier, ctx)
    assert.doesNotMatch(
      resolved.url,
      /\/(lowering|legacy|node_modules\/(?:typescript|@scriptc|tsc-ts))\/|\/(frontend|project|types)\.js$/,
    )
    return resolved
  },
})
for (const dir of ['core', 'proof']) {
  const base = new URL('../dist/' + dir + '/', import.meta.url)
  for (const name of readdirSync(base)) if (name.endsWith('.js')) await import(new URL(name, base).href)
}
const { validate } = await import('../dist/core/validate.js')
const { plan } = await import('../dist/proof/plan.js')
const { compilePlan } = await import('../dist/proof/compile.js')
const { manifest } = await import('../dist/proof/manifest.js')
const { proofs } = JSON.parse(readFileSync(join(artifacts, 'report.json'), 'utf8'))
assert.ok(proofs.length)
function file(i: number, suffix: string) {
  return readFileSync(join(artifacts, 'F' + i + '.' + suffix), 'utf8')
}
for (let i = 0; i < proofs.length; i++) {
  const saved = JSON.parse(file(i, 'core.json'))
  assert.ok(!('frontend' in proofs[i]))
  const u = validate(saved.checked.unit)
  assert.equal(u.coreDigest, saved.checked.coreDigest)
  assert.equal(u.coreDigest, proofs[i].coreDigest)
  const p = plan(u, saved.kind, saved.translation, saved.maxLive, saved.scope)
  assert.deepEqual(JSON.parse(JSON.stringify(p)), saved)
  const ir = compilePlan(p, proofs[i].strategy === 'certificate')
  assert.ok(ir)
  const { schema, ...original } = JSON.parse(file(i, 'ir.json'))
  assert.deepEqual(JSON.parse(JSON.stringify(ir)), original)
  const audit = JSON.parse(file(i, 'audit.json'))
  const { bundle } = manifest(
    ir,
    i,
    file(i, 'lean'),
    audit.checked.map((x: { theorem: string }) => x.theorem),
    proofs[i].status,
    p,
    saved.scope.interval,
  )
  assert.equal(bundle.coreDigest, proofs[i].coreDigest)
  assert.equal(bundle.sourceDigest, audit.sourceDigest)
  assert.deepEqual(JSON.parse(JSON.stringify(bundle)), JSON.parse(file(i, 'bundle.json')))
}
