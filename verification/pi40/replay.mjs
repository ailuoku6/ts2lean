// Re-run Lean from the two Core sets. Never reuse the saved status, plan or proofs.
import assert from 'node:assert/strict'
import { readFile, mkdtemp, mkdir, writeFile } from 'node:fs/promises'
import { join, resolve } from 'node:path'
import { registerHooks } from 'node:module'
import { pathToFileURL } from 'node:url'

registerHooks({
  resolve(specifier, context, next) {
    assert.doesNotMatch(specifier, /^(?:typescript|@scriptc|@ts2lean\/compiler|node:worker_threads)/)
    const result = next(specifier, context)
    assert.doesNotMatch(result.url, /\/(?:compiler|lowering)\/|\/(?:project|provider)\.js$/)
    return result
  },
})
const { verifyCore } = await import(
  process.argv[2] ? pathToFileURL(resolve(process.argv[2])).href : 'ts2lean/core'
)
const root = import.meta.dirname
const read = async (file) => JSON.parse(await readFile(file, 'utf8'))
const links = await readFile(join(root, 'README.md'), 'utf8')
const runs = [...links.matchAll(/\]\((\.ts2lean\/runs\/run-[\w-]+)\/report\.json\)/g)]
assert.equal(runs.length, 2)
const parent = join(root, '.ts2lean', 'replay')
await mkdir(parent, { recursive: true })
const out = await mkdtemp(join(parent, 'batch-'))
const records = []
for (const [index, [, path]] of runs.entries()) {
  const source = join(root, path)
  const { proofs } = await read(join(source, 'report.json'))
  assert.equal(proofs.length, index ? 20 : 80)
  const pending = proofs.map((p, id) => ({ p, id }))
  async function check() {
    while (pending.length) {
      const { p, id } = pending.shift()
      const { checked } = await read(join(source, 'F' + id + '.core.json'))
      const result = await verifyCore(checked.unit, { out })
      const expected = p.id.endsWith('_before:business') ? 'counterexample' : 'verified'
      if (expected === 'verified') assert.ok(p.id.endsWith('_after:business'))
      assert.equal(result.status, expected, p.id)
      assert.equal(result.status, p.status, p.id)
      assert.equal(result.coreDigest, p.coreDigest, p.id)
      assert.deepEqual(result.witness, p.witness, p.id)
      const audit = await read(join(result.artifacts, 'F0.audit.json'))
      assert.equal(audit.evidence, 'fresh')
      assert.ok(audit.checked.length)
      records.push({
        id: p.id,
        status: result.status,
        coreDigest: result.coreDigest,
        artifacts: result.artifacts,
        theorems: audit.checked.length,
      })
    }
  }
  await Promise.all([check(), check()])
  console.log(path, proofs.length, 'fresh Lean checks')
}
records.sort((a, b) => a.id.localeCompare(b.id))
await writeFile(join(out, 'report.json'), JSON.stringify(records, null, 2) + '\n')
console.log(records.length, 'matching results in', out)
