import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { readFileSync, writeFileSync } from 'node:fs'
import { join, resolve, relative } from 'node:path'
import { cases, compare } from './runtime.mjs'

const root = import.meta.dirname
const read = (file) => JSON.parse(readFileSync(file, 'utf8'))
const hash = (file) => createHash('sha256').update(readFileSync(file)).digest('hex')
function run(program, args, allowed) {
  const r = spawnSync(process.execPath, [program, ...args], { encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 })
  if (!allowed.includes(r.status)) throw Error(r.error?.message ?? r.stderr)
  return JSON.parse(r.stdout)
}
const compilation = run(join(root, 'coverage.mjs'), [], [0])
const primaryOnly = !process.argv[2] || process.argv[2] === '--primary-only'
const reportFile = process.argv[primaryOnly ? 3 : 2]
const report = reportFile
  ? read(resolve(reportFile))
  : run(
      join(root, '../../dist/npm-cli.js'),
      ['check', '--project', join(root, 'tsconfig.json'), '--json'],
      [0, 1, 3],
    )
const local = (file) => relative(root, file).replaceAll('\\', '/')
const proofById = new Map(report.proofs.map((p) => [p.id, p]))
assert.equal(cases.length, 60)
assert.equal(new Set(cases.map((c) => c.commit)).size, 60)
assert.equal(new Set(cases.map((c) => c.name)).size, 60)
assert.equal(report.command, 'check')
assert.equal(report.project, join(root, 'tsconfig.json'))
assert.equal(report.proofs.length, 120)
assert.equal(proofById.size, 120)
const source = join(root, 'cases.ts')
const sourceDigest = hash(source)
let audited = 0,
  checked = 0
function audit(p, digest = sourceDigest) {
  if (!['verified', 'counterexample'].includes(p.status)) return
  const lean = p.leanFile
  const base = lean.slice(0, -5)
  const audit = read(base + '.audit.json')
  const bundle = read(base + '.bundle.json')
  const core = read(base + '.core.json')
  assert.equal(core.checked.unit.program.at(-1).sha256, digest)
  if (primaryOnly) {
    const solver = read(base + '.solver.json')
    assert.equal(solver.schema, 'ts2lean.solve/1')
    assert.equal(solver.coreDigest, p.coreDigest)
    assert.equal(solver.kind, p.status === 'verified' ? 'prove' : 'refute')
    const suffix = p.status === 'verified' ? 'feasible' : 'counterexample'
    assert.deepEqual(bundle.declarations.find((d) => d.formula?.suffix === suffix)?.formula.row, solver.row)
    assert.ok(solver.probes > 0 && solver.probes <= 4096)
  }
  assert.equal(audit.evidence, 'fresh')
  assert.equal(audit.sourceDigest, hash(lean))
  assert.equal(bundle.sourceDigest, audit.sourceDigest)
  assert.equal(bundle.coreDigest, p.coreDigest)
  assert.equal(core.checked.coreDigest, p.coreDigest)
  assert.equal(audit.outputDigest, hash(p.log))
  assert.ok(audit.checked.length > 0)
  assert.deepEqual(
    audit.checked.map((x) => x.theorem),
    p.theorems,
  )
  for (const t of audit.checked) {
    assert.ok(t.axioms.every((a) => ['propext', 'Classical.choice', 'Quot.sound'].includes(a)))
    audited++
  }
  checked++
}
const outcomes = cases.map((c, i) => {
  const proofs = ['before', 'after'].map((side) => {
    const p = proofById.get('cases.ts#' + c.name + '_' + side + ':business')
    assert.ok(p, c.name)
    assert.deepEqual(p.assumptions, c.requires ? [c.requires] : [])
    assert.deepEqual(p.claims, ['r => ' + c.prove])
    audit(p)
    return p
  })
  const [old, fixed] = proofs
  const concrete = compare(c)
  const replay = old.witness ? compare(c, old) : null
  const detected =
    old.status === 'counterexample' &&
    old.violation?.code === 'CONTRACT_FAILED' &&
    replay?.violated === true &&
    replay?.corrected === true
  const accepted = fixed.status === 'verified'
  const matched = detected && accepted && concrete.violated && concrete.corrected
  const describe = (p) => ({
    status: p.status,
    code: p.violation?.code ?? p.diagnostic?.code,
    coreDigest: p.coreDigest,
    lean: p.leanFile && local(p.leanFile),
    diagnostics: report.diagnostics.filter((d) => d.proofId === p.id),
  })
  return {
    number: i + 1,
    commit: c.commit,
    name: c.name,
    rule: c.rule,
    before: describe(old),
    after: describe(fixed),
    detected,
    accepted,
    matched,
    concrete,
    replay,
  }
})
const count = (rows, fn) => rows.filter(fn).length
function summarize(rows) {
  return {
    pairs: rows.length,
    detected: count(rows, (r) => r.detected),
    accepted: count(rows, (r) => r.accepted),
    matched: count(rows, (r) => r.matched),
    oldVerified: count(rows, (r) => r.before.status === 'verified'),
    fixedCounterexample: count(rows, (r) => r.after.status === 'counterexample'),
    unresolved: count(rows, (r) =>
      [r.before, r.after].some((p) => !['verified', 'counterexample'].includes(p.status)),
    ),
    concrete: count(rows, (r) => r.concrete.violated && r.concrete.corrected),
    replayed: count(rows, (r) => r.replay?.violated && r.replay?.corrected),
  }
}
const result = {
  tool: report.tool,
  sourceDigest,
  report: local(join(report.artifacts, 'report.json')),
  summary: summarize(outcomes),
  previous: summarize(outcomes.slice(0, 40)),
  additional: summarize(outcomes.slice(40)),
  checked,
  audited,
  compilation,
  outcomes,
}
console.log('Primary', result.summary, 'Added', result.additional, {
  checked,
  audited,
  whole: compilation.whole.length,
  report: result.report,
})
if (primaryOnly) {
  const baseline = read(join(root, 'results.json'))
  assert.equal(baseline.sourceDigest, sourceDigest)
  assert.equal(compilation.whole.length, 120)
  assert.equal(compilation.other.length, 0)
  for (const [i, row] of outcomes.entries()) {
    assert.equal(row.commit, baseline.outcomes[i].commit)
    for (const side of ['before', 'after'])
      assert.equal(row[side].coreDigest, baseline.outcomes[i][side].coreDigest)
    if (!row.matched) console.error(row.number, row.name, row.before.status, row.after.status)
  }
  assert.equal(result.summary.matched, 60)
  assert.equal(checked, 120)
  writeFileSync(join(root, 'optimized.json'), JSON.stringify(result, null, 2) + '\n')
  process.exit(0)
}
const rerun = process.argv[3]
  ? read(resolve(process.argv[3]))
  : run(
      join(root, '../../dist/npm-cli.js'),
      ['check', '--project', join(root, 'split.json'), '--json'],
      [0, 1, 3],
    )
assert.equal(rerun.project, join(root, 'split.json'))
assert.deepEqual(rerun.tool, report.tool)
const splitDigest = hash(join(root, 'split.ts'))
assert.equal(rerun.proofs.length, 66)
const splitProofs = new Map(rerun.proofs.map((p) => [p.id, p]))
const splits = []
for (let k = 0; k <= 32; k++) {
  const c = cases[k ? 47 : 41]
  const prefix = 'split.ts#' + c.name + (k || '') + '_'
  const before = splitProofs.get(prefix + 'before:business')
  const after = splitProofs.get(prefix + 'after:business')
  const pre = k
    ? c.requires.replace(
        'combinations.length >= 1 && combinations.length <= 32',
        'combinations.length === ' + k,
      )
    : c.requires
  for (const p of [before, after]) {
    assert.deepEqual(p.assumptions, [pre])
    assert.deepEqual(p.claims, ['r => ' + c.prove])
    audit(p, splitDigest)
  }
  const witness = before.witness ? compare(c, before) : null
  if (k && witness) assert.equal(witness.bindings.combinations.length, k)
  const matched =
    before.status === 'counterexample' &&
    before.violation?.code === 'CONTRACT_FAILED' &&
    witness?.violated === true &&
    witness.corrected &&
    after.status === 'verified'
  splits.push({
    number: k ? 48 : 42,
    combinations: k || undefined,
    before: before.status,
    after: after.status,
    matched,
    witness,
    oldLean: before.leanFile && local(before.leanFile),
    newLean: after.leanFile && local(after.leanFile),
  })
}
const splitPass = (n) => splits.filter((s) => s.number === n).every((s) => s.matched)
result.supplement = {
  report: local(join(rerun.artifacts, 'report.json')),
  sourceDigest: splitDigest,
  checked: checked - result.checked,
  audited: audited - result.audited,
  matched42: splitPass(42),
  matched48: splitPass(48),
  splits,
}
result.combined = count(
  outcomes,
  (r) =>
    r.matched ||
    ([42, 48].includes(r.number) && splitPass(r.number) && r.concrete.violated && r.concrete.corrected),
)
writeFileSync(join(root, 'supplemental.json'), JSON.stringify(result, null, 2) + '\n')
console.log('Supplement', {
  matched42: splitPass(42),
  matched48: splitPass(48),
  combined: result.combined,
  checked: result.supplement.checked,
  audited: result.supplement.audited,
})
for (const r of outcomes) if (!r.matched) console.log(r.number, r.name, r.before.status, r.after.status)
if (result.combined !== 60 || result.summary.fixedCounterexample || result.summary.oldVerified)
  process.exitCode = 1
