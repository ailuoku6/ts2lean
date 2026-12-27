// Research harness. Run after npm run build. The optional TSNative path loads
// code from a trusted checkout and writes all artifacts under TSLean.
import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { mkdirSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs'
import { join, relative, resolve } from 'node:path'
import { pathToFileURL } from 'node:url'
import { contract, defineRules, doctor, productBound, ref, verify, verifyModelRules } from '../dist/index.js'
import { auditOutput } from '../dist/extension.js'

const args = process.argv.slice(2)
assert(!args.length || (args.length === 2 && args[0] === '--tsnative'), 'Expected [--tsnative PATH]')
const sdk = args.length ? resolve(args[1]) : null
process.chdir(join(import.meta.dirname, '..'))
const lean = process.env.TS2LEAN_LEAN || 'lean'
const tool = await doctor(lean)
assert(tool.ok, JSON.stringify(tool))
mkdirSync('.work/rules', { recursive: true })
const out = mkdtempSync(resolve('.work/rules/check-'))
console.log(out)
const read = (p) => readFileSync(p, 'utf8')
const sha = (text) => createHash('sha256').update(text).digest('hex')
const summary = { tool, audits: [] }
function check(file, names, env = process.env, reject = false) {
  const r = spawnSync(lean, ['-DwarningAsError=true', file], { encoding: 'utf8', timeout: 120000, env })
  if (r.error) throw r.error
  const output = r.stdout + r.stderr
  writeFileSync(join(out, file.split(/[\\/]/).at(-1) + '.log'), output)
  if (reject) {
    assert(r.status === 1 && /error: unsolved goals[\s\S]*case eligible/.test(output), output)
    summary.wrongGuardRejected = true
    return
  }
  assert.equal(r.status, 0, output)
  assert.equal(auditOutput(output, names), null, output)
  summary.audits.push({ file, sha256: sha(read(file)), names })
}
const kernel = read('formal/RuleKernel.lean')
const kernelNames = [...kernel.matchAll(/^theorem (\w+)/gm)].map((m) => 'RuleKernel.' + m[1])
const universal = 'formal/ContractUniversality.lean'
check(
  universal,
  [...read(universal).matchAll(/^#print axioms (\w+)/gm)].map((m) => 'ts2lean.' + m[1]),
)
const project = 'examples/certify/tsconfig.json'
const r = await verify({ command: 'certify', project, files: ['examples/certify/algebra.ts'], out, lean })
assert(r.ok, JSON.stringify(r.diagnostics))
const twice = r.proofs.find((p) => p.id === 'algebra.ts#twice:business')
assert(twice?.certificate?.kernelChecked && twice.leanModule === join(r.artifacts, 'F1.olean'))
summary.certificate = join(r.artifacts, 'report.json')
const demo = read('formal/rules/Certificate.lean.in')
const src = ['import F1', kernel, demo].join('\n')
const file = join(out, 'Demo.lean')
writeFileSync(file, src)
const env = { ...process.env, LEAN_PATH: r.artifacts }
const demoNames = [...demo.matchAll(/^theorem (\w+)/gm)].map((m) => 'RuleDemo.' + m[1])
check(file, [...kernelNames, ...demoNames], env)
// Keep the checked TS implementation fixed but narrow its intended domain.
const mutant = join(out, 'WrongGuard.lean')
writeFileSync(mutant, src.replace('some (decide (x ≥ 0))', 'some (decide (x > 0))'))
check(mutant, [], env, true)
console.log(
  'Audited',
  kernelNames.length,
  'kernel and',
  demoNames.length,
  'certificate theorems. Wrong guard rejected.',
)
if (sdk) {
  // Bind the real pricing helper separately from the historical framework
  // model. Only the negative control is a rewritten copy.
  const pricing = join(sdk, 'scripts/testing/fixtures/business/pricing.ts')
  const changed = read(pricing).replace('units * price', 'units * price + 1')
  assert.notEqual(changed, read(pricing), 'Review the pricing mutation')
  writeFileSync(join(out, 'changed.ts'), changed)
  writeFileSync(
    join(out, 'spec.ts'),
    `
export function valid(units: number, price: number) {
  return units >= 0 && units <= 100 && price >= 0 && price <= 100
}
export function range(units: number, price: number, result: number) {
  return result >= 0 && result <= 10000
}
`,
  )
  const pricingProject = join(out, 'tsconfig.json')
  writeFileSync(
    pricingProject,
    JSON.stringify({
      files: [pricing, 'spec.ts', 'changed.ts'],
      compilerOptions: { types: [], strict: true, noEmit: true, target: 'es2022' },
    }),
  )
  const checkPricing = (file) =>
    verify({
      project: pricingProject,
      lean,
      out,
      compose: true,
      rules: defineRules({
        apiVersion: 1,
        id: 'tsnative.pricing',
        rules: [
          contract({
            id: 'subtotal',
            target: ref(file, 'subtotal'),
            requires: ref('spec.ts', 'valid'),
            ensures: ref('spec.ts', 'range'),
            products: [productBound(0, 1, 0, 100)],
          }),
        ],
      }),
    })
  const good = await checkPricing(relative(out, pricing).replaceAll('\\', '/'))
  assert(good.ok && good.proofs[0].certificate.kernelChecked, JSON.stringify(good.diagnostics))
  const bad = await checkPricing('changed.ts')
  assert(!bad.ok && bad.coverage.unknown === 1, JSON.stringify(bad.diagnostics))
  assert.match(read(bad.proofs[0].log), /unsolved goals|grind.*failed|omega could not prove/i)
  summary.pricing = {
    original: join(good.artifacts, 'report.json'),
    mutation: join(bad.artifacts, 'report.json'),
  }
  console.log('Verified TSNative subtotal via defineRules. The +1 mutation did not verify.')
  const { frameworkProof } = await import(pathToFileURL(join(sdk, 'scripts/agent/framework-proof.mjs')).href)
  const input = frameworkProof(sdk)
  const baseline = JSON.parse(read('formal/rules/tsnative-baseline.json'))
  assert.deepEqual(
    input.names,
    Object.values(baseline.groups).flat(),
    'Review TSNative theorem manifest changes',
  )
  assert.equal(sha(input.source), baseline.frameworkSourceSha256, 'Review TSNative model changes')
  const bridge = read('formal/rules/TSNative.lean.in')
  const names = [...bridge.matchAll(/^theorem (\w+)/gm)].map((m) => 'NativeBridge.' + m[1])
  const all = [...input.names, ...kernelNames, ...names]
  const source = [input.source, kernel.replace(/^(import Std|#print axioms .*)$/gm, ''), bridge].join('\n')
  const set = defineRules({
    apiVersion: 1,
    mode: 'model',
    id: 'research.rules',
    rules: [{ id: 'bridge', kind: 'library', sha256: sha(source), theorems: all }],
  })
  const report = await verifyModelRules(set, {
    out,
    lean,
    library: {
      source,
      model: [
        'TSNative framework models, source projections and existing domain lemmas. No migration assumed.',
      ],
    },
  })
  assert(report.rules?.ok, JSON.stringify(report.diagnostic))
  assert.equal(report.status, 'verified', JSON.stringify(report.diagnostic))
  assert.deepEqual(
    report.obligations.map((o) => o.theorem),
    all,
  )
  summary.tsNative = {
    baseline: input.names.length,
    bridge: names,
    report: join(report.artifacts, 'report.json'),
  }
  console.log('Rechecked', input.names.length, 'existing TSNative theorems and', names.length, 'bridges.')
}
writeFileSync(join(out, 'summary.json'), JSON.stringify(summary, null, 2) + '\n')
