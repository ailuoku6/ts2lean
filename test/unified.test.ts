import { execFileSync } from 'node:child_process'
import { test } from 'node:test'
import assert from 'node:assert/strict'
import { dirname, join, resolve } from 'node:path'
import { readFileSync, readdirSync, appendFileSync } from 'node:fs'
import { verify } from '../dist/index.js'
import { validate, InvalidCore } from '../dist/core/validate.js'
import { flag, type StructuredProgram, type Term } from '../dist/core/program.js'
import { plan, auditPlan, formulas } from '../dist/proof/plan.js'
import { compilePlan } from '../dist/proof/compile.js'
import { validateCfg } from '../dist/core/check-graph.js'
import type { CoreUnit as Graph } from '../dist/core/cfg.js'
import { auditOutput } from '../dist/lean.js'
import { fixture, checked } from './pair-helpers.ts'

function replayWithoutFrontend(artifacts: string) {
  execFileSync(process.execPath, [join(import.meta.dirname, 'core-replay.ts'), artifacts], { timeout: 30000 })
}

test('the transitive strategy and Core import graph is independent of TypeScript and lowering', () => {
  const src = resolve(import.meta.dirname, '../src')
  assert.ok(!readdirSync(src).includes('legacy'))
  const visited = new Set<string>()
  function visit(file: string) {
    if (visited.has(file)) return
    visited.add(file)
    const code = readFileSync(file, 'utf8')
    for (const [, specifier] of code.matchAll(/(?:\bfrom\s*|\bimport\s*\(?\s*)['"]([^'"]+)['"]/g)) {
      assert.doesNotMatch(specifier, /^(?:typescript|@scriptc\/compiler|tsc-ts)(?:\/|$)/, file)
      if (!specifier.startsWith('.')) continue
      const child = resolve(dirname(file), specifier.replace(/\.js$/, '.ts'))
      assert.doesNotMatch(child, /[/\\](legacy|lowering)[/\\]|[/\\](frontend|project|types)\.ts$/, file)
      visit(child)
    }
  }
  for (const dir of ['core', 'proof'])
    for (const f of readdirSync(join(src, dir))) if (f.endsWith('.ts')) visit(join(src, dir, f))
})

test('the checked Core snapshot contains a validated CFG with typed branch joins', async () => {
  const f = fixture(`/** @prove r => r>=0n */
export function choose(x:bigint,yes:boolean){if(yes)return x+1n;return x-1n}`)
  const report = await verify(f)
  assert.match(report.proofs[0].coreDigest ?? '', /^[a-f0-9]{64}$/)
  const checkedUnit = JSON.parse(readFileSync(join(report.artifacts, 'F0.core.json'), 'utf8')).checked
    .unit as Graph
  assert.equal(checkedUnit.schema, 'ts2lean.core/1')
  assert.equal(checkedUnit.functions.length, 2)
  const fn = checkedUnit.functions[checkedUnit.root]
  assert.ok(fn.blocks.some((b) => b.end.kind === 'branch'))
  assert.ok(fn.blocks.some((b) => b.params.length === 1))
  assert.doesNotThrow(() => validateCfg(checkedUnit))
  const missing = structuredClone(checkedUnit)
  const branch = missing.functions[missing.root].blocks.find((b) => b.end.kind === 'branch')!
  if (branch.end.kind === 'branch') branch.end.yes.block = 999 as typeof branch.end.yes.block
  assert.throws(() => validateCfg(missing))

  const escaping = structuredClone(checkedUnit)
  const branches = escaping.functions[escaping.root].blocks.filter((b) => b.instructions.length)
  assert.equal(branches.length, 2)
  const leftOp = branches[0].instructions.find((i) => i.op.kind === 'binary')!
  const rightOp = branches[1].instructions.find((i) => i.op.kind === 'binary')!
  const valueFromOtherBranch = leftOp.out.id
  const branchUse = rightOp
  assert.equal(branchUse.op.kind, 'binary')
  if (branchUse.op.kind === 'binary') branchUse.op.left = valueFromOtherBranch
  assert.throws(() => validateCfg(escaping), /dominate/i)

  const tamperedCache = structuredClone(checkedUnit)
  tamperedCache.functions[tamperedCache.root].binding =
    99 as (typeof tamperedCache.functions)[number]['binding']
  assert.throws(() => validate(tamperedCache), InvalidCore)
})

test('UTF-16 source-independent encoding and decoding preserve supplementary characters', async () => {
  const { textId, decodeText, units } = await import('../dist/core/text.js')
  assert.equal(textId(''), 0n)
  assert.equal(textId('A'), 66n)
  assert.deepEqual(units('😀'), [0xd83d, 0xde00])
  assert.equal(decodeText(textId('a😀z')), 'a😀z')
})

test('restricted ASCII regex and text replay models agree on their documented subset', async () => {
  const { parseRegex, matches, UnsupportedModel } = await import('../dist/core/regex.js')
  const cases: [string, string, '' | 'i', boolean][] = [
    ['^ab+$', 'abbb', '', true],
    ['a|bc', 'xxbc', '', true],
    ['[A-Z]+', 'text', 'i', true],
    ['\\d+', 'room42', '', true],
    ['\\bcat\\b', 'a cat!', '', true],
    ['^cat$', 'a cat!', '', false],
  ]
  for (const [pattern, value, flags, expected] of cases)
    assert.equal(matches(parseRegex(pattern, flags), value), expected, pattern)
  assert.throws(() => parseRegex('(ab)+', ''), UnsupportedModel)
  const r = await verify(
    fixture(`/** @requires x==='A'
 * @prove r=>r */
export function insensitive(x:string){return /a/i.test(x)}
/** @prove r=>r==='ab' */
export function lower(){return 'AB'.toLowerCase()}
/** @prove r=>r.length===3 && r[1]==='' */
export function parts(){return 'a--b'.split('-')}`),
  )
  assert.equal(r.proofs.length, 3, JSON.stringify(r.diagnostics))
  for (const p of r.proofs) {
    checked(p)
    assert.match(p.coreDigest ?? '', /^[a-f0-9]{64}$/)
    assert.ok(p.theorems?.some((n) => n.endsWith('_recompute0')))
  }
})

const source = { file: 'main.ts', line: 1, column: 1, start: 0, end: 5 }
const x: Term = { kind: 'variable', sort: 'Int', text: 'x0' }
function unit(body: Term = x): StructuredProgram {
  return {
    schema: 'ts2lean.core/1',
    root: 'f0',
    program: [
      {
        id: 'f0',
        key: 'main.ts#f',
        sha256: 'a'.repeat(64),
        source,
        args: ['Int'],
        names: ['x'],
        requires: [],
        body,
        posts: [{ source, term: flag(true) }],
      },
    ],
  }
}
test('validation rejects escaping locals, wrong types, unresolved edges, effects and executable data', () => {
  const local: Term = { ...x, text: 'v0' }
  const good: Term = { kind: 'let', sort: 'Int', name: 'v0', arg: x, body: local }
  const checked = validate(unit(good))
  assert.ok(Object.isFrozen(checked.unit.program[0].body))
  assert.equal(checked.coreDigest, validate(JSON.parse(JSON.stringify(checked.unit))).coreDigest)
  for (const body of [
    { kind: 'if', sort: 'Int', test: flag(true), yes: good, no: local },
    { kind: 'if', sort: 'Int', test: x, yes: x, no: x },
    { kind: 'if', sort: 'Int', test: flag(true), yes: x, no: flag(false) },
    { kind: 'call', sort: 'Int', callee: 'f0', args: [x] },
    { kind: 'binary', sort: 'Int', op: '+', a: x, b: flag(true) },
    { kind: 'variable', sort: 'Int', text: 'result' },
  ] satisfies Term[])
    assert.throws(() => validate(unit(body)), InvalidCore)
  const impure = unit()
  impure.program[0].posts[0].term = {
    kind: 'region',
    sort: 'Bool',
    ops: [],
    external: true,
    body: flag(true),
  }
  assert.throws(() => validate(impure), InvalidCore)
  assert.throws(() => validate({ ...unit(), callback: () => 1 } as StructuredProgram), InvalidCore)
  const getter = unit()
  let ran = false
  Object.defineProperty(getter, 'code', {
    enumerable: true,
    get() {
      ran = true
    },
  })
  assert.throws(() => validate(getter), InvalidCore)
  assert.equal(ran, false)
})
test('missing roots, bogus edges, duplicate theorem names and incomplete audit logs fail closed', () => {
  const p = plan(validate(unit()), 'business', true)
  const ir = compilePlan(p, true)!
  assert.ok('theoremNames' in ir)
  const names = ir.theoremNames
  assert.throws(() => compilePlan({ ...p, obligations: p.obligations.slice(0, -1) }, true), InvalidCore)
  assert.throws(
    () => auditPlan({ ...p, obligations: p.obligations.map((o) => ({ ...o, dependsOn: [o.id] })) }, names),
    InvalidCore,
  )
  for (const missing of ['f0_feasible', 'f0_safe', 'f0_correct0', 'f0_translation'])
    assert.throws(
      () =>
        auditPlan(
          p,
          names.filter((n) => n !== missing),
        ),
      InvalidCore,
    )
  assert.throws(() => auditPlan(p, [...names, names[0]]), InvalidCore)
  assert.ok(auditOutput('', []))
  assert.ok(auditOutput("'A' does not depend on any axioms", ['A', 'B']))
  assert.ok(auditOutput("'A' depends on axioms: [sorryAx]", ['A']))
})

const reserve = `/** @requires balance>=0n && cost>=0n
 * @prove r=>r>=0n && r<=balance */
export function reserve(balance:bigint,cost:bigint){let left=balance;if(cost<=balance) left=balance-cost;return left}`
test('one Core snapshot supports scalar verification, optional certification, emit and the certify command', async () => {
  const f = fixture(reserve)
  const plain = (await verify(f)).proofs[0]
  checked(plain)
  assert.match(plain.coreDigest ?? '', /^[a-f0-9]{64}$/)
  assert.equal(plain.strategy, 'scalar')
  assert.equal(plain.theorems!.length, 3)
  assert.equal(plain.certificate, undefined)
  const combined = (await verify({ ...f, certificate: true })).proofs[0]
  checked(combined)
  assert.equal(combined.strategy, 'scalar')
  assert.ok(combined.certificate?.kernelChecked)
  assert.ok(plain.theorems!.every((name) => combined.theorems?.includes(name)))
  assert.ok(combined.theorems!.includes(combined.certificate.functions[0].translation))
  const emitted = (await verify({ ...f, command: 'emit', certificate: true })).proofs[0]
  assert.equal(emitted.status, 'emitted')
  assert.equal(emitted.certificate?.kernelChecked, false)
  assert.equal(emitted.log, undefined)
  const cert = (await verify({ ...f, command: 'certify' })).proofs[0]
  checked(cert)
  for (const proof of [cert, combined, emitted]) assert.equal(proof.coreDigest, plain.coreDigest)
  appendFileSync(plain.log!, 'modified')
  const fresh = (await verify(f)).proofs[0]
  checked(fresh)
  assert.equal(fresh.cache?.hit, false)
  appendFileSync(fresh.leanFile!, '-- altered')
  assert.equal((await verify(f)).proofs[0].cache?.hit, false)
})
test('lazy operands, nullable tags and affine witness proposals retain their original guards', async () => {
  const r = await verify(
    fixture(`/** @prove r=>r===(x===null?7n:x) */
export function fallback(x:bigint|null){return x??7n}
/** @requires x!==null
 * @prove r=>r===(x===null?0n:x) */
export function guarded(x:bigint|null){return x??1n/0n}
/** @prove r=>true */
export function unsafe(x:bigint|null){return x??1n/0n}
/** @prove r=>r!==(94762n) */
export function twice(x:bigint){return x+x}
/** @prove r=>r===(x===0n?7n:x) */
export function truth(x:bigint){return x||7n}`),
  )
  const [fallback, guarded, unsafe, twice, truth] = r.proofs
  for (const proof of r.proofs) assert.match(proof.coreDigest ?? '', /^[a-f0-9]{64}$/, proof.id)
  for (const proof of [fallback, guarded, truth]) checked(proof)
  assert.equal(unsafe.violation?.code, 'DIVISION_BY_ZERO')
  assert.equal(unsafe.witness?.['x$tag'], 'null')
  assert.equal(twice.witness?.x, '47381')
  assert.equal(twice.status, 'counterexample')
})
test('loop and history induction use the actual exit and transition under both strategies', async () => {
  const f = fixture(`function init(){return 0n}
/** @requires s>=0n
 * @prove r=>r===(e?s+1n:0n) */
export function step(s:bigint,e:boolean){return e?s+1n:0n}
/** @requires n>=0n
 * @prove r=>r===0n */
export function down(n:bigint){
 let i=n
 /** @invariant i>=0n
  * @decreases i */
 while(i>0n){i--}
 return i
}
/** @requires n>=0n
 * @prove r=>r===0n */
export function tail(n:bigint):bigint{if(n<=0n)return n;return tail(n-1n)}`)
  const report = await verify({ ...f, induct: { step: 'init' }, certificate: true })
  assert.equal(report.proofs.length, 3)
  replayWithoutFrontend(report.artifacts)
  for (const proof of report.proofs) {
    checked(proof)
    assert.equal(proof.strategy, 'structural')
    assert.match(proof.coreDigest ?? '', /^[a-f0-9]{64}$/)
    assert.ok(proof.certificate?.kernelChecked)
  }
  assert.ok(report.proofs[0].theorems?.includes('ts2lean.F0_invariant'))
  for (const p of report.proofs.slice(1)) assert.ok(p.theorems?.includes('TsCore.sound'))
})
test('an unsupported translation never falls through to legacy or drops a statement', async () => {
  const p = fixture(`/** @prove r=>r===x */
export function id(x:string){return x}`)
  assert.match((await verify(p)).proofs[0].coreDigest ?? '', /^[a-f0-9]{64}$/)
  assert.equal((await verify({ ...p, certificate: true })).proofs[0].status, 'unsupported')
  const r = await verify({ ...fixture(reserve.replace('let left', 'debugger;let left')), command: 'certify' })
  assert.equal(r.proofs[0].status, 'unsupported')
})

test('a wrong debit is refuted on its own path and links to the original postcondition', async () => {
  const r = await verify(fixture(reserve.replace('balance-cost', 'balance+cost')))
  const p = r.proofs[0]
  assert.equal(p.status, 'counterexample')
  assert.match(p.coreDigest ?? '', /^[a-f0-9]{64}$/)
  const balance = BigInt(String(p.witness!.balance)),
    cost = BigInt(String(p.witness!.cost))
  assert.ok(balance >= cost && cost > 0n)
  assert.equal(p.violation?.source.line, 2)
  replayWithoutFrontend(r.artifacts)
  assert.equal(auditOutput(readFileSync(p.log!, 'utf8'), p.theorems!), null)
  const plan = JSON.parse(readFileSync(join(r.artifacts, 'F0.core.json'), 'utf8'))
  const ir = JSON.parse(readFileSync(join(r.artifacts, 'F0.ir.json'), 'utf8'))
  assert.equal(ir.checks.length, 2)
  for (const { origin } of ir.checks) assert.equal(plan.obligations[origin.obligation].kind, 'post')
  assert.deepEqual(
    ir.checks.map((c: { origin: { exit: number } }) => c.origin.exit),
    [0, 1],
  )
})

test('history induction checks the initializer and preservation independently of the claim', async () => {
  const step = (name: string, delta: string) => `/** @requires s>=0n
 * @prove r=>true */
export function ${name}(s:bigint,e:boolean){return e?s${delta}1n:s}`
  const p = fixture(`function init(){return 0n}
function broken(){return -1n}
${step('wrongBase', '+')}
${step('wrongStep', '-')}`)
  const r = await verify({ ...p, induct: { wrongBase: 'broken', wrongStep: 'init' } })
  assert.deepEqual(
    r.proofs.map((p) => p.violation?.code),
    ['INVALID_INITIAL_STATE', 'INVARIANT_STEP'],
  )
  for (const proof of r.proofs) {
    assert.match(proof.coreDigest ?? '', /^[a-f0-9]{64}$/)
    assert.equal(proof.strategy, 'structural')
    assert.equal(proof.status, 'counterexample')
  }
})

test('file selection retains resolved imports and the same call graph in the primary and translation plans', async () => {
  const p = fixture(
    `import {double as mul} from './lib.js'
/** @prove r=>r===x+x */
export function call(x:bigint){const input={x};return mul(input.x)}`,
    { 'lib.ts': 'export function double(x:bigint){return x+x}' },
  )
  const plain = (await verify(p)).proofs[0]
  const dual = (await verify({ ...p, certificate: true })).proofs[0]
  checked(plain)
  checked(dual)
  assert.match(plain.coreDigest ?? '', /^[a-f0-9]{64}$/)
  assert.equal(plain.coreDigest, dual.coreDigest)
  assert.deepEqual(dual.dependencies, ['lib.ts#double'])
})

test('replay belongs to the refutation and undeclared or missing theorems fail audit', async () => {
  const { closure, manifest } = await import('../dist/proof/manifest.js')
  const r = await verify(
    fixture(`/** @requires x==='A'
 * @prove r=>!r */
export function wrong(x:string){return /a/i.test(x)}`),
  )
  const [p] = r.proofs
  assert.equal(p.status, 'counterexample')
  const bundle = JSON.parse(readFileSync(join(r.artifacts, 'F0.bundle.json'), 'utf8'))
  const replay = bundle.declarations.find((d: { theorem: string }) => d.theorem.endsWith('_recompute0'))
  const refutation = bundle.declarations[bundle.witness.violation]
  assert.equal(refutation.formula.suffix, 'counterexample')
  assert.deepEqual(refutation.dependsOn, [replay.id])
  assert.deepEqual(bundle.witness.args, [{ kind: 'text', units: [65] }])
  closure(bundle, p.theorems!)
  assert.throws(() => closure(bundle, [...p.theorems!, 'extra']), InvalidCore)
  assert.throws(
    () =>
      closure(
        bundle,
        p.theorems!.filter((n) => n !== replay.theorem),
      ),
    InvalidCore,
  )
  assert.throws(
    () => closure({ ...bundle, witness: { ...bundle.witness, violation: replay.id } }, p.theorems!),
    InvalidCore,
  )
  refutation.dependsOn = []
  assert.throws(() => closure(bundle, p.theorems!), InvalidCore)
  const cert = plan(validate(unit()), 'business', true)
  const ir = compilePlan(cert, true)!
  assert.ok('theoremNames' in ir)
  for (const theoremNames of [
    [...ir.theoremNames, 'unknown'],
    ir.theoremNames.filter((n) => n !== 'f0_post0_link'),
  ]) {
    assert.throws(
      () => manifest({ ...ir, theoremNames }, 0, '', [], 'verified', cert),
      /Unexpected derived theorem inventory/,
    )
  }
})

test('guarded lemma calls and all structural examples use checked Core', async () => {
  const r = await verify(
    fixture(`/** @lemma
 * @requires n>=0n
 * @prove r=>r>=n */
export function inc(n:bigint){return n+1n}
/** @prove r=>r>=0n */
export function guarded(n:bigint){return n>=0n?inc(n):0n}`),
  )
  assert.equal(r.proofs.length, 2)
  for (const proof of r.proofs) {
    assert.match(proof.coreDigest ?? '', /^[a-f0-9]{64}$/)
    checked(proof)
  }
  const sample = readFileSync(new URL('../examples/structural.ts', import.meta.url), 'utf8')
  const out = await verify({ ...fixture(sample), command: 'emit' })
  assert.equal(out.proofs.length, 15)
  for (const p of out.proofs) {
    assert.match(p.coreDigest ?? '', /^[a-f0-9]{64}$/, p.id)
    assert.equal(p.status, 'emitted', p.id)
  }
  const graph = JSON.parse(readFileSync(join(out.artifacts, 'F0.core.json'), 'utf8')).checked.unit as Graph
  const calls = graph.functions[graph.root].blocks.flatMap((b) => b.instructions)
  const invoke = calls.find((i) => i.op.kind === 'call' && i.op.call.callback)!
  assert.equal(invoke.op.kind, 'call')
  if (invoke.op.kind === 'call') invoke.out.type = graph.functions[invoke.op.call.callback!.fn].result
  assert.throws(() => validateCfg(graph), /callback result/)
})

test('frame goals track address equality, restored writes and concrete entry heaps', async () => {
  const r = await verify(
    fixture(`type Box={v:bigint}
  /** @modifies a.v
   * @prove r=>r===old(b.v) */
  export function stale(a:Box,b:Box){a.v++;return b.v}
  /** @pure
   * @prove r=>r===a.v */
  export function restored(a:Box){a.v++;a.v--;return a.v}`),
  )
  for (const p of r.proofs) assert.match(p.coreDigest ?? '', /^[a-f0-9]{64}$/, p.id)
  assert.deepEqual(
    r.proofs.map((p) => p.violation?.code),
    ['CONTRACT_FAILED', 'FRAME_VIOLATION'],
  )
  const { witness } = JSON.parse(readFileSync(join(r.artifacts, 'F0.bundle.json'), 'utf8'))
  assert.deepEqual(witness.args, [
    { kind: 'ref', address: 0 },
    { kind: 'ref', address: 0 },
  ])
  assert.equal(witness.heap.length, 1)
  const snapshot = JSON.parse(readFileSync(join(r.artifacts, 'F0.core.json'), 'utf8'))
  const { decode } = await import('../dist/core/decode.js')
  const u = validate(snapshot.checked.unit)
  assert.throws(() => decode(u, ['0', '0', '1', '0']), /Inconsistent entry alias/)
  assert.throws(() => decode(u, ['0', '0', '0', '2']), /outside column domain/)
  const pure = JSON.parse(readFileSync(join(r.artifacts, 'F1.core.json'), 'utf8'))
  const bundle = JSON.parse(readFileSync(join(r.artifacts, 'F1.bundle.json'), 'utf8'))
  const [goal] = bundle.declarations[bundle.witness.violation].obligations
  assert.equal(pure.obligations[goal].kind, 'frame')
})

test('invalid resource events and settlement fields cannot pass graph validation', async () => {
  const r = await verify({
    ...fixture('export function timer(){const t=setTimeout(()=>{},1);clearTimeout(t)}'),
    command: 'safety',
    checks: ['resourceLifecycle'],
  })
  checked(r.proofs[0])
  const unit = JSON.parse(readFileSync(join(r.artifacts, 'F0.core.json'), 'utf8')).checked.unit as Graph
  const trace = unit.functions[unit.root].blocks
    .flatMap((b) => b.instructions)
    .find((i) => i.op.kind === 'trace')!.op
  assert.equal(trace.kind, 'trace')
  if (trace.kind === 'trace') trace.trace.events[1].id = 42
  assert.throws(() => validateCfg(unit), /ownership trace/)
  const out = await verify({
    ...fixture(`/** @prove r=>r>=0n */
export async function settled(p:Promise<bigint>){
 const xs=await Promise.allSettled([p])
 return xs[0].status==='rejected'?0n:1n
}`),
    command: 'emit',
  })
  assert.match(out.proofs[0].coreDigest ?? '', /^[a-f0-9]{64}$/)
  const graph = JSON.parse(readFileSync(join(out.artifacts, 'F0.core.json'), 'utf8')).checked.unit as Graph
  const type = graph.types.find((t) => t.kind === 'record' && t.settlement)!
  assert.equal(type.kind, 'record')
  if (type.kind === 'record') type.fields[0].name = 'other'
  assert.throws(() => validateCfg(graph), /record type/)
})

test('continuous optional chains share the short circuit until parentheses end it', async () => {
  const r = await verify(
    fixture(`interface Outer {inner:{v:bigint}}
/** @prove r=>r=== (x===null?0n:x.inner.v) */
export function chain(x:Outer|null){return x?.inner.v??0n}
/** @prove r=>true */
export function broken(x:Outer|null){return (x?.inner)!.v}
/** @prove r=>r */
export function equal(x:bigint|null){return x===x}
/** @prove r=>r===(x===null||x===0n) */
export function falsy(x:bigint|null){return !x}`),
  )
  assert.equal(r.proofs.length, 4)
  for (const [i, p] of r.proofs.entries()) {
    assert.match(p.coreDigest ?? '', /^[a-f0-9]{64}$/)
    if (i === 1) assert.equal(p.violation?.code, 'NULL_DEREFERENCE')
    else checked(p)
  }
})
test('null safety does not claim numeric validity or the business contract', async () => {
  const f = fixture(`/** @prove r=>false */
export function arithmetic(n:bigint){return 1n/n}
export function read(x:{v:bigint}|null){return x!.v/0n}`)
  const r = await verify({ ...f, command: 'safety', checks: ['nullSafety'] })
  checked(r.proofs[0])
  assert.deepEqual(r.proofs[0].claims, ['nullSafety'])
  assert.equal(r.proofs[1].violation?.code, 'NULL_DEREFERENCE')
  assert.equal((await verify(f)).proofs[0].violation?.code, 'DIVISION_BY_ZERO')
})

test('symbolic domain is part of the proof scope and restricts every numeric payload', async () => {
  const { defineRules } = await import('../dist/index.js')
  const { manifest } = await import('../dist/proof/manifest.js')
  const f = fixture(`/** @domain 3 7 @prove result >= 3 && result <= 7 */
export function identity(x:number){return x}
/** @domain 3 7 @prove result < 7 */
export function strict(x:number){return x}`)
  const symbolic = defineRules({
    mode: 'symbolic',
    apiVersion: 1,
    id: 'scope',
    rules: ['identity', 'strict'].map((name) => ({
      id: name,
      name,
      file: 'main.ts',
      syntax: 'expression' as const,
    })),
  })
  const r = await verify({ ...f, symbolic })
  for (const p of r.proofs) assert.match(p.coreDigest ?? '', /^[a-f0-9]{64}$/, p.id)
  checked(r.proofs[0])
  assert.equal(r.proofs[1].witness?.x, '7')
  replayWithoutFrontend(r.artifacts)
  const snapshot = JSON.parse(readFileSync(join(r.artifacts, 'F0.core.json'), 'utf8'))
  assert.deepEqual(snapshot.scope, { kind: 'bounded', interval: [3, 7] })
  const p = plan(validate(snapshot.checked.unit), 'business', false, undefined, snapshot.scope)
  assert.throws(() => manifest(compilePlan(p)!, 0, '', [], 'verified', p, [0, 7]), /scope differs/)
})

test('a copied record stays fresh while a closure receiving an input must obey its frame', async () => {
  const r = await verify(
    fixture(`type Box={v:bigint}
  /** @pure
   * @prove r=>r===old(a.v)+1n */
  export function copy(a:Box){const b={...a};const inc=(x:Box)=>{x.v++};inc(b);return b.v}
  /** @pure
   * @prove r=>true */
  export function dirty(a:Box){const inc=(x:Box)=>{x.v++};inc(a);return a.v}
  /** @modifies a.v
   * @prove r=>r.v===old(a.v)+1n */
  export function returned(a:Box,b:Box,flag:boolean){a.v++;return flag?a:a}`),
  )
  for (const p of r.proofs) assert.match(p.coreDigest ?? '', /^[a-f0-9]{64}$/, p.id)
  checked(r.proofs[0])
  assert.equal(r.proofs[1].violation?.code, 'FRAME_VIOLATION')
  checked(r.proofs[2])
})

test('all business examples use Core, including recursive specifications and array helpers', async () => {
  const files = ['contracts', 'inventory', 'operations', 'structural']
  const [main, ...others] = files.map((name) =>
    readFileSync(new URL('../examples/' + name + '.ts', import.meta.url), 'utf8'),
  )
  const { project } = fixture(main, Object.fromEntries(others.map((s, i) => [files[i + 1] + '.ts', s])))
  const r = await verify({ project })
  assert.equal(r.proofs.length, 23)
  for (const p of r.proofs) {
    assert.match(p.coreDigest ?? '', /^[a-f0-9]{64}$/, p.id)
    checked(p)
  }
  replayWithoutFrontend(r.artifacts)
  const i = r.proofs.findIndex((p) => p.id.includes('#units:'))
  const snapshot = JSON.parse(readFileSync(join(r.artifacts, 'F' + i + '.core.json'), 'utf8'))
  const bundle = JSON.parse(readFileSync(join(r.artifacts, 'F' + i + '.bundle.json'), 'utf8'))
  const proofs = bundle.declarations.filter((d: { theorem: string }) => /_tail\d+$/.test(d.theorem))
  assert.equal(proofs.length, 2)
  for (const d of proofs)
    assert.ok(d.obligations.some((id: number) => snapshot.obligations[id].kind === 'termination'))
  const total = r.proofs.findIndex((p) => p.id.includes('#total:'))
  const ir = JSON.parse(readFileSync(join(r.artifacts, 'F' + total + '.ir.json'), 'utf8'))
  assert.ok(ir.checks.some((c: { code: string }) => c.code === 'UNROLL_LIMIT'))
})

test('strict record spread and expression closure arguments preserve safety checks and current bindings', async () => {
  const r = await verify(
    fixture(`type Box={n:bigint}
 /** @prove r=>r===x.n */
 export function overwritten(x:Box,y:Box){const a={...y,n:1n/x.n};return {...a,...x}.n}
 /** @prove r=>r===x+2n */
 export function capture(x:bigint){let y=x;const add=(v:bigint)=>v+y;y++;return add(1n)}
 /** @prove r=>r===x */
 export function strict(x:bigint){return ((a:bigint,b:bigint)=>a)(x,1n/x)}`),
  )
  for (const p of r.proofs) assert.match(p.coreDigest ?? '', /^[a-f0-9]{64}$/, p.id)
  assert.equal(r.proofs[0].violation?.code, 'DIVISION_BY_ZERO')
  checked(r.proofs[1])
  assert.equal(r.proofs[2].violation?.code, 'DIVISION_BY_ZERO')
  const proof = await verify({
    ...fixture(`/** @prove r=>r.n===x.n+1n */
 export function update(x:{n:bigint}){const plus=(d:bigint)=>x.n+d;return {...x,n:plus(1n)}}`),
    certificate: true,
  })
  checked(proof.proofs[0])
  assert.ok(proof.proofs[0].certificate?.kernelChecked)
})

test('tagged input guards, exhaustive switch and witness projection share the same selector', async () => {
  const r = await verify(
    fixture(`type Change={op:'add',amount:bigint}|{op:'reset'}
 /** @prove r=>r */
 export function wrong(change:Change){switch(change.op){case 'add':return true;case 'reset':return false}}
 /** @prove r=>true */
 export function cast(change:Change){return (change as {op:'add',amount:bigint}).amount}`),
  )
  assert.equal(r.proofs.length, 2)
  for (const p of r.proofs) assert.match(p.coreDigest ?? '', /^[a-f0-9]{64}$/)
  assert.equal(r.proofs[0].status, 'counterexample')
  assert.equal(r.proofs[0].witness?.['change.op'], 'reset')
  assert.ok(!Object.hasOwn(r.proofs[0].witness!, 'change.amount'))
  const snapshot = JSON.parse(readFileSync(join(r.artifacts, 'F0.core.json'), 'utf8'))
  const graph = snapshot.checked.unit
  assert.equal(graph.layouts[0].columns[0].role, 'selector')
  graph.layouts[0].columns[0].allowed.pop()
  assert.throws(() => validateCfg(graph), /selector/)
  assert.equal(r.proofs[1].status, 'unknown')
  assert.equal(r.proofs[1].violation?.code, 'MODEL_PRECONDITION')
})

test('sealed class receivers and nonescaping captured registers execute in source order', async () => {
  const r = await verify(
    fixture(`class Box<T>{constructor(readonly value:T){}read(){return this.value}}
 class Offset{constructor(readonly n:bigint){}plus(k:bigint){return this.n+k+1n}}
 const inc=(x:bigint)=>x+1n
 /** @prove r=>r===x */
 export function box(x:bigint){return new Box(x).read()}
 /** @prove r=>r===x+2n */
 export function changed(x:bigint){const b=new Offset(x);return b.plus(2n)}
 /** @prove r=>r===x+2n */
 export function count(x:bigint){let n=x;const tick=()=>{n=inc(n)};tick();tick();return n}`),
  )
  assert.equal(r.proofs.length, 3)
  for (const p of r.proofs) assert.match(p.coreDigest ?? '', /^[a-f0-9]{64}$/, p.id)
  checked(r.proofs[0])
  assert.equal(r.proofs[1].status, 'counterexample')
  checked(r.proofs[2])
})

test('a changed path formula cannot pass even with the complete list of printed theorem names', async () => {
  const { manifest } = await import('../dist/proof/manifest.js')
  const p = plan(validate(unit()), 'business', false)
  const ir = compilePlan(p)!
  assert.ok('checks' in ir)
  const names = ['ts2lean.F0_feasible', 'ts2lean.F0_goal0']
  assert.doesNotThrow(() => manifest(ir, 0, '', names, 'verified', p))
  const lost = structuredClone(ir)
  delete lost.checks[0].origin
  assert.throws(() => formulas(lost), /Missing formula origin/)
  ir.checks.splice(0)
  assert.throws(() => manifest(ir, 0, '', names.slice(0, 1), 'verified', p), /compiled plan/)
})

test('history preserves boolean state columns and covers more than one event argument', async () => {
  const r = await verify({
    ...fixture(`type State={n:bigint,valid:boolean}
 function start(){return {n:0n,valid:true}}
 /** @requires s.valid && s.n>=0n
  * @prove r=>r.n>=s.n */
 export function update(s:State,a:boolean,b:boolean){return {n:s.n+(a?1n:0n),valid:s.valid||b}}`),
    induct: { update: 'start' },
  })
  assert.match(r.proofs[0].coreDigest ?? '', /^[a-f0-9]{64}$/)
  checked(r.proofs[0])
  assert.ok(r.proofs[0].theorems?.includes('ts2lean.F0_invariant'))
})

test('a compiled result cannot be audited or rendered without its own plan', async () => {
  const { manifest } = await import('../dist/proof/manifest.js')
  const { prove } = await import('../dist/lean.js')
  const p = plan(validate(unit()), 'business', false)
  const ir = compilePlan(p)!
  const names = ['ts2lean.F0_feasible', 'ts2lean.F0_goal0']
  // JavaScript callers can still omit mandatory TypeScript parameters.
  const absent = undefined as unknown as typeof p
  assert.throws(() => manifest(ir, 0, '', names, 'verified', absent), /Missing proof plan/)
  await assert.rejects(prove(ir, 0, { plan: absent, dir: '', lean: '', timeout: 1 }), /Missing proof plan/)
  const other = plan(p.checked, 'business', false)
  assert.throws(() => manifest(ir, 0, '', names, 'verified', other), /compiled plan/)
})

test('returned closures carry data only and replay both a proof and a refutation', async () => {
  const f = fixture(`/** @prove f=>f(1n)===x+1n */
 export function good(x:bigint){return (v:bigint)=>x+v}
 /** @prove f=>f(1n)===x+1n */
 export function bad(x:bigint){return (v:bigint)=>x-v}`)
  const result = await verify(f)
  checked(result.proofs[0])
  assert.equal(result.proofs[1].status, 'counterexample')
  replayWithoutFrontend(result.artifacts)
  const cert = await verify({ ...f, certificate: true })
  assert.deepEqual(
    cert.proofs.map((p) => p.status),
    ['unsupported', 'unsupported'],
  )
})

test('a rejected Core target has no proof artifacts and does not affect a supported sibling', async () => {
  const result = await verify({
    ...fixture(`/** @prove r=>true */
 export function bad(){debugger;return 0n}
 /** @prove r=>true */
 export function good(){return 0n}`),
    command: 'emit',
  })
  assert.deepEqual(
    result.proofs.map((p) => p.status),
    ['unsupported', 'emitted'],
  )
  assert.ok(!readdirSync(result.artifacts).some((s) => s.startsWith('F0.')))
  const [, p] = result.proofs
  assert.ok(result.proofs.every((p) => !('frontend' in p)))
  const read = (suffix: string) =>
    JSON.parse(readFileSync(join(result.artifacts, 'F1.' + suffix + '.json'), 'utf8'))
  assert.match(p.coreDigest ?? '', /^[a-f0-9]{64}$/)
  assert.equal(read('core').checked.coreDigest, p.coreDigest)
  assert.equal(read('bundle').coreDigest, p.coreDigest)
})
