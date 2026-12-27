import { test } from 'node:test'
import assert from 'node:assert/strict'
import { readFileSync, writeFileSync, existsSync } from 'node:fs'
import { join, dirname } from 'node:path'
import { spawnSync } from 'node:child_process'
import {
  ref,
  defineRules,
  contract,
  when,
  any,
  all,
  forall,
  exists,
  equivalent,
  machine,
  verify,
  type BusinessRule,
  type Formula,
} from '../dist/index.js'
import { fixture, checked } from './pair-helpers.ts'

const main = (name: string) => ref('main.ts', name)
const spec = (name: string) => ref('./spec.ts', name)
const set = (...rules: BusinessRule[]) => defineRules({ apiVersion: 1, id: 'shop', rules })
const policy = (ensures: Formula) => contract({ id: 'value', target: main('id'), ensures })
const source = 'export function id(x:bigint){return x}'
const predicates = `
export function exact(x:bigint,r:bigint){return r===x}
export function pos(x:bigint,r:bigint){return r>=0n}
export function neg(x:bigint,r:bigint){return r<0n}
export function same(x:bigint,r:bigint,q:bigint,z:bigint){return q===z}
export function zero(x:bigint,r:bigint,q:bigint){return q===0n}
export function one(x:bigint,r:bigint,q:bigint){return q===1n}
export function empty(x:bigint){return x!==x}
export function bad(x:bigint,r:bigint){return r===x+1n}
`
test('rule contracts use real exports, alias resolution, nested quantifiers and composed certificates', async () => {
  const p = fixture(source, { 'spec.ts': predicates, 'alias.ts': "export { exact as ok } from './spec.js'" })
  const formula = all(
    ref('alias.ts', 'ok'),
    any(spec('neg'), spec('pos')),
    when(spec('pos'), spec('exact')),
    forall('bigint', exists('bigint', spec('same'))),
  )
  const r = await verify({ ...p, rules: set(policy(formula)), compose: true })
  assert(r.ok, JSON.stringify(r.diagnostics))
  const proof = r.proofs[0]
  checked(proof)
  assert(proof.rule?.theorem && proof.theorems?.includes(proof.rule.theorem))
  assert(proof.theorems?.some((n) => n.endsWith('RuleKernel.pipeline')))
  assert(r.composition?.claims.includes(proof.rule.theorem))
  assert(existsSync(join(r.artifacts, 'rules.json')))
})
test('contradictory guard, false specification, and splitting an existential must not pass', async () => {
  const p = fixture(source, { 'spec.ts': predicates })
  const r = await verify({
    ...p,
    rules: set(
      policy(spec('bad')),
      contract({ id: 'guard', target: main('id'), requires: spec('empty'), ensures: spec('exact') }),
      contract({
        id: 'shared',
        target: main('id'),
        ensures: exists('bigint', all(spec('zero'), spec('one'))),
      }),
    ),
  })
  assert.equal(r.ok, false)
  assert.equal(r.coverage.unknown, 3, JSON.stringify(r.diagnostics))
  for (const proof of r.proofs) {
    assert(!proof.leanModule)
    assert.match(readFileSync(proof.log!, 'utf8'), /unsolved goals|failed|could not prove/i)
  }
})
test('rule and JSDoc are independent', async () => {
  const p = fixture('/** @prove r=>r!==x */\n' + source, { 'spec.ts': predicates })
  const r = await verify({ ...p, rules: set(policy(spec('exact'))) })
  assert.equal(r.ok, false)
  assert.deepEqual(
    r.proofs.map((p) => p.status),
    ['unknown', 'verified'],
    JSON.stringify(r.diagnostics),
  )
})
test('selecting a re-export retains the original contract and snapshots the named aliases', async () => {
  const p = fixture('/** @prove r=>r!==x */\n' + source, {
    'spec.ts': predicates,
    'entry.ts': "export { forward as publicId } from './middle.js'",
    'middle.ts': "export { id as forward } from './main.js'",
  })
  const r = await verify({
    project: p.project,
    files: [join(dirname(p.project), 'entry.ts')],
    rules: set(contract({ id: 'value', target: ref('entry.ts', 'publicId'), ensures: spec('exact') })),
  })
  assert.equal(r.ok, false)
  assert.deepEqual(
    r.proofs.map((x) => x.status),
    ['unknown', 'verified'],
    JSON.stringify(r.diagnostics),
  )
  for (const file of ['main.ts', 'entry.ts', 'middle.ts', 'spec.ts'])
    assert(
      r.ruleSources?.some((s) => s.file.endsWith('/' + file)),
      file,
    )
})
test('predicates with opaque or widened return signatures cannot certify a boolean body', async () => {
  const p = fixture(source, {
    'spec.ts': `
      type Opaque = any
      export function hidden(x: bigint,r: bigint): Opaque { return r===x }
      export function wide(x: bigint,r: bigint): boolean | number { return r===x }
    `,
  })
  const r = await verify({
    ...p,
    rules: set(policy(spec('hidden')), contract({ id: 'wide', target: main('id'), ensures: spec('wide') })),
  })
  assert.equal(r.coverage.invalid, 2, JSON.stringify(r.diagnostics))
  assert(r.diagnostics.every((d) => d.message.includes('return type')))
})
test('rule configuration, file selection, signatures and zero matches fail closed', async () => {
  const p = fixture(source, { 'spec.ts': predicates, 'other.ts': source })
  const rule = policy(spec('exact'))
  assert.throws(() => set(rule, rule), /duplicate/)
  assert.throws(() => set(policy(all())), /1..128/)
  assert.throws(() => defineRules({ ...set(rule), typo: true } as never), /unexpected field/)
  await assert.rejects(verify({ ...p, command: 'check', rules: set(rule) }), /certify/)
  const r = await verify({
    ...p,
    rules: set(
      policy(spec('absent')),
      contract({ id: 'arity', target: main('id'), ensures: spec('empty') }),
      equivalent({ id: 'missing', target: main('missing'), source: main('id') }),
      equivalent({ id: 'other', target: ref('other.ts', 'id'), source: main('id') }),
    ),
  })
  assert.equal(r.ok, false)
  assert.equal(r.diagnostics.filter((d) => d.code === 'RULE_TARGET').length, 2)
  assert.equal(r.coverage.invalid, 2)
})
test('machine must establish the invariant at entry and preserve it, equivalent compares independent functions', async () => {
  const p = fixture(`export function step(s:bigint,e:boolean){return e?s-1n:0n}
 export function init(){return 0n}
 export function inv(s:bigint){return s>=0n}
 export function reference(s:bigint,e:boolean){return e?s+1n:0n}`)
  const r = await verify({
    ...p,
    rules: set(
      machine({ id: 'state', step: main('step'), init: main('init'), invariant: main('inv') }),
      equivalent({ id: 'eq', target: main('step'), source: main('reference') }),
    ),
  })
  assert.equal(r.coverage.unknown, 2, JSON.stringify(r.diagnostics))
})
test('CLI loads only explicit JSON and composes contract, equivalence and history', () => {
  const dir = dirname(fixture('').project)
  const cli = spawnSync(
    process.execPath,
    [
      'dist/npm-cli.js',
      'certify',
      '--rules',
      'examples/rules/rules.json',
      '--project',
      'examples/rules/tsconfig.json',
      '--out',
      dir,
      '--compose',
      '--json',
    ],
    { encoding: 'utf8' },
  )
  assert.equal(cli.status, 0, cli.stdout + cli.stderr)
  const r = JSON.parse(cli.stdout)
  assert.equal(r.coverage.verified, 3)
  assert(r.composition.claims.some((x: string) => x.endsWith('_history_ok')))
  const bad = join(dir, 'missing.json')
  writeFileSync(bad, '{"id":"bad","apiVersion":1,"rules":[]}')
  const error = spawnSync(process.execPath, ['dist/cli.js', '--rules', bad, '--json'], { encoding: 'utf8' })
  assert.equal(error.status, 2)
})

test('TSX mappings check actual imported handlers, preserve event IDs and reject omitted events', async () => {
  const { stateHook, eventProperty, pageInvariant } = await import('../dist/index.js')
  const p = fixture('export function bounded(n:number){return n>=0 && n<=10}')
  const dir = dirname(p.project)
  writeFileSync(
    p.project,
    JSON.stringify({
      compilerOptions: { types: [], strict: true, jsx: 'preserve', target: 'es2022' },
      include: ['*.ts', '*.tsx'],
    }),
  )
  writeFileSync(
    join(dir, 'ui.ts'),
    `
 export declare function useState(n:number):[number,(f:number|((prev:number)=>number))=>void]
 export declare function Button(props:{onClick?:()=>void; onChange?:()=>void}):any
 export declare function View(props:{}):any
 `,
  )
  const page = join(dir, 'page.tsx')
  const code = `import {useState as state, Button as B, View} from './ui.js'
 export function Counter(){
   const [count,setCount]=state(0)
   return <View>
    <B onClick={()=>setCount(n=>n<10?n+1:n)} />
    <B onClick={()=>setCount(n=>n>0?n-1:n)} />
    <B onClick={()=>setCount(0)} />
   </View>
 }`
  const rules = defineRules({
    apiVersion: 1,
    id: 'ui',
    mappings: [
      stateHook({
        symbol: ref('./ui.js', 'useState'),
        initialArg: 0,
        valueSlot: 0,
        setterSlot: 1,
        update: 'functional-or-value',
        scheduling: 'serial',
      }),
      eventProperty({ component: ref('./ui.js', 'Button'), prop: 'onClick', payload: 'none' }),
      eventProperty({ component: ref('./ui.js', 'View'), prop: 'onClick', payload: 'none' }),
    ],
    rules: [pageInvariant({ id: 'counter', target: ref('page.tsx', 'Counter'), predicate: main('bounded') })],
  })
  for (const [source, status] of [
    [code, 'verified'],
    [code.replace('n<10', 'n<=10'), 'unknown'],
    [code.replace('onClick', 'onChange'), 'unsupported'],
    [code.replace('n=>n<10?n+1:n', 'count+1'), 'unsupported'],
  ]) {
    writeFileSync(page, source)
    const r = await verify({ project: p.project, rules })
    assert.equal(r.proofs[0].status, status, JSON.stringify(r.diagnostics))
    if (r.ok) {
      assert.equal(r.proofs[0].rule?.events?.length, 3)
      assert.deepEqual(r.proofs[0].rule?.mappingIndices, [0, 1])
    }
  }
})
test('product bounds are derived, not added as hidden preconditions', async () => {
  const p = fixture(`export function mul(x:bigint,y:bigint){return x*y}
 export function domain(x:bigint,y:bigint){return x>=0n&&x<=100n&&y>=0n&&y<=100n}
 export function range(x:bigint,y:bigint,r:bigint){return r>=0n&&r<=10000n}`)
  const goal = (id: string, max: number) =>
    contract({
      id,
      target: main('mul'),
      requires: main('domain'),
      ensures: main('range'),
      products: [{ left: 0, right: 1, min: 0, max }],
    })
  const r = await verify({ ...p, rules: set(goal('ok', 100), goal('wrong', 99)) })
  assert.deepEqual(
    r.proofs.map((p) => p.status),
    ['verified', 'unknown'],
    JSON.stringify(r.diagnostics),
  )
  assert(r.proofs[0].theorems?.some((n) => n.endsWith('_bounds0')))
})
test('resource names bind to the local declarations and require actual cleanup', async () => {
  const p = fixture(`declare function take():bigint
 declare function drop(x:bigint):void
 export function clean(x:bigint){const a=take();drop(a);return x}
 export function leak(x:bigint){const a=take();return x}
 export function same(x:bigint,y:bigint){return x===y}`)
  const goal = (id: string) =>
    contract({
      id,
      target: main(id),
      ensures: main('same'),
      resources: [{ acquire: 'take', release: 'drop' }],
    })
  const r = await verify({ ...p, rules: set(goal('clean'), goal('leak')) })
  assert.deepEqual(
    r.proofs.map((p) => p.status),
    ['verified', 'unknown'],
    JSON.stringify(r.diagnostics),
  )
})
test('declarative .ts manifest has no execution path', async () => {
  const { readRules } = await import('../dist/index.js')
  const p = fixture(source, { 'spec.ts': predicates })
  const filename = join(dirname(p.project), 'policy.ts')
  const config = `import {defineRules, contract, ref as symbol} from 'ts2lean'
 export default defineRules({
   apiVersion:1, id:'shop',
   rules:[contract({id:'value',target:symbol('main.ts','id'),ensures:symbol('./spec.ts','exact')})]
 })`
  writeFileSync(filename, config)
  assert.deepEqual(await readRules(filename), set(policy(spec('exact'))))
  for (const code of [
    config + '\nthrow Error("executed")',
    config.replace("'shop'", 'getId()'),
    config.replace("from 'ts2lean'", "from './plugin'"),
  ]) {
    writeFileSync(filename, code)
    await assert.rejects(readRules(filename), /literal data/)
  }
})
