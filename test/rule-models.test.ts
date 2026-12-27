import { test } from 'node:test'
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { dirname, join } from 'node:path'
import { writeFileSync, readFileSync } from 'node:fs'
import {
  defineRules,
  verifyModelRules,
  verify,
  ref,
  stateHook,
  eventProperty,
  pageInvariant,
  type ModelRule,
} from '../dist/index.js'
import { fixture, checked } from './pair-helpers.ts'

const batch = (...rules: ModelRule[]) => defineRules({ apiVersion: 1, mode: 'model', id: 'sdk', rules })
const out = () => dirname(fixture('').project)
test('model DSL verifies lexical ownership, all histories, closed cuts, queue cleanup and capacity', async () => {
  const set = batch(
    {
      id: 'paths',
      kind: 'paths',
      paths: [
        [],
        [
          { op: 'acquire', id: 1, source: ['bind', 10, 1] },
          { op: 'use', id: 1, source: ['alias', 11, 10] },
          { op: 'release', id: 1, source: ['dispose', 11], transfer: 20, service: 11 },
        ],
      ],
    },
    { id: 'poll', kind: 'lifecycle', strategy: 'recurring', actions: [['fire', 'put']], cleanup: ['drop'] },
    {
      id: 'many',
      kind: 'lifecycle',
      strategy: 'collection',
      actions: [['guarded'], ['drain']],
      cleanup: ['drain'],
      fenced: true,
    },
    { id: 'refSlot', kind: 'lifecycle', strategy: 'slot', actions: [['drop', 'put']], cleanup: ['drop'] },
    {
      id: 'cut',
      kind: 'reachability',
      edges: [
        [0, 1],
        [1, 0],
        [3, 2],
      ],
      target: 2,
      reachable: false,
    },
    { id: 'cache', kind: 'capacity', limit: 10, guarded: true },
  )
  const r = await verifyModelRules(set, { out: out() })
  assert(r.rules?.ok, JSON.stringify(r.diagnostic))
  assert.equal(r.obligations.length, 6)
  assert.deepEqual(JSON.parse(readFileSync(join(r.artifacts, 'rules.json'), 'utf8')), set)
})
test('model violation is a proved witness and fails business acceptance', async () => {
  const set = batch(
    {
      kind: 'paths',
      id: 'leak',
      paths: [[], [{ op: 'acquire', id: 1, source: ['bind', 10, 1] }]],
      violation: 1,
    },
    { kind: 'unsafeRun', id: 'lost', actions: ['put', 'put'], initial: 0 },
    { kind: 'lateRegistration', id: 'late', guard: false },
    {
      kind: 'reachability',
      id: 'captured',
      edges: [
        [0, 1],
        [1, 2],
        [2, 1],
      ],
      target: 2,
      reachable: true,
    },
    { kind: 'capacity', id: 'overflow', limit: 4, guarded: false },
  )
  const r = await verifyModelRules(set, { out: out() })
  assert.equal(r.status, 'verified', JSON.stringify(r.diagnostic))
  assert.equal(r.rules?.ok, false)
  assert.deepEqual(
    r.rules.violations,
    set.rules.map((r) => r.id),
  )
})
test('forged alias, bad cleanup, invalid cut and mismatched lowering cannot pass', async () => {
  const bad = batch(
    {
      id: 'aliasDrift',
      kind: 'paths',
      paths: [
        [
          { op: 'acquire', id: 1, source: ['bind', 3, 1] },
          { op: 'release', id: 1, source: ['dispose', 4] },
        ],
      ],
    },
    { id: 'badCleanup', kind: 'lifecycle', strategy: 'slot', actions: [['put']], cleanup: [] },
    {
      id: 'badCut',
      kind: 'reachability',
      edges: [
        [0, 1],
        [1, 2],
      ],
      target: 2,
      reachable: false,
    },
  )
  const r = await verifyModelRules(bad, { out: out() })
  assert.equal(r.status, 'unknown')
  assert(!r.rules?.ok)
  const pair = {
    id: 'renderPage',
    kind: 'lowering' as const,
    source: [
      ['a', 0],
      ['b', 1],
    ] as const,
  }
  const ok = await verifyModelRules(batch({ ...pair, target: pair.source }), { out: out() })
  assert(ok.rules?.ok, JSON.stringify(ok.diagnostic))
  const wrong = await verifyModelRules(
    batch({
      ...pair,
      target: [
        ['b', 0],
        ['a', 1],
      ],
    }),
    { out: out() },
  )
  assert.equal(wrong.status, 'unknown')
})
test('trusted libraries require an exact digest and local theorem inventory', async () => {
  const source = 'theorem known : True := by trivial'
  const library = { source, model: ['closed library'] }
  const rule = {
    kind: 'library' as const,
    id: 'sdk',
    sha256: createHash('sha256').update(source).digest('hex'),
    theorems: ['known'],
  }
  await assert.rejects(
    verifyModelRules(batch(rule), { out: out(), library: { ...library, source: source + ' ' } }),
    /stale/,
  )
  assert.throws(() => batch({ ...rule, theorems: ['known', 'known'] }))
  assert.throws(() => batch({ ...rule, source } as never))
  assert.throws(() => batch({ kind: 'unsafeRun', id: 'bad', actions: ['admit' as never], initial: 0 }))
  const missing = await verifyModelRules(batch({ ...rule, theorems: ['known', 'missing'] }), {
    out: out(),
    library,
  })
  assert.equal(missing.status, 'unknown')
  assert((await verifyModelRules(batch(rule), { out: out(), library })).rules?.ok)
})
test('symbolic reads actual annotated arrays and arithmetic without replacing the implementation', async () => {
  const p = fixture(
    `import {subtotal} from './amount.js'
  type Item={n:number,p:number}
  /** @domain -10 10 @length 3 @prove result.sum >= -300 && result.sum <= 300 @prove result.n===3 */
  export function invoice(xs:readonly Item[]){
    let sum=0;for(const x of xs) sum+=subtotal(x.n,x.p)
    return {sum,n:xs.length}
  }
  /** @domain 0 2 @prove result > x */
  export function other(x:number){return x}`,
    { 'amount.ts': 'export function subtotal(n:number,p:number){return n*p}' },
  )
  const rule = { id: 'bill', file: 'main.ts', name: 'invoice', syntax: 'expression' as const }
  const symbolic = defineRules({ apiVersion: 1, mode: 'symbolic', id: 'invoice', rules: [rule] })
  const r = await verify({ ...p, symbolic })
  assert(r.ok, JSON.stringify(r.diagnostics))
  checked(r.proofs[0])
  assert(r.proofs[0].theorems?.includes('RuleCert.product_range'))
  assert.equal(r.proofs[0].source.file, p.files[0])
  writeFileSync(
    join(dirname(p.project), 'amount.ts'),
    'export function subtotal(n:number,p:number){return n*p+1}',
  )
  const bad = await verify({ ...p, symbolic })
  assert(!bad.ok)
  assert.equal(bad.proofs[0].status, 'counterexample', JSON.stringify(bad.diagnostics))
  assert.equal(bad.proofs[0].violation?.code, 'CONTRACT_FAILED')
  assert.deepEqual(Object.values(bad.proofs[0].witness!), Array(6).fill('-10'))
  assert(bad.proofs[0].theorems?.includes('ts2lean.F0_counterexample'))
  const missing = await verify({ ...p, symbolic: { ...symbolic, rules: [{ ...rule, name: 'omitted' }] } })
  assert(!missing.ok && missing.diagnostics.some((d) => d.code === 'RULE_TARGET'))
})
test('multiple state slots, event payload and independent render snapshots', async () => {
  const p = fixture('export function valid(s:{n:bigint,open:boolean}){return s.n>=0n&&s.n<=5n}')
  const dir = dirname(p.project)
  writeFileSync(
    p.project,
    JSON.stringify({
      compilerOptions: { types: [], strict: true, jsx: 'preserve', target: 'es2022' },
      include: ['*.tsx', '*.ts'],
    }),
  )
  writeFileSync(
    join(dir, 'ui.ts'),
    `export declare function useState<T>(x:T):[T,(f:T|((n:T)=>T))=>void]
    export declare function Button(p:{onPress?:(v:boolean)=>void,onClick?:()=>void}):any`,
  )
  const code = `import {useState,Button} from './ui.js'
  export function Page(){
    const [n,setN]=useState<bigint>(0n)
    const [open,setOpen]=useState<boolean>(false)
    return <Button onPress={v=>setOpen(v)} onClick={()=>setN(n<5n?n+1n:n)}/>
  }`
  const page = join(dir, 'page.tsx')
  const rules = defineRules({
    apiVersion: 1,
    id: 'pages',
    mappings: [
      stateHook({
        symbol: ref('./ui.js', 'useState'),
        initialArg: 0,
        valueSlot: 0,
        setterSlot: 1,
        update: 'functional-or-value',
        scheduling: 'serial',
      }),
      eventProperty({ component: ref('./ui.js', 'Button'), prop: 'onPress', payload: 'boolean' }),
      eventProperty({ component: ref('./ui.js', 'Button'), prop: 'onClick', payload: 'none' }),
    ],
    rules: [
      pageInvariant({
        id: 'page',
        target: ref('page.tsx', 'Page'),
        predicate: ref('main.ts', 'valid'),
        captures: 'snapshot',
      }),
    ],
  })
  writeFileSync(page, code)
  const good = await verify({ project: p.project, rules, compose: true })
  assert(good.ok, JSON.stringify(good.diagnostics))
  checked(good.proofs[0])
  assert(good.proofs[0].rule?.history)
  writeFileSync(page, code.replace('n<5n', 'n<=5n'))
  const bad = await verify({ project: p.project, rules })
  assert.equal(bad.proofs[0].status, 'unknown')
})

test('worklist covers the exact reachable set, excluding duplicates and out-of-order discovery', async () => {
  const rule = {
    kind: 'worklist' as const,
    id: 'dirty',
    edges: [
      [0, 2],
      [2, 1],
      [1, 2],
      [3, 4],
    ] as [number, number][],
    root: 0,
    order: [2, 1],
  }
  const result = await verifyModelRules(batch(rule), { out: out() })
  assert(result.rules?.ok, JSON.stringify(result.diagnostic))
  const wrong = await verifyModelRules(
    batch(...[[2], [2, 1, 2], [1, 2], [2, 1, 3]].map((order, i) => ({ ...rule, id: 'bad' + i, order }))),
    { out: out() },
  )
  assert.equal(wrong.status, 'unknown')
  const log = readFileSync(wrong.log!, 'utf8')
  assert.equal(log.match(/Worklist.replay .* = true/g)?.length, 4)
  assert.equal(log.match(/is false/g)?.length, 4)
})
test('symbolic induction uses the declared initial state and checks all histories', async () => {
  const p = fixture(`function init(){return 0}
  function broken(){return -1}
  /** @requires n>=0 && n<=5 @prove result=>result>=0 */
  export function step(n:number,inc:boolean){return inc&&n<5?n+1:n}`)
  const run = (initial: string) =>
    verify({
      ...p,
      symbolic: defineRules({
        mode: 'symbolic',
        apiVersion: 1,
        id: 'demo',
        rules: [{ id: 'move', file: 'main.ts', name: 'step', syntax: 'arrow', initial, unroll: 8 }],
      }),
    })
  const good = await run('init')
  assert(good.ok, JSON.stringify(good.diagnostics))
  assert(good.proofs[0].theorems?.some((n) => n.endsWith('_invariant')))
  const wrong = await run('broken')
  assert.equal(wrong.ok, false)
  assert.equal(wrong.proofs[0].violation?.code, 'INVALID_INITIAL_STATE')
})

test('symbolic rules check wide array endpoints and settled Promise domains directly', async () => {
  const p = fixture(`
  /** @length 33 @prove result === 33 */
  export function wide(xs:number[]){return xs.length}
  /** @length 33 @prove result === 32 */
  export function badWide(xs:number[]){return xs.length}
  /** @length 64 @domain 0 200 @prove result <= 200 */
  export function last(xs:number[]){return xs[63]}
  /** @domain 0 10000 @prove result >= 0 && result <= 10000 */
  export async function get(p: Promise<number>){try{return await p}catch{return 0}}
  `)
  const rules = ['wide', 'badWide', 'last', 'get'].map((name) => ({
    id: name,
    file: 'main.ts',
    name,
    syntax: 'expression' as const,
  }))
  const report = await verify({
    ...p,
    symbolic: defineRules({ mode: 'symbolic', apiVersion: 1, id: 'app', rules }),
  })
  assert.deepEqual(
    report.proofs.map((x) => x.status),
    ['verified', 'counterexample', 'verified', 'verified'],
    JSON.stringify(report.diagnostics),
  )
  assert.equal(report.proofs[1].violation?.code, 'CONTRACT_FAILED')
})
