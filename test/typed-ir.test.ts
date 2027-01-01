import assert from 'node:assert/strict'
import { writeFileSync } from 'node:fs'
import { join, dirname } from 'node:path'
import { test } from 'node:test'
import { contract, defineRules, ref, verify } from '../dist/index.js'
import { withProject, Failure } from '../compiler/dist/compiler/project.js'
import { compileBodies } from '../compiler/dist/compiler/scriptc.js'
import { scalarBody } from '../compiler/dist/compiler/scriptc-ir.js'
import { checked, fixture } from './pair-helpers.ts'
import * as ts from 'typescript/unstable/ast'

async function scopes(p: ReturnType<typeof fixture>, expected: Record<string, string[]>, unroll?: number) {
  await withProject(p, async ({ checker, targets, certified, compilerOptions, diagnostics }) => {
    assert.deepEqual(diagnostics, [])
    const bodies = await compileBodies([...certified.values()], certified, checker, compilerOptions, {
      unroll,
    })
    for (const [name, ops] of Object.entries(expected)) {
      const fn =
        targets.find((t) => t.name === name)?.fn ?? [...certified.values()].find((t) => t.name === name)?.fn
      assert.ok(fn && ts.isFunctionDeclaration(fn) && fn.body, name)
      const region = bodies.get(fn.body)
      if (region instanceof Failure) throw region
      assert.ok(region && !region.inputs, name)
      const ir = JSON.stringify(region.fn.body)
      for (const op of ops)
        assert.ok(ir.includes('"kind":"' + op + '"'), name + ' / ' + op + ' ' + ir.slice(0, 600))
    }
  })
}

test('typed scopes preserve optional tags, typeof refinement, truth tests and record order', async () => {
  const p = fixture(`/** @prove r=>r===(o!==undefined && o.max!==undefined && o.max!==0 && ok) */
export function enabled(o:{max?:number}|undefined,ok:boolean){if(o?.max&&ok)return true;return false}
/** @prove r=>r===(p.s!==undefined && p.s!=="") */
export function has(p:{s?:string}){return typeof p.s==="string"&&p.s.length>0}
/** @prove r=>r===(a===b) */
export function eq(a:string|undefined,b:string|undefined){return a===b}
/** @prove r=>r.z===n && r.a===n+1n */
export function pair(n:bigint){return {z:n,a:n+1n}}
/** @prove r=>r===1 */
export function sized(xs:bigint[]){return xs.length}
/** @prove r=>true */
export function strict(x:bigint){return typeof (1n/x)==="bigint"}
/** @prove r=>r===(x===""?"fallback":x) */
export function text(x:string){return x||"fallback"}`)
  await scopes(p, {
    enabled: ['optChain', 'chainRecv'],
    has: ['unionIsTag', 'unionNarrow', 'strIntrinsic'],
    eq: ['unionEq'],
    pair: ['recordLit'],
    sized: ['arrIntrinsic'],
    strict: ['seqExpr'],
    text: ['logical'],
  })
  const r = await verify(p)
  assert.equal(r.proofs.length, 7)
  for (const i of [0, 1, 2, 3, 6]) checked(r.proofs[i])
  assert.equal(r.proofs[4].violation?.code, 'CONTRACT_FAILED', JSON.stringify(r.diagnostics))
  assert.equal(r.proofs[5].violation?.code, 'DIVISION_BY_ZERO')
})

test('typed loop exits run finally on continue, throw and return, with explicit cutoff', async () => {
  const p = fixture(`/** @requires n>=0 && n<=2
 * @prove r=>r===n */
export function count(n:number){let x=0;for(let i=0;i<n;i++){try{continue}finally{x++}}return x}
/** @prove r=>r===42n */
export function override(x:bigint){try{if(x<0n)throw x;return x}finally{return 42n}}
/** @prove r=>r===0n */
export function caught(x:bigint){try{if(x===0n)throw undefined;throw x}catch{return 0n}}
/** @prove r=>r<=0n */
export function cutoff(n:bigint){let x=n;while(x>0n){let y=x-1n;x=y}return x}
/** @prove r=>true */
export function unhandled(x:boolean){if(x)throw null;return x}`)
  await scopes(
    p,
    {
      count: ['for', 'tryCatch', 'continue'],
      override: ['tryCatch', 'throw'],
      caught: ['tryCatch', 'unitLit'],
      unhandled: ['throw', 'unitLit'],
      cutoff: ['while'],
    },
    2,
  )
  const r = await verify({ ...p, unroll: 2 })
  assert.equal(r.proofs.length, 5)
  r.proofs.slice(0, 3).forEach(checked)
  assert.equal(r.proofs[3].violation?.code, 'UNROLL_LIMIT', JSON.stringify(r.diagnostics))
  assert.equal(r.proofs[4].violation?.code, 'NO_NORMAL_RETURN')
})

test('custom rules bind actual imported definitions, including calls in the predicate', async () => {
  const p = fixture(
    `import {step as advance} from './helper.js'
export function next(x:bigint){return advance(x)}`,
    {
      'helper.ts': 'export function step(x:bigint){return x+1n}',
      'spec.ts': `import {step as next} from './helper.js'
export function exact(x:bigint,r:bigint){return r===next(x)&&r===x+1n}`,
    },
  )
  const rules = defineRules({
    apiVersion: 1,
    id: 'counter',
    rules: [contract({ id: 'advance', target: ref('main.ts', 'next'), ensures: ref('spec.ts', 'exact') })],
  })
  await scopes(p, { next: ['callValue'], exact: ['callValue'] })
  const r = await verify({ ...p, rules, compose: true })
  assert.ok(r.ok, JSON.stringify(r.diagnostics))
  checked(r.proofs[0])
  const theorem = r.proofs[0].rule?.theorem
  assert.ok(theorem && r.composition?.claims.includes(theorem))
  writeFileSync(join(dirname(p.project), 'helper.ts'), 'export function step(x:bigint){return x-1n}')
  const changed = await verify({ ...p, rules })
  assert.equal(changed.ok, false)
  assert.equal(changed.proofs[0].status, 'unknown', JSON.stringify(changed.diagnostics))
  assert.ok(!changed.proofs[0].leanModule)
  assert.notEqual(changed.proofs[0].coreDigest, r.proofs[0].coreDigest)
})

test('unknown tags and missing function bindings cannot become pure values', async () => {
  const p = fixture(`function step(x:bigint){return x+1n}
/** @prove r=>true */
export function read(x:bigint|null){return x===null}
/** @prove r=>true */
export function caller(x:bigint){return step(x)}`)
  await withProject(p, async ({ checker, targets, certified }) => {
    const bodies = await compileBodies(targets, certified, checker)
    const fail = (msg: string): never => {
      throw Error(msg)
    }
    for (const { fn, name } of targets) {
      assert.ok(ts.isFunctionDeclaration(fn) && fn.body)
      const b = bodies.get(fn.body)
      assert.ok(b && !(b instanceof Failure))
      const ret = b.fn.body[0]
      assert.ok(ret.kind === 'return' && ret.value)
      if (name === 'read') {
        assert.equal(ret.value.kind, 'unionIsTag')
        ret.value.tag = 100
        assert.throws(
          () =>
            scalarBody(
              b,
              [
                {
                  kind: 'variable',
                  text: 'x',
                  sort: {
                    fields: [
                      ['tag', 'Int'],
                      ['payload', 'Int'],
                    ],
                    nullable: [0, 1],
                  },
                },
              ],
              () => 'v',
              fail,
            ),
          /Unknown scriptc union arm/,
        )
      } else {
        assert.equal(name, 'caller')
        assert.throws(
          () => scalarBody(b, [{ kind: 'variable', text: 'x', sort: 'Int' }], () => 'v', fail),
          /Invalid scriptc signature/,
        )
      }
    }
  })
})

test('expressions in callbacks compile as closed scopes and capture the real Math binding', async () => {
  const p = fixture(`/** @requires xs.length===1
 * @prove r=>r===(xs[0]<0?0:xs[0]) */
export function clamp(xs:number[]){return xs.map(x=>Math.max(0,x))[0]}`)
  await withProject(p, async ({ checker, targets, certified }) => {
    const regions = await compileBodies(targets, certified, checker)
    const entry = [...regions].find(([n]) => n.getText() === 'Math.max(0,x)')
    assert.ok(entry && !(entry[1] instanceof Failure) && !entry[1].inputs)
    assert.ok(JSON.stringify(entry[1].fn.body).includes('math.max'))
  })
  const r = await verify(p)
  checked(r.proofs[0])
})

test('safety preserves strict computations on throws with a nonboolean return type', async () => {
  const p = fixture(`export function abrupt(x:bigint){if(x===0n)throw x;return x}`)
  const r = await verify({ ...p, command: 'safety', checks: ['nullSafety'] })
  assert.equal(r.proofs.length, 1, JSON.stringify(r.diagnostics))
  checked(r.proofs[0])
})
