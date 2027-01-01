import assert from 'node:assert/strict'
import { test } from 'node:test'
import { readFileSync } from 'node:fs'
import { join } from 'node:path'
import { verify } from '../dist/index.js'
import { withProject, Failure } from '../compiler/dist/compiler/project.js'
import { compileBodies } from '../compiler/dist/compiler/scriptc.js'
import { scalarBody } from '../compiler/dist/compiler/scriptc-ir.js'
import { checked, fixture } from './pair-helpers.ts'

test('scriptc keeps value-position updates, both branch states and strict evaluation', async () => {
  const source = `/** @prove r=>r===x+1n */
export function after(x:bigint){let t=x;const old=t++;return t}
/** @requires x>=0 && x<=100
 * @prove r=>r===x+x+1 */
export function both(x:number){let t=x;const old=t++;return old+t}
/** @prove r=>r===x+1n */
export function before(x:bigint){let t=x;return ++t}
/** @prove r=>r===(up?x+2n:x-1n) */
export function choose(x:bigint,up:boolean){let t=x;if(up)t+=2n;else t--;return t}
/** @prove r=>true */
export function guard(数:bigint){ /*中文*/return 数!==0n && 1n/数>0n}
/** @prove r=>true */
export function bad(x:bigint){ /*🦊*/let v=2n/x;v=1n;return v}
/** @prove r=>r===x */
export function divide(x:bigint){let t=x;t/=1n;return t}`
  const project = fixture(source)
  const r = await verify(project)
  for (const [i, p] of r.proofs.entries()) if (i !== 5) checked(p)
  assert.equal(r.proofs.length, 7)
  assert.equal(r.proofs[5].violation?.code, 'DIVISION_BY_ZERO')
  assert.equal(r.proofs[5].violation?.source.file, project.files[0])
  assert.equal(r.proofs[5].violation?.source.line, 13)
  assert.equal(r.proofs[5].violation?.source.column, source.split('\n')[12].indexOf('2n/x') + 1)
  assert.doesNotMatch(
    readFileSync(join(r.artifacts, 'F5.core.json'), 'utf8'),
    /ts2lean-scriptc-|__ts2lean_root/,
  )
})

test('scriptc compiles contract-only helpers and array arithmetic, preserving input order', async () => {
  const p = fixture(`function spec(x:bigint,y:bigint){return x-y}
 /** @requires xs.length===2
  * @prove r=>r===spec(xs[0],xs[1]) */
 export function diff(xs:readonly bigint[]){return xs[0]-xs[1]}`)
  await withProject(p, async ({ checker, targets, certified }) => {
    const bodies = await compileBodies(targets, certified, checker)
    assert.deepEqual(
      [...bodies.keys()].map((n) => n.getText()).sort(),
      ['{return x-y}', 'xs[0]-xs[1]', '0', '1', 'xs.length===2', 'r===spec(xs[0],xs[1])', '0', '1'].sort(),
    )
    for (const [node, b] of bodies) {
      if (b instanceof Failure) throw b
      assert.equal(b.fn.body[0].kind, 'return')
      if (node.getText() !== 'xs[0]-xs[1]') continue
      assert.ok(b.inputs)
      assert.deepEqual(
        b.inputs.map((x) => x.getText()),
        ['xs[0]', 'xs[1]'],
      )
      const ret = b.fn.body[0]
      assert.ok(ret.kind === 'return' && ret.value?.kind === 'libCall')
      const args = ret.value.args
      const lower = () =>
        scalarBody(
          b,
          [
            { kind: 'literal', sort: 'Int', text: '4' },
            { kind: 'literal', sort: 'Int', text: '1' },
          ],
          () => 'v0',
          (msg) => {
            throw Error(msg)
          },
          true,
        )
      assert.equal(lower().kind, 'binary')
      args.reverse()
      assert.throws(lower, /Reordered/)
      args.reverse()
      Object.assign(ret.value, { fn: 'unknown.runtime' })
      assert.throws(lower, /Unsupported scriptc runtime/)
    }
  })
  const r = await verify(p)
  checked(r.proofs[0])
})

test('a scriptc lowering refusal cannot fall back or invalidate a sibling', async () => {
  const p = fixture(`/** @prove r=>true */
 export function imprecise(){return 0.1}
 /** @prove r=>r===x+1n */
 export function next(x:bigint){let y=x;return ++y}`)
  const r = await verify({ ...p, command: 'emit' })
  assert.deepEqual(
    r.proofs.map((p) => p.status),
    ['unsupported', 'emitted'],
  )
  assert.match(r.diagnostics[0].message, /exact model/)
})

test('scriptc maps union arms by TypeScript kind and only evaluates the selected default', async () => {
  const p = fixture(`/** @prove r=>r===7n */
export function choose(x:bigint|null){return x??7n}
/** @requires p!=null
 * @prove r=>r===p!.z */
export function access(p:{z:bigint,a:boolean}|null|undefined){return p?.z??(1n/0n)}
/** @prove r=>true */
export function absent(p:{x:bigint}|null){return p?.x??(1n/0n)}
/** @prove r=>true */
export function asserted(p:{x:bigint}|null){return p!.x??1n}`)
  await withProject(p, async ({ checker, targets, certified }) => {
    const regions = await compileBodies(targets, certified, checker)
    const values = [...regions.values()]
      .filter((b) => b instanceof Failure || !b.inputs)
      .map((b) => {
        if (b instanceof Failure) throw b
        const ret = b.fn.body[0]
        assert.ok(ret.kind === 'return' && ret.value?.kind === 'nullish')
        return ret.value.left.kind
      })
    assert.deepEqual(values, ['varRef', 'optChain', 'optChain'])
  })
  const result = await verify(p)
  assert.deepEqual(
    result.proofs.map((p) => p.status),
    ['counterexample', 'verified', 'counterexample', 'counterexample'],
    JSON.stringify(result.diagnostics),
  )
  assert.equal(result.proofs[2].violation?.code, 'DIVISION_BY_ZERO')
  assert.equal(result.proofs[3].violation?.code, 'NULL_DEREFERENCE')
})

test('scriptc owns destructuring, switch fall-through and contextual callback blocks', async () => {
  const p = fixture(`/** @prove r=>r===p.a+p.b */
export function unpack(p:{b:bigint,a:bigint}){const {a,b}=p;return a+b}
/** @prove r=>r===(k===0?3n:k===1?2n:0n) */
export function dispatch(k:number){let n=0n;switch(k){case 0:n++;case 1:n+=2n;break;default:n=0n}return n}
/** @requires xs.length===1
 * @prove r=>r===xs[0]+1n */
export function callback(xs:bigint[]){return xs.map(x=>{let n=x;return ++n})[0]}`)
  await withProject(p, async ({ checker, targets, certified }) => {
    const bodies = await compileBodies(targets, certified, checker)
    const blocks = [...bodies.values()].flatMap((b) => {
      if (b instanceof Failure) throw b
      return b.inputs ? [] : [b.fn.body]
    })
    assert.equal(blocks.length, 3)
    assert.ok(blocks[0].some((s) => s.kind === 'varDecl' && s.init?.kind === 'recordGet'))
    assert.ok(blocks[1].some((s) => s.kind === 'switch'))
    assert.ok(blocks[2].some((s) => s.kind === 'return' && s.value?.kind === 'seqExpr'))
  })
  const r = await verify(p)
  assert.equal(r.proofs.length, 3)
  r.proofs.forEach(checked)
})

test('scriptc updates and source spans are shared by safety and business checks', async () => {
  const p = fixture(`/** @prove r=>true */
export function mayFail(x:bigint,p:{a:bigint}|null){
  let n=x
  /** @assert n===x */
  n*=2n
  return n>0n && p!.a===n
}`)
  await withProject(p, async ({ checker, targets, certified }) => {
    const bodies = await compileBodies(targets, certified, checker)
    const compiled = new Map([...bodies].map(([n, r]) => [n.getText(), r]))
    for (const key of ['n===x', 'n*=2n', 'n>0n && p!.a===n', 'true']) {
      const b = compiled.get(key)
      assert.ok(b && !(b instanceof Failure), key)
      if (key === 'n*=2n') assert.equal(b.fn.body[0].kind, 'assign')
      if (key === 'n===x') assert.equal(b.site(b.fn.loc).line, 4)
    }
  })
  for (const command of ['safety', 'check'] as const) {
    const r = await verify(command === 'safety' ? { ...p, command, checks: ['nullSafety'] } : p)
    assert.equal(r.proofs[0].violation?.code, 'NULL_DEREFERENCE', JSON.stringify(r.diagnostics))
    assert.equal(r.proofs[0].violation?.source.line, 6)
  }
})

test('an isolated module resolves project type aliases and rejects only the refused root', async () => {
  const p = fixture(
    `import type {Amount,Pair} from './types.js'
/** @prove r=>r===(x??9n) */
export function value(x:Amount|null){return x??9n}
/** @prove r=>true */
export function rejected(){debugger;return 1n}
/** @prove r=>r===p.a */
export function field(p:Pair){const {a}=p;return a}`,
    {
      'types.ts': 'export type Amount=bigint;export interface Pair {b:boolean;a:Amount}',
    },
  )
  const result = await verify({ ...p, command: 'emit' })
  assert.deepEqual(
    result.proofs.map((x) => x.status),
    ['emitted', 'unsupported', 'emitted'],
    JSON.stringify(result.diagnostics),
  )
  assert.match(result.diagnostics[0].message, /scriptc SC1090/)
  assert.equal(result.diagnostics[0].file, p.files[0])
})

test('folding a constant guard preserves lazy reads and erased assertions', async () => {
  const p = fixture(`/** @requires xs.length===1
 * @prove r=>r===0n */
export function skip(xs:bigint[]){return false?xs[5]:0n}
/** @requires xs.length===1
 * @prove r=>!r */
export function skipAnd(xs:bigint[]){return (false)&&xs[1]===0n}
/** @prove r=>r===(x===1n) */
export function erased(x:bigint|null){return x! === 1n}
/** @requires xs.length===1
 * @prove r=>true */
export function take(xs:bigint[]){return true?xs[5]:0n}`)
  const r = await verify(p)
  assert.equal(r.proofs.length, 4)
  r.proofs.slice(0, 3).forEach(checked)
  assert.equal(r.proofs[3].violation?.code, 'INDEX_OUT_OF_BOUNDS', JSON.stringify(r.diagnostics))
})
