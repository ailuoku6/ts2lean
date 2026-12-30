import assert from 'node:assert/strict'
import { pair, fn, contract, unsupported, invalid } from './pair-helpers.ts'

function property(
  name: string,
  params: string,
  body: string,
  post: string,
  wrong: string,
  input: string,
  proof?: string,
) {
  pair('P0-' + name, fn(params, post, body), fn(params, wrong, body), { input, proof })
}
const list = 'xs:bigint[]'
const set = 'xs:ReadonlySet<bigint>'
const empty = '(fun _ => False)'
const one = '(fun z => z=1)'
const mixed = '(fun z => z=1 ∨ z=0)'
for (const [kind, params, none, single, two] of [
  ['list', list, '[]', '[1]', '[0,1]'],
  ['set', set, empty, one, mixed],
]) {
  const all = 'forall(xs,x=>x>0n)'
  const any = 'exists(xs,x=>x>0n)'
  const allEmpty = 'forall(xs,x=>false)'
  const anyEmpty = 'exists(xs,x=>true)'
  const spec = (branch: string, good: string, bad: string, input: string, proof?: string) =>
    property('05 ' + kind + ' ' + branch, params, 'return xs', good, bad, input, proof)
  spec('universal empty', 'forall(xs,x=>true)', '!' + allEmpty, none)
  spec('existential empty', '!exists(xs,x=>false)', anyEmpty, none)
  spec('universal holds', 'iff(' + all + ',!exists(xs,x=>x<=0n))', '!' + all, single)
  spec(
    'universal fails',
    'iff(' + all + ',!exists(xs,x=>x<=0n))',
    all,
    two,
    kind === 'set' ? 'have bad := h 0 (by simp); simp at bad' : undefined,
  )
  spec(
    'existential holds',
    'iff(' + any + ',!forall(xs,x=>x<=0n))',
    '!' + any,
    two,
    kind === 'set' ? 'apply h; exact ⟨1, by simp, by decide⟩' : undefined,
  )
  spec(
    'existential fails',
    'iff(' + any + ',!forall(xs,x=>x<=0n))',
    any,
    kind === 'set' ? '(fun z => z=0)' : '[0]',
  )
}
for (const left of [false, true])
  for (const right of [false, true]) {
    for (const op of ['implies', 'iff']) {
      const truth = op === 'iff' ? left === right : !left || right
      const expression = `${op}(${left},${right})`
      const good = truth ? expression : '!' + expression
      const bad = truth ? '!' + expression : expression
      pair(
        `P0-06 scalar ${op} ${left} ${right}`,
        fn('n:bigint', good, 'return n'),
        fn('n:bigint', bad, 'return n'),
        contract,
      )
      property(`06 structural ${op} ${left} ${right}`, list, 'return xs.map(x=>x)', good, bad, '[]')
    }
  }
property('06 list subset direction', list, 'return xs.filter(x=>x>0n)', 'subset(r,xs)', 'subset(xs,r)', '[0]')
property(
  '06 set subset direction',
  set,
  'const s=new Set(xs);s.delete(1n);return s',
  'subset(r,xs)',
  'subset(xs,r)',
  one,
  'have bad := h 1 rfl; simp at bad',
)
property(
  '06 list equality includes multiplicity',
  list + ',ys:bigint[]',
  'return xs',
  'equal(r,xs)',
  'implies(subset(r,ys)&&subset(ys,r),equal(r,ys))',
  '[1,1] [1]',
)
property(
  '06 list equality includes order',
  list + ',ys:bigint[]',
  'return xs',
  'equal(r,xs)',
  'implies(subset(r,ys)&&subset(ys,r)&&r.length===ys.length,equal(r,ys))',
  '[1,2] [2,1]',
)
property(
  '06 set equality',
  set + ',ys:Set<bigint>',
  'return new Set(xs)',
  'equal(r,xs)',
  'equal(r,ys)',
  empty + ' ' + one,
  'have bad := congrFun h 1; simp at bad',
)
property(
  '06 record equality',
  'a:Record<string,bigint>,b:Record<string,bigint>',
  'return a',
  'equal(r,a)',
  'equal(r,b)',
  '(fun _ => none) (fun z => if z=0 then some 1 else none)',
  'have bad := congrFun h 0; simp at bad',
)
pair(
  'P0-06 bigint equality',
  fn('x:bigint', 'equal(r,x)', 'return x'),
  fn('x:bigint', 'equal(r,x+1n)', 'return x'),
  contract,
)
pair(
  'P0-06 text equality',
  fn('x:string', 'equal(r,x)', 'return x'),
  fn('x:string', "equal(r,'a')", 'return x'),
  {
    violation: 'CONTRACT_FAILED',
    inspect(p) {
      assert.equal(p.witness?.x, '')
    },
  },
)
for (const [op, expected, wrong, input] of [
  ['===', 'x===0n', 'x!==0n', '0'],
  ['!==', 'x!==0n', 'x===0n', '1'],
  ['>', 'x>0n', 'x>=0n', '0'],
  ['<', 'x<0n', 'x<=0n', '0'],
  ['>=', 'x>=0n', 'x>0n', '0'],
  ['<=', 'x<=0n', 'x<0n', '0'],
  ['&&', 'x>0n && x<2n', 'x>0n || x<2n', '0'],
  ['||', 'x<0n || x>1n', 'x<0n && x>1n', '2'],
]) {
  const body = 'return xs.filter(x=>' + expected + ')'
  property(
    '06 predicate ' + op,
    list,
    body,
    'equal(r,xs.filter(x=>' + expected + '))',
    'equal(r,xs.filter(x=>' + wrong + '))',
    '[' + input + ']',
  )
}
pair(
  'P0-06 premise guards partial scalar expression',
  fn('v:{x:bigint}|null', 'implies(v!==null,v!.x===r)', 'return v===null?0n:v.x'),
  fn('v:{x:bigint}|null', 'implies(v===null,v!.x===r)', 'return v===null?0n:v.x'),
  { violation: 'NULL_DEREFERENCE' },
)
pair(
  'P0-06 iff resolves same-named module function',
  fn('n:bigint', '!iff(true,true)', 'return n'),
  fn('n:bigint', 'iff(true,true)', 'return n'),
  contract,
  'function iff(a:boolean,b:boolean){return false}',
)
pair(
  'P0-06 reject incompatible equality carriers',
  fn(list, 'equal(r,xs)', 'return xs'),
  fn(list, 'equal(r,1n)', 'return xs'),
  { ...unsupported, message: /Expected List Int/ },
)
pair(
  'P0-05 reject nonboolean predicate',
  fn(list, 'forall(r,x=>x===x)', 'return xs'),
  fn(list, 'forall(r,x=>x)', 'return xs'),
  invalid,
)
