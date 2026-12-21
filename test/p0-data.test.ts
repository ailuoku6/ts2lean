import { fn, pair, unsupported } from './pair-helpers.ts'

// Each row fixes the contract and mutates one computation. The witness uses
// the generated Lean binder order. Text is encoded by UTF-16 code unit + 1.
function data(
  name: string,
  params: string,
  post: string,
  good: string,
  bad: string,
  input: string,
  types = '',
  tags = '',
  proof?: string,
) {
  const make = (e: string) => fn(params, post, 'return ' + e, tags, types)
  pair('P0-' + name, make(good), make(bad), { input, proof })
}
const xs = 'xs:readonly bigint[]'
data('01 map preserves every element', xs, 'equal(r,xs)', 'xs.map(x=>x)', 'xs.map(x=>x+1n)', '[0]')
data(
  '01 map preserves length',
  'xs:Array<bigint>',
  'r.length===xs.length',
  'xs.map(x=>x*2n)',
  'xs.filter(x=>x>0n)',
  '[0]',
)
data(
  '01 filter keeps matching items',
  xs,
  'equal(r,xs.filter(x=>x>0n))',
  'xs.filter(x=>x>0n)',
  'xs.filter(x=>x>=0n)',
  '[0]',
)
data(
  '01 filter drops nonmatches',
  xs,
  'forall(r,x=>x>0n)',
  'xs.filter(x=>x>0n)',
  'xs.filter(x=>x<0n)',
  '[-1]',
)
data(
  '01 filter respects length bound',
  'xs:bigint[], ys:bigint[]',
  'r.length<=xs.length',
  'xs.filter(x=>x<3n)',
  'ys.filter(x=>x<3n)',
  '[] [1]',
)
data(
  '01 string elements and empty string',
  'xs:ReadonlyArray<string>',
  "forall(r,x=>x!=='')",
  "xs.filter(x=>x!=='')",
  "xs.filter(x=>x==='')",
  '[0]',
)
data('01 reduce base on empty list', xs, 'r>=0n', 'xs.reduce((a,x)=>a,0n)', 'xs.reduce((a,x)=>a,-1n)', '[]')
data(
  '01 reduce step on negative input',
  xs,
  'r>=0n',
  'xs.reduce((a,x)=>a+(x<0n?-x:x),0n)',
  'xs.reduce((a,x)=>a+x,0n)',
  '[-1]',
)
data(
  '01 reduce order and initial value',
  xs,
  'r===xs.reduce((a,x)=>a-x,1n)',
  'xs.reduce((a,x)=>a-x,1n)',
  'xs.reduce((a,x)=>x-a,1n)',
  '[0]',
)
data('01 every true on empty', xs, 'iff(r,forall(xs,x=>x>0n))', 'xs.every(x=>x>0n)', 'xs.some(x=>x>0n)', '[]')
data(
  '01 every rejects a single failing member',
  xs,
  'iff(r,forall(xs,x=>x>0n))',
  'xs.every(x=>x>0n)',
  'xs.every(x=>x>=0n)',
  '[1,0]',
)
data('01 some false on empty', xs, 'iff(r,exists(xs,x=>x>0n))', 'xs.some(x=>x>0n)', 'xs.every(x=>x>0n)', '[]')
data(
  '01 some finds later member',
  xs,
  'iff(r,exists(xs,x=>x>0n))',
  'xs.some(x=>x>0n)',
  'xs.some(x=>x>1n)',
  '[0,1]',
)
data(
  '01 quantified precondition',
  xs,
  'forall(r,x=>x>=1n)',
  'xs.map(x=>x+1n)',
  'xs.map(x=>x-1n)',
  '[0] (by simp)',
  '',
  '@requires forall(xs,x=>x>=0n)',
)
data(
  '01 callback captures outer binder',
  xs + ', k:bigint',
  'equal(r,xs.map(x=>x+k))',
  'xs.map(x=>x+k)',
  'xs.map(k=>k+k)',
  '[0] 1',
)

const map = 'a:ReadonlyMap<bigint,bigint>,k:bigint,v:bigint'
const set = 'a:ReadonlySet<bigint>,k:bigint'
const table = 'a:Record<string,bigint>,k:string,v:bigint'
const empty = '(fun _ => none) 0 1'
const present = '(fun z => if z=0 then some 2 else none) 0 1'
const absentSet = '(fun _ => False) 0'
const presentSet = '(fun z => z=0) 0'
function update(name: string, params: string, post: string, good: string, bad: string, input: string) {
  const make = (ops: string) =>
    fn(params, post, `const b=new ${params === map ? 'Map' : 'Set'}(a);${ops};return b`)
  pair('P0-02 ' + name, make(good), make(bad), { input })
}
update('Map insert missing key', map, 'r.has(k)', 'b.set(k,v)', 'b.set(k+1n,v)', empty)
update('Map overwrite existing key', map, 'r.get(k)===v', 'b.set(k,v)', 'b.set(k,v+1n)', present)
update('Map last write wins', map, 'v===r.get(k)', 'b.set(k,0n);b.set(k,v)', 'b.set(k,v);b.set(k,0n)', empty)
update('Map delete present key', map, '!r.has(k)', 'b.delete(k)', 'b.delete(k+1n)', present)
update('Map delete absent key', map, '!r.has(k)', 'b.delete(k)', 'b.set(k,v)', empty)
update('Map other key preserved', map, 'implies(a.has(k),r.has(k))', 'b.set(k+1n,v)', 'b.delete(k)', present)
data(
  '02 Map copy extensional equality',
  map + ', c:Map<bigint,bigint>',
  'equal(a,r)',
  'new Map(a)',
  'new Map(c)',
  empty + ' (fun z => if z=0 then some 1 else none)',
  '',
  '',
  'have bad := congrFun h 0; simp at bad',
)
update('Map optional lookup mismatch', map, 'v!==r.get(k)', 'b.delete(k)', 'b.set(k,v)', empty)
update('Set add missing key', set, 'r.has(k)', 'b.add(k)', 'b.add(k+1n)', absentSet)
update('Set repeated add', set, 'r.has(k)', 'b.add(k);b.add(k)', 'b.add(k);b.delete(k)', presentSet)
update('Set delete present key', set, '!r.has(k)', 'b.delete(k)', 'b.delete(k+1n)', presentSet)
update('Set delete absent key', set, '!r.has(k)', 'b.delete(k)', 'b.add(k)', absentSet)
update('Set other key preserved', set, 'implies(a.has(k),r.has(k))', 'b.add(k+1n)', 'b.delete(k)', presentSet)
data(
  '02 Record update computed key',
  table + ',other:string',
  'r[k]===v',
  '{...a,[k]:v}',
  '{...a,[other]:v}',
  empty + ' 1',
)
data('02 Record overwrite', table, 'v===r[k]', '{...a,[k]:v}', '{...a,[k]:v-1n}', present)
data(
  '02 Record unchanged other key',
  table,
  "implies(k!=='' && a['']===v,r['']===v)",
  '{...a,[k]:v}',
  "{...a,['']:v+1n}",
  '(fun z => if z=0 then some 1 else none) 1 1',
)
for (const [kind, params, op] of [
  ['Map', map, 'set(k,v)'],
  ['Set', set, 'add(k)'],
]) {
  const make = (target: string) =>
    fn(params.replace('Readonly', ''), 'r.has(k)', `const b=new ${kind}(a);${target}.${op};return b`)
  pair('P0-02 ' + kind + ' input mutation excluded', make('b'), make('a'), {
    ...unsupported,
    message: /fresh collection/,
  })
}

const tree = "type Tree={kind:'leaf',value:bigint}|{kind:'pair',left:Tree,right:Tree}"
function fold(first: string, second: string, post = 'r>=1n', tag = 'leaf') {
  return `/** @prove r=>${post} */
export function TARGET(t:Tree):bigint{
 if(t.kind==='${tag}')return ${first}
 return ${second}
}`
}
const both = 'TARGET(t.left)+TARGET(t.right)'
const leaf = '(Tree.c0 0)'
const node = '(Tree.c1 (Tree.c0 0) (Tree.c0 0))'
pair('P0-03 tree base', fold('1n', both), fold('0n', both), { input: leaf }, tree)
pair(
  'P0-03 recursive step',
  fold('1n', both),
  fold('1n', 'TARGET(t.left)-TARGET(t.right)'),
  { input: node },
  tree,
)
pair(
  'P0-03 recursive variant first',
  fold(both, '1n', 'r>=1n', 'pair'),
  fold('TARGET(t.left)-TARGET(t.right)', '1n', 'r>=1n', 'pair'),
  { input: node },
  tree,
)
pair(
  'P0-03 leaf payload',
  fold('t.value<0n?-t.value:t.value', both, 'r>=0n'),
  fold('t.value', both, 'r>=0n'),
  { input: '(Tree.c0 (-1))' },
  tree,
)
pair(
  'P0-03 unary recursion',
  fold('1n', 'TARGET(t.next)+1n'),
  fold('1n', 'TARGET(t.next)-1n'),
  { input: '(Tree.c1 Tree.c0)' },
  "type Tree={kind:'leaf'}|{kind:'next',next:Tree}",
)

data('04 parametric identity', 'x:T,y:T', 'equal(r,x)', 'x', 'y', 'Int 0 1', '<T>')
data(
  '04 parametric list copy',
  'xs:readonly T[],ys:readonly T[]',
  'equal(r,xs)',
  'xs.map(x=>x)',
  'ys.map(x=>x)',
  'Int [1] []',
  '<T>',
)
data(
  '04 opaque element vs captured value',
  'xs:T[],x:T',
  'equal(r,xs)',
  'xs.map(x=>x)',
  'xs.map(y=>x)',
  'Int [1] 2',
  '<T>',
)
for (const [name, type] of [
  ['constraint', '<T extends bigint>'],
  ['default', '<T=bigint>'],
  ['multiple', '<T,U>'],
]) {
  const make = (t: string) => fn('x:T', 'equal(r,x)', 'return x', '', t)
  pair('P0-04 reject type parameter ' + name, make('<T>'), make(type), {
    ...unsupported,
    message: /one unconstrained type parameter/,
  })
}

data('01 map multiplication sign', xs, 'equal(r,xs.map(x=>x*2n))', 'xs.map(x=>x+x)', 'xs.map(x=>x-2n)', '[1]')
data('01 string mapping literal', xs, "forall(r,x=>x==='A')", "xs.map(x=>'A')", "xs.map(x=>'B')", '[1]')
data(
  '01 conditional true branch',
  xs,
  'forall(r,x=>x>=0n)',
  'xs.map(x=>x<0n?-x:x)',
  'xs.map(x=>x<0n?x:x)',
  '[-1]',
)
data(
  '01 conditional false branch',
  xs,
  'forall(r,x=>x>=0n)',
  'xs.map(x=>x<0n?-x:x)',
  'xs.map(x=>x<0n?-x:-x)',
  '[1]',
)
const identity = fn(xs, 'equal(r,xs)', 'return xs.map(x=>x)')
for (const [name, body] of [
  ['block body', 'xs.map(x=>{return x})'],
  ['index parameter', 'xs.map((x,i)=>x)'],
  ['missing accumulator', 'xs.reduce((a,x)=>a+x)'],
  ['optional method', 'xs?.map(x=>x)'],
  ['side effects', 'xs.map(x=>x++)'],
]) {
  pair('P0-01 reject ' + name, identity, fn(xs, 'equal(r,r)', 'return ' + body), unsupported)
}
pair(
  'P0-02 Map alias cannot bypass copy',
  fn(map, 'equal(r,a)', 'return new Map(a)'),
  fn(map, 'equal(r,a)', 'const b=a;return b'),
  { ...unsupported, message: /fresh copy/ },
)
pair(
  'P0-02 unsupported map key',
  fn(map, 'equal(r,a)', 'return a'),
  fn('a:Map<string,bigint>', 'equal(r,a)', 'return a'),
  { ...unsupported, code: 'UNSUPPORTED_TYPE' },
)
pair(
  'P0-02 Record requires computed update',
  fn(table, 'r[k]===v', 'return {...a,[k]:v}'),
  fn(table, 'true', 'return {...a,fixed:v}'),
  { ...unsupported, message: /computed update/ },
)
pair(
  'P0-03 wrong child duplicated',
  fold('1n', both + '-1n', 'r===1n'),
  fold('1n', both + '+TARGET(t.right)-1n', 'r===1n'),
  { input: node },
  tree,
)
pair(
  'P0-03 omitted left child',
  fold('1n', both + '-1n', 'r===1n'),
  fold('1n', 'TARGET(t.right)-1n', 'r===1n'),
  { input: node },
  tree,
)
pair(
  'P0-03 recursive call must descend',
  fold('1n', both),
  fold('1n', 'TARGET(t)'),
  { ...unsupported, message: /Unbound/ },
  tree,
)
pair(
  'P0-03 third variant rejected',
  fold('1n', both),
  fold('1n', both).replace('t:Tree', 't:Wide'),
  { ...unsupported, message: /two tagged/ },
  tree + "\ntype Wide={kind:'leaf'}|{kind:'node',left:Wide,right:Wide}|{kind:'other',left:Wide,right:Wide}",
)
pair(
  'P0-04 reject generic inspection',
  fn('x:T', 'equal(r,x)', 'return x', '', '<T>'),
  fn('x:T', 'r===x', 'return x', '', '<T>'),
  { ...unsupported, message: /Scalar comparison/ },
)
