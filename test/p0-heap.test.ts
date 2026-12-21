import assert from 'node:assert/strict'
import { pair, fn, contract, frame, invalid, assertion, unsupported } from './pair-helpers.ts'

const types = 'type Box={v:bigint}\ntype Point={v:bigint,w:bigint}'
const boxes = 'a:Box,b:Box'
const writes = '@modifies a.v'
const same = writes + '\n * @requires a===b'
const distinct = writes + '\n * @requires a!==b'
const box = (body: string, post: string, tags = writes, params = 'a:Box') => fn(params, post, body, tags)
const two = (body: string, post: string, tags = writes) => box(body, post, tags, boxes)
const stale = 'a.v++;return b.v'
pair(
  'P0-11 equal addresses imply equal entry data',
  two('return a.v', 'r===b.v', same),
  two('return a.v', 'r!==b.v', same),
  {
    ...contract,
    inspect: (p) => {
      assert.equal(p.witness!['b$address'], '0')
      assert.equal(p.witness!['a.v'], p.witness!['b.v'])
    },
  },
  types,
)
pair(
  'P0-11 equal data permits distinct addresses',
  two('return a===b', 'iff(r,b===a)', '@pure\n * @requires a.v===b.v'),
  two('return a===b', 'r', '@pure\n * @requires a.v===b.v'),
  {
    ...contract,
    inspect: (p) => {
      assert.equal(p.witness!['b$address'], '1')
      assert.equal(p.witness!['a.v'], p.witness!['b.v'])
    },
  },
  types,
)
pair(
  'P0-11 conditional alias read',
  two(stale, 'r===(a===b?old(b.v)+1n:old(b.v))'),
  two(stale, 'r===old(b.v)'),
  { ...contract, inspect: (p) => assert.equal(p.witness!['b$address'], '0') },
  types,
)
pair(
  'P0-11 disjoint input read',
  two(stale, 'r===b.v', distinct),
  two(stale, 'r===b.v+1n', distinct),
  { ...contract, inspect: (p) => assert.equal(p.witness!['b$address'], '1') },
  types,
)
pair(
  'P0-11 transitive aliases',
  box('c.v++;return a.v', 'r===old(a.v)+1n', same + ' && b===c', boxes + ',c:Box'),
  box('c.v++;return a.v', 'r===old(a.v)', same + ' && b===c', boxes + ',c:Box'),
  {
    ...contract,
    inspect: (p) => {
      assert.equal(p.witness!['b$address'], '0')
      assert.equal(p.witness!['c$address'], '0')
    },
  },
  types,
)
pair(
  'P0-11 disjoint third address',
  box('a.v++;return c.v', 'r===old(c.v)', distinct + ' && a!==c && b!==c', boxes + ',c:Box'),
  box('a.v++;return c.v', 'r!==old(c.v)', distinct + ' && a!==c && b!==c', boxes + ',c:Box'),
  { ...contract, inspect: (p) => assert.equal(p.witness!['c$address'], '2') },
  types,
)
pair(
  'P0-11 contradictory aliases are vacuous',
  two('return a.v', 'r===b.v', same),
  two('return a.v', 'r===b.v', same + ' && a.v!==b.v'),
  { reject: 'vacuous', code: 'VACUOUS_PRECONDITION' },
  types,
)
const read = box('return a.v', 'r===a.v', '@pure')
for (const [name, params, reason] of [
  ['different fields', 'a:Box,b:{u:bigint}', /matching field types/],
  ['different kinds', 'a:Box,b:{v:boolean}', /matching field types/],
  ['different sizes', 'a:Box,b:Point', /same field layout/],
  ['nested record', 'a:Box,b:{v:Box}', /flat records/],
  ['nullable record', 'a:Box,b:Box|null', /flat records/],
  ['array root', 'a:Box,b:bigint[]', /array arguments/],
] as const)
  pair(
    'P0-11 reject ' + name,
    read,
    box('return a.v', 'r===a.v', '@pure', params),
    { ...unsupported, message: reason },
    types,
  )

function mutation(name: string, good: string, bad: string, post: string, tags = writes, params = 'a:Box') {
  pair('P0-12 ' + name, box(good, post, tags, params), box(bad, post, tags, params), contract, types)
}
mutation(
  'direct alias write',
  'const x=a;x.v++;return a.v',
  'const x={...a};x.v++;return a.v',
  'r===old(a.v)+1n',
)
mutation(
  'interleaved writes',
  'a.v++;b.v++;return a.v',
  'a.v++;b.v--;return a.v',
  'r===old(a.v)+2n',
  same,
  boxes,
)
mutation(
  'captured alias',
  'const x=a;const tick=()=>{x.v++};tick();return b.v',
  'const x={...a};const tick=()=>{x.v++};tick();return b.v',
  'r===old(b.v)+1n',
  same,
  boxes,
)
mutation(
  'closure argument',
  'const tick=(x:Box)=>{x.v++};tick(a);return a.v',
  'const tick=(x:Box)=>{x.v--};tick(a);return a.v',
  'r===a.v+1n',
)
mutation(
  'mutable captured cell',
  'let x=a.v;const f=()=>{x++};f();f();return x',
  'let x=a.v;const f=()=>{x++};f();return x',
  'r===old(a.v)+2n',
  '@pure',
)
mutation(
  'shadowed callback parameter',
  'let x=a.v;const f=(x:bigint)=>{a.v+=x};f(1n);return x',
  'let x=a.v;const f=(x:bigint)=>{a.v+=x};f(1n);return a.v',
  'r===old(a.v)',
)
mutation(
  'closure early exit',
  'const f=()=>{if(a.v<=0n)return;a.v++};f();return a.v',
  'const f=()=>{if(a.v<0n)return;a.v++};f();return a.v',
  'r===(a.v>0n?a.v+1n:a.v)',
)
mutation(
  'branch-local store',
  'if(a.v>0n){a.v++}else{a.v--}return a.v',
  'if(a.v>0n){a.v++}else{a.v++}return a.v',
  'r===(a.v>0n?a.v+1n:a.v-1n)',
)
mutation('returned reference observes exit store', 'a.v++;return a', 'a.v--;return a', 'r.v===old(a.v)+1n')

const pure = (body: string) => box(body, 'r===old(a.v)+1n', '@pure')
const copy = pure('const b={...a};b.v++;return b.v')
pair('P0-13 pure fresh vs direct write', copy, pure('a.v++;return a.v'), frame, types)
pair('P0-13 pure fresh vs captured write', copy, pure('const f=()=>{a.v++};f();return a.v'), frame, types)
pair(
  'P0-13 restored write still violates purity',
  read,
  box('a.v++;a.v--;return a.v', 'r===a.v', '@pure'),
  frame,
  types,
)
pair(
  'P0-13 frame follows address',
  two('b.v++;return b.v', 'r===b.v+1n', same),
  two('b.v++;return b.v', 'r===b.v+1n', distinct),
  frame,
  types,
)
pair(
  'P0-13 frame follows field',
  box('a.v++;return a.v', 'r>0n || r<=0n', writes, 'a:Point'),
  box('a.w++;return a.v', 'r>0n || r<=0n', writes, 'a:Point'),
  frame,
  types,
)
pair(
  'P0-13 multiple permissions',
  box('a.v++;a.w++;return a.w', 'r===old(a.w)+1n', writes + '\n * @modifies a.w', 'a:Point'),
  box('a.v++;a.w++;return a.w', 'r===old(a.w)+1n', writes, 'a:Point'),
  frame,
  types,
)
pair(
  'P0-13 path guarded permission',
  two('if(a===b)b.v++;return a.v', 'true'),
  two('if(a!==b)b.v++;return a.v', 'true'),
  frame,
  types,
)
pair(
  'P0-13 old scalar',
  fn('n:bigint', 'old(n)+1n===r', 'return n+1n'),
  fn('n:bigint', 'old(n)===r', 'return n+1n'),
  contract,
)
pair(
  'P0-13 old field after mutation',
  box('a.v++;return a.v', 'old(a.v)+1n===r'),
  box('a.v++;return a.v', 'old(a.v)===r'),
  contract,
  types,
)
pair(
  'P0-13 old object snapshot',
  box('a.v++;return a.v', 'old(a).v+1n===r'),
  box('a.v++;return a.v', 'old(a).v===r'),
  contract,
  types,
)
pair(
  'P0-13 old in statement assertion',
  box('a.v++\n/** @assert a.v>old(a.v) */\nreturn a.v', 'true'),
  box('a.v--\n/** @assert a.v>old(a.v) */\nreturn a.v', 'true'),
  assertion,
  types,
)
pair(
  'P0-13 old rejects result',
  read,
  box('return a.v', 'r===old(r)', '@pure'),
  { ...unsupported, message: /old\(input/ },
  types,
)
for (const [name, tag] of [
  ['conflicting permissions', '@pure\n * @modifies a.v'],
  ['duplicate pure', '@pure\n * @pure'],
  ['pure argument', '@pure a.v'],
  ['unknown root', '@modifies x.v'],
  ['missing field', '@modifies a.x'],
  ['nested path', '@modifies a.x.v'],
]) {
  pair('P0-13 reject ' + name, read, box('return a.v', 'r===a.v', tag), invalid, types)
}

const many = (n: number) =>
  fn(Array.from({ length: n }, (_, i) => 'x' + i + ':Box').join(','), 'r===x0.v', 'return x0.v', '@pure')
pair(
  'P0-11 sixth vs seventh symbolic root',
  many(6),
  many(7),
  { reject: 'unknown', code: 'EXPANSION_LIMIT', message: /alias parameters/ },
  types,
)
pair(
  'P0-12 closure writes restored through alias',
  two('const f=()=>{b.v++};f();a.v--;return b.v', 'r===old(b.v)', same),
  two('const f=()=>{b.v++};f();a.v--;return b.v', 'r!==old(b.v)', same),
  contract,
  types,
)
pair(
  'P0-13 pure protected when only path is live',
  read,
  box('if(a.v===0n)a.v++;return a.v', 'true', '@pure'),
  { ...frame, inspect: (p) => assert.equal(p.witness!['a.v'], '0') },
  types,
)
pair(
  'P0-13 asynchronous mutation excluded',
  read,
  read.replace('export function', 'export async function'),
  { ...unsupported, message: /synchronous/ },
  types,
)
pair(
  'P0-13 old rejects non-parameter expression',
  read,
  box('return a.v', 'r===old(a.v+1n)', '@pure'),
  { ...unsupported, message: /old\(input/ },
  types,
)

pair(
  'P0-11 six roots concrete counterexample',
  many(6),
  many(6).replace('r===x0.v', 'r!==x0.v'),
  contract,
  types,
)
mutation(
  'closure block return value discarded',
  'const f=()=>{a.v++;return 99n};f();return a.v',
  'const f=()=>{return 99n};f();return a.v',
  'r===old(a.v)+1n',
)
pair(
  'P0-12 captured cell and record write together',
  box('let n=0n;const f=()=>{n++;a.v+=n};f();return a.v', 'r===a.v+1n'),
  box('let n=0n;const f=()=>{a.v+=n;n++};f();return a.v', 'r===a.v+1n'),
  contract,
  types,
)
pair(
  'P0-13 permission union across roots',
  two('a.v++;b.v++;return a.v', 'true', distinct + '\n * @modifies b.v'),
  two('a.v++;b.v++;return a.v', 'true', distinct),
  frame,
  types,
)
