import { iterate } from './array.js'
import type { BlockId, CoreUnit, Edge, Fn, Inst, Span, Val } from '../core/cfg.js'
import type { IR } from '../core/formula.js'
import { and, or, neg, eq, int, yes, no, zero, safe } from '../logic.js'
import { InvalidCore, ExpansionLimit } from '../core/validate.js'
import { array, binary, bool, join, number, record, text, type Value } from './values.js'

type Check = (pc: IR, condition: IR, source: Span, code: string) => void
interface Segment {
  start: BlockId
  until?: BlockId
  guard?: boolean
  header?: BlockId
  registers?: Value[]
}
type Path = { pc: IR; value: Value }
export function executor(u: CoreUnit, check: Check, summaries?: ReadonlyMap<Fn, (args: Value[]) => Value>) {
  let remaining = 64000
  function run(fn: Fn, inputs: Value[], pc: IR, split = false, segment?: Segment): Path[] {
    const summary = summaries?.get(fn)
    if (!segment && summary) return [{ pc, value: summary(inputs) }]
    const f = u.functions[fn]
    const env = new Map<Val, Value>()
    // Each invocation starts from its arguments. Contract arguments are
    // entry snapshots. Branch-local writes never mutate those snapshots.
    let heap = new Map(inputs.filter((x) => x.address).map((x) => [x, x]))
    const current = (x: Value) => heap.get(x) ?? x
    const fresh = new Set<Value>()
    if (segment?.header !== undefined)
      f.blocks[segment.header].params.forEach((p, i) => env.set(p.id, segment.registers![i]))
    const get = (id: Val) => {
      const value = env.get(id)
      if (!value) throw new InvalidCore('Missing block value')
      return value
    }
    function evaluate({ op, out }: Inst, path: IR): Value {
      const site = u.origins[out.site].span
      const require = (test: IR, code: string) => check(path, test, site, code)
      switch (op.kind) {
        case 'const': {
          const v = op.literal
          if (v.kind === 'bool') return bool(v.value ? yes : no)
          if (v.kind === 'int') return number(int(v.decimal))
          if (v.kind === 'dyadic') return number(int(v.numerator), v.scale)
          if (v.kind === 'text') return text(String.fromCharCode(...v.units))
          break
        }
        case 'binary':
          return binary(op.op, get(op.left), get(op.right), u.types[out.type].kind === 'number', require)
        case 'unary':
          if (op.op === 'entry') return record(get(op.arg).fields!)
          if (op.op === 'address') {
            const address = get(op.arg).address
            if (!address) throw new InvalidCore('Missing reference identity')
            return number(address)
          }
          if (op.op === 'not') return bool(neg(get(op.arg).x))
          if (op.op === 'length') return number(get(op.arg).size!)
          break
        case 'alloc': {
          if (op.shape === 'array') return array(op.entries.map((e) => get(e.value)))
          const allocated = record(new Map(op.entries.map((e) => [e.key, current(get(e.value))])))
          if (fn === u.root && u.program[fn].frame) {
            allocated.address = int(-1 - fresh.size)
            fresh.add(allocated)
            heap.set(allocated, allocated)
          }
          return allocated
        }
        case 'store': {
          const p = op.place
          if (p.kind !== 'field') throw new InvalidCore('Expected a field write')
          const ref = get(p.base),
            value = get(op.value)
          if (!ref.address || !heap.has(ref)) throw new InvalidCore('Store outside input heap')
          if (fresh.has(ref)) {
            const fields = new Map(current(ref).fields!)
            fields.set(p.key, value)
            heap.set(ref, { ...ref, fields })
            return number(zero)
          }
          const frame = u.contracts[fn].frame
          const allowed =
            typeof frame === 'string'
              ? no
              : frame
                  .filter((x) => x.field === p.key)
                  .map((x) => eq(ref.address!, inputs[f.params.indexOf(x.root)].address!))
                  .reduce(or, no)
          require(allowed, 'FRAME_VIOLATION')
          for (const [root, old] of heap) {
            if (fresh.has(root)) continue
            const fields = new Map(old.fields!)
            fields.set(
              p.key,
              root === ref ? value : join(eq(root.address!, ref.address), value, fields.get(p.key)!),
            )
            heap.set(root, { ...old, fields })
          }
          return number(zero)
        }
        case 'load': {
          const p = op.place
          if (p.kind === 'field') return current(get(p.base)).fields!.get(p.key)!
          if (p.kind === 'element') {
            const a = get(p.base),
              i = get(p.index),
              items = a.items!
            const index = i.scale ? (['/', i.x, int(1n << BigInt(i.scale))] as IR) : i.x
            require(and(
              i.scale ? eq(['%', i.x, int(1n << BigInt(i.scale))], zero) : yes,
              ['<=', zero, index],
              ['<', index, a.size!],
            ), 'INDEX_OUT_OF_BOUNDS')
            if (!items.length)
              return u.types[out.type].kind === 'bool'
                ? bool(no)
                : u.types[out.type].kind === 'text'
                  ? text('')
                  : number(zero)
            if (index[0] === 'int') return items[Number(index[1])] ?? items[0]
            return items.reduceRight((v, x, j) => join(eq(index, int(j)), x, v))
          }
          break
        }
        case 'assert':
          require(get(op.condition).x, op.code)
          return number(zero)
        case 'trace':
          return { ...bool(yes), trace: op.trace }
        case 'region': {
          // SSA already contains each local field update. Replay the alias
          // identities before accepting the projection into scalar values.
          const refs = new Map<number, number>(),
            live = new Set<number>()
          for (const [action, id, other] of op.ops) {
            if (action === 'fresh') {
              if (refs.has(id)) throw new InvalidCore('Duplicate allocation')
              refs.set(id, id)
              live.add(id)
            } else if (action === 'alias') {
              const root = refs.get(other!)
              if (root === undefined || !live.has(root) || refs.has(id))
                throw new InvalidCore('Invalid local alias')
              refs.set(id, root)
            } else {
              const root = refs.get(id)
              if (root === undefined || !live.has(root) || (action === 'use' && root !== other))
                throw new InvalidCore('Invalid local lifetime')
              if (action === 'release') live.delete(root)
            }
          }
          if (live.size) throw new InvalidCore('Escaping local region')
          return number(zero)
        }
        case 'regex':
          return number(zero)
        case 'call': {
          const callee = op.call.callee
          if (callee.kind === 'builtin' && op.call.callback) {
            const { fn, captures, indexed } = op.call.callback
            const receiver = get(op.call.receiver!)
            return iterate(
              callee.op,
              receiver,
              op.call.args.map(get)[0],
              path,
              (args, pc, index) =>
                run(
                  fn,
                  [...args, ...(indexed ? [number(int(index)), receiver] : []), ...captures.map(get)],
                  pc,
                )[0].value,
            )
          }
          if (callee.kind === 'builtin' && callee.op.startsWith('Math.')) {
            const args = op.call.args.map(get)
            const a = args[0]
            const result =
              callee.op === 'Math.abs'
                ? join(['<', a.x, zero], number(['-', zero, a.x], a.scale), a)
                : args.reduce((x, y) =>
                    join(binary(callee.op === 'Math.min' ? 'le' : 'ge', x, y, false, require).x, x, y),
                  )
            require(safe(result.x), 'UNSAFE_INTEGER')
            return result
          }
          if (callee.kind === 'builtin' && op.call.evidence !== undefined) {
            const e = u.evidence[op.call.evidence]
            const result = e.kind === 'regex' ? e.matched : e.result
            return typeof result === 'string'
              ? text(result)
              : typeof result === 'boolean'
                ? bool(result ? yes : no)
                : array(result.map(text))
          }
          if (callee.kind === 'direct') return run(callee.fn, op.call.args.map(get), path)[0].value
          break
        }
      }
      throw new InvalidCore('Operation outside scalar plan')
    }
    // Each subgraph ends at its declared join. Branch-local definitions
    // never escape except through edge arguments checked by dominance.
    function walk(block: BlockId, args: Value[], path: IR, stop?: BlockId): Path[] {
      if (--remaining < 0) throw new ExpansionLimit('Path expansion budget exceeded')
      if (block === stop) return [{ pc: path, value: args.at(-1)! }]
      const b = f.blocks[block]
      b.params.forEach((p, i) => env.set(p.id, args[i]))
      for (const inst of b.instructions) {
        if (--remaining < 0) throw new ExpansionLimit('Instruction expansion budget exceeded')
        env.set(inst.out.id, evaluate(inst, path))
      }
      const e = b.end
      const follow = (edge: Edge, guard: IR, until = stop, extra: Value[] = []) =>
        walk(edge.block, [...extra, ...edge.args.map(get)], guard, until)
      switch (e.kind) {
        case 'jump':
          return follow(e.to, path)
        case 'return':
          return [{ pc: path, value: current(get(e.value)) }]
        case 'await': {
          const p = get(e.promise)
          const normal = follow(e.normal, and(path, p.x), e.join ?? stop, [p.settled!])
          const raised = follow(e.raised, and(path, neg(p.x)), e.join ?? stop, [number(zero)])
          if (e.join === undefined) return [...normal, ...raised]
          if (normal.length !== 1 || raised.length !== 1) throw new InvalidCore('Ambiguous settlement join')
          return walk(e.join, [join(p.x, normal[0].value, raised[0].value)], path, stop)
        }
        case 'branch': {
          const test = get(e.test).x
          if (segment?.guard && e.join === undefined) return [{ pc: path, value: bool(test) }]
          if (test === yes || test === no) return follow(test === yes ? e.yes : e.no, path)
          if (e.join === undefined) throw new InvalidCore('Unplanned back edge')
          if (split && e.split) {
            const before = new Map(heap)
            const left = follow(e.yes, and(path, test))
            heap = before
            return [...left, ...follow(e.no, and(path, neg(test)))]
          }
          const left = follow(e.yes, and(path, test), e.join)
          const right = follow(e.no, and(path, neg(test)), e.join)
          if (left.length !== 1 || right.length !== 1) throw new InvalidCore('Ambiguous branch join')
          return walk(e.join, [join(test, current(left[0].value), current(right[0].value))], path, stop)
        }
        default:
          throw new InvalidCore('Unmodeled exit')
      }
    }
    return walk(segment?.start ?? f.entry, inputs, pc, segment?.until)
  }
  return run
}
