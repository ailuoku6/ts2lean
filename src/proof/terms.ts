import type { Fn, Ty, BlockId, Val, Inst } from '../core/cfg.js'
import { textId } from '../core/text.js'
import { InvalidCore, ExpansionLimit } from '../core/validate.js'
import type { ProofPlan } from './plan.js'
const binary = { add: '+', sub: '-', mul: '*', lt: '<', le: '≤', gt: '>', ge: '≥', strictEq: '=' }
// Pure CFG fragment shared by collection induction and modular proofs.
// All variable names are generated from numeric indices.
export function structuralTerms(plan: ProofPlan) {
  const u = plan.checked.unit
  let serial = 0,
    budget = 10000
  function type(t: Ty): string {
    const v = u.types[t]
    switch (v.kind) {
      case 'int':
      case 'text':
        return 'Int'
      case 'number':
        return 'Nat'
      case 'bool':
        return 'Prop'
      case 'array':
        return '(List ' + type(v.item) + ')'
      case 'opaque':
        return 'A'
      case 'set':
        return '(Int → Prop)'
      case 'map':
        return '(Int → Option Int)'
      default:
        throw new InvalidCore('Unsupported collection binder')
    }
  }
  function run(fn: Fn, args: string[], call?: (fn: Fn, args: string[], guards: string[]) => string): string {
    const guards: string[] = []
    const f = u.functions[fn]
    const env = new Map<Val, { code: string; type: Ty }>()
    const get = (v: Val) => env.get(v)!.code
    const kind = (v: Val) => u.types[env.get(v)!.type].kind
    function evaluate({ op }: Inst): string {
      if (op.kind === 'const') {
        const x = op.literal
        switch (x.kind) {
          case 'bool':
            return x.value ? 'True' : 'False'
          case 'text':
            return '(' + textId(String.fromCharCode(...x.units)) + ' : Int)'
          case 'int':
            return '(' + x.decimal + ' : Int)'
          case 'dyadic':
            return '(' + x.numerator + ' : Nat)'
        }
      }
      if (op.kind === 'unary') {
        if (op.op === 'length' && kind(op.arg) === 'text')
          throw new InvalidCore('Text length is unavailable in this proof model')
        return op.op === 'not' ? '(¬ ' + get(op.arg) + ')' : '(List.length ' + get(op.arg) + ')'
      }
      if (op.kind === 'binary' && Object.hasOwn(binary, op.op)) {
        const cmp =
          op.op === 'strictEq' && kind(op.left) === 'bool' ? '↔' : binary[op.op as keyof typeof binary]
        return '(' + get(op.left) + ' ' + cmp + ' ' + get(op.right) + ')'
      }
      if (op.kind === 'call' && op.call.callee.kind === 'direct' && call)
        return call(op.call.callee.fn, op.call.args.map(get), guards)
      if (op.kind === 'call' && op.call.callee.kind === 'builtin') {
        const { callback, receiver, args } = op.call
        const name = op.call.callee.op
        if (callback && receiver !== undefined) {
          const base = get(receiver),
            t = u.types[env.get(receiver)!.type]
          if (t.kind !== 'array' && t.kind !== 'set') throw new InvalidCore('Expected collection receiver')
          const z = '_z' + serial++
          const bind = z + ' : ' + type(t.item)
          const acc = z + 'a'
          const value = run(callback.fn, [...(args.length ? [acc] : []), z, ...callback.captures.map(get)])
          if (name === 'Array.map') return '(List.map (fun ' + bind + ' => ' + value + ') ' + base + ')'
          if (name === 'Array.filter')
            return '(List.filter (fun ' + bind + ' => decide ' + value + ') ' + base + ')'
          if (name === 'Array.reduce')
            return (
              '(List.foldl (fun ' + acc + ' ' + bind + ' => ' + value + ') ' + get(args[0]) + ' ' + base + ')'
            )
          const all = name === 'Array.every'
          if (t.kind === 'set')
            return (
              '(' + (all ? '∀ ' : '∃ ') + bind + ', ' + base + ' ' + z + (all ? ' → ' : ' ∧ ') + value + ')'
            )
          return '(' + (all ? '∀ ' : '∃ ') + z + ' ∈ ' + base + ', ' + value + ')'
        }
        const [base, key, v] = args.map(get)
        const set = kind(args[0]) === 'set'
        switch (name) {
          case 'equal':
            return '(' + base + ' = ' + key + ')'
          case 'subset':
            return set
              ? '(∀ z : Int, ' + base + ' z → ' + key + ' z)'
              : '(∀ z ∈ ' + base + ', z ∈ ' + key + ')'
          case 'Collection.copy':
            return base
          case 'Collection.get':
            return '(' + base + ' ' + key + ')'
          case 'Collection.matches':
            return '(' + base + ' = some ' + key + ')'
          case 'Collection.has':
            return '(' + base + ' ' + key + (set ? '' : ' ≠ none') + ')'
          case 'Collection.delete':
          case 'Collection.add':
          case 'Collection.set': {
            const next = name === 'Collection.delete' ? (set ? 'False' : 'none') : set ? 'True' : 'some ' + v
            return '(fun z : Int => if z = ' + key + ' then ' + next + ' else ' + base + ' z)'
          }
        }
      }
      throw new InvalidCore('Operation outside structural collection model')
    }
    function walk(block: BlockId, args: string[], stop?: BlockId): string {
      if (--budget < 0) throw new ExpansionLimit('Collection path budget exceeded')
      if (block === stop) return args[0]
      const b = f.blocks[block]
      b.params.forEach((p, i) => env.set(p.id, { type: p.type, code: args[i] }))
      for (const inst of b.instructions) {
        const code = evaluate(inst)
        if (code.length > 65536) throw new ExpansionLimit('Structural term too large')
        env.set(inst.out.id, { code, type: inst.out.type })
      }
      const e = b.end
      if (e.kind === 'return') return get(e.value)
      if (e.kind === 'jump') return walk(e.to.block, e.to.args.map(get), stop)
      if (e.kind !== 'branch' || e.join === undefined)
        throw new InvalidCore('Expected a total collection expression')
      const guard = get(e.test)
      guards.push(guard)
      const a = walk(e.yes.block, e.yes.args.map(get), e.join)
      guards.pop()
      guards.push('(¬ ' + guard + ')')
      const b2 = walk(e.no.block, e.no.args.map(get), e.join)
      guards.pop()
      const value =
        a === 'False' && b2 === 'True'
          ? '(¬ ' + guard + ')'
          : a === 'True'
            ? '(' + guard + ' ∨ ' + b2 + ')'
            : b2 === 'False'
              ? '(' + guard + ' ∧ ' + a + ')'
              : b2 === 'True'
                ? '(' + guard + ' → ' + a + ')'
                : '(if ' + guard + ' then ' + a + ' else ' + b2 + ')'
      if (value.length > 65536) throw new ExpansionLimit('Structural term too large')
      return walk(e.join, [value], stop)
    }
    return walk(f.entry, args)
  }
  return { run, type }
}
