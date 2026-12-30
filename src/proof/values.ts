import { and, or, implies, neg, eq, ite, zero, int, yes, no, safe } from '../logic.js'
import type { IR, Variable } from '../core/formula.js'
import type { CoreUnit, Ty, Op2 } from '../core/cfg.js'
import { InvalidCore, ExpansionLimit } from '../core/validate.js'
import { textId, decodeText } from '../core/text.js'

export interface Value {
  address?: IR
  trace?: import('../core/program.js').Trace
  x: IR
  scale?: number
  bool?: boolean
  size?: IR
  items?: Value[]
  fields?: Map<string, Value>
  settled?: Value
}
export const number = (x: IR, scale = 0): Value => ({ x, scale })
export const bool = (x: IR): Value => ({ x, bool: true })
export const text = (s: string): Value => ({ x: int(textId(s)), size: int(s.length) })
export const array = (items: Value[], size = int(items.length)): Value => ({ x: zero, items, size })
export const record = (fields: Map<string, Value>): Value => ({ x: zero, fields })

export function inputs(u: CoreUnit, interval?: readonly [number, number]) {
  const vars: Variable[] = []
  let domain = yes
  const roots: Value[] = []
  const values = u.layouts.map((layout) => {
    const columns = layout.columns
    let cursor = 0
    function column(name: string, kind: string): IR {
      const col = columns[cursor++]
      if (col.index !== vars.length) throw new InvalidCore('Input layout mismatch')
      const x: IR = ['var', col.index]
      vars.push({
        name,
        kind,
        ...(col.allowed && (kind === 'string' || kind === 'bigint')
          ? { literals: [...col.allowed] }
          : { values: col.allowed?.map(Number) }),
      })
      if (col.allowed) domain = and(domain, col.allowed.map((v) => eq(x, int(v))).reduce(or))
      return x
    }
    function input(name: string, type: Ty): Value {
      const t = u.types[type]
      switch (t.kind) {
        case 'int':
          return number(column(name, 'bigint'))
        case 'bool':
          return bool(eq(column(name, 'boolean'), int(1)))
        case 'number': {
          const x = column(name, 'number')
          domain = and(domain, safe(x))
          if (interval) domain = and(domain, ['<=', int(interval[0]), x], ['<=', x, int(interval[1])])
          return number(x)
        }
        case 'text': {
          const x = column(name, 'string'),
            size = column(name + '.length', 'utf16Length')
          domain = and(
            domain,
            or(
              and(eq(x, zero), eq(size, zero)),
              and(['>', x, zero], ['>', size, zero], ['<=', size, int(Number.MAX_SAFE_INTEGER)]),
            ),
          )
          const allowed = columns[cursor - 2]?.allowed
          if (allowed)
            domain = and(
              domain,
              allowed.map((v) => and(eq(x, int(v)), eq(size, int(decodeText(BigInt(v)).length)))).reduce(or),
            )
          return { x, size }
        }
        case 'promise':
          return {
            x: eq(column(name + '$fulfilled', 'boolean'), int(1)),
            settled: input(name + '$value', t.item),
          }
        case 'array': {
          const size =
            layout.fixedLength === undefined ? column(name + '.length', 'length') : int(layout.fixedLength)
          domain = and(domain, ['>=', size, zero], ['<=', size, int(4294967295)])
          return array(
            Array.from({ length: layout.maxLength ?? 0 }, (_, i) => input(name + '[' + i + ']', t.item)),
            size,
          )
        }
        case 'record': {
          if (t.nullable) {
            const tag = column(name + '$tag', 'tag')
            const prior = domain
            domain = yes
            const payload = input(name, t.fields[1].type)
            domain = and(prior, implies(eq(tag, zero), domain))
            return record(
              new Map([
                ['tag', number(tag)],
                ['payload', payload],
              ]),
            )
          }
          let selector: IR | undefined
          return record(
            new Map(
              t.fields.map((f, i) => {
                const key = name + '.' + f.name
                const own = f.optional ? column(key + '$own', 'boolean') : undefined
                const prior = domain
                if (t.variants && i) domain = yes
                const value = input(key, f.type)
                if (t.variants) {
                  if (!i) selector = value.x
                  else {
                    const active = t.variants
                      .filter((v) => v.fields.includes(f.name))
                      .map((v) => eq(selector!, int(textId(v.label))))
                      .reduce(or, no)
                    domain = and(prior, implies(active, domain))
                  }
                }
                if (own) {
                  const fields = value.fields!
                  const tag = fields.get('tag')!
                  domain = and(domain, implies(eq(own, zero), eq(tag.x, int(2))))
                }
                return [f.name, value]
              }),
            ),
          )
        }
        default:
          throw new InvalidCore('Unmodeled input type')
      }
    }
    const name = u.bindings[layout.param].name
    const v = input(name, layout.type)
    if (layout.encoding === 'heap') {
      v.address = column(name + '$address', 'address')
      for (const root of roots) {
        const equal = [...root.fields!].map(
          ([k, left]) => binary('strictEq', left, v.fields!.get(k)!, false, () => {}).x,
        )
        domain = and(domain, implies(eq(root.address!, v.address), and(...equal)))
      }
      roots.push(v)
    }
    if (cursor !== columns.length) throw new InvalidCore('Unused input columns')
    return v
  })
  if (new Set(vars.map((v) => v.name)).size !== vars.length)
    throw new InvalidCore('Ambiguous column projection')
  return { values, domain, vars }
}

const aligned = (v: Value, scale: number): IR =>
  scale === (v.scale ?? 0) ? v.x : ['*', v.x, int(1n << BigInt(scale - (v.scale ?? 0)))]
export function join(test: IR, a: Value, b: Value): Value {
  if (test === yes) return a
  if (test === no) return b
  if (a.fields && b.fields)
    return record(new Map([...a.fields].map(([k, v]) => [k, join(test, v, b.fields!.get(k)!)])))
  if (a.items && b.items) {
    const items = Array.from({ length: Math.max(a.items.length, b.items.length) }, (_, i) => {
      const l = a.items![i],
        r = b.items![i]
      return l && r ? join(test, l, r) : (l ?? r)
    })
    return array(items, ite(test, a.size!, b.size!))
  }
  if (a.size && b.size) return { x: ite(test, a.x, b.x), size: ite(test, a.size, b.size) }
  if (a.bool)
    return bool(
      b.x === no ? and(test, a.x) : a.x === yes ? or(test, b.x) : or(and(test, a.x), and(neg(test), b.x)),
    )
  if (a.settled && b.settled)
    return { x: join(test, bool(a.x), bool(b.x)).x, settled: join(test, a.settled, b.settled) }
  const scale = Math.max(a.scale ?? 0, b.scale ?? 0)
  return number(ite(test, aligned(a, scale), aligned(b, scale)), scale)
}
type Check = (test: IR, code: string) => void
const infix = {
  add: '+',
  sub: '-',
  mul: '*',
  div: '/',
  rem: '%',
  lt: '<',
  le: '<=',
  gt: '>',
  ge: '>=',
} as const
export function binary(op: Op2, a: Value, b: Value, bounded: boolean, check: Check): Value {
  let scale = Math.max(a.scale ?? 0, b.scale ?? 0)
  const l = aligned(a, scale),
    r = aligned(b, scale)
  if (op === 'strictEq')
    return bool(
      a.bool ? and(implies(l, r), implies(r, l)) : and(eq(l, r), a.size && b.size ? eq(a.size, b.size) : yes),
    )
  if (op === 'concat') {
    if (!a.size || !b.size || b.size[0] !== 'int' || BigInt(b.size[1]) > 256n)
      throw new InvalidCore('Expected a constant suffix')
    const size: IR = ['+', a.size, b.size]
    check(safe(size), 'STRING_LENGTH')
    return { x: ['+', ['*', l, int(1n << (16n * BigInt(b.size[1])))], r], size }
  }
  let x: IR = [infix[op], l, r]
  if (['lt', 'le', 'gt', 'ge'].includes(op)) return bool(x)
  if (op === 'mul') {
    scale = (a.scale ?? 0) + (b.scale ?? 0)
    x = ['*', a.x, b.x]
    const factor = a.x[0] === 'int' ? a : b
    if (scale && factor.x[0] === 'int') {
      let m = BigInt(factor.x[1])
      while (scale && m % 2n === 0n) {
        scale--
        m /= 2n
      }
      x = ['*', factor === a ? b.x : a.x, int(m)]
    }
  } else if (
    op === 'div' &&
    bounded &&
    b.x[0] === 'int' &&
    BigInt(b.x[1]) > 0n &&
    (BigInt(b.x[1]) & (BigInt(b.x[1]) - 1n)) === 0n
  ) {
    scale = (a.scale ?? 0) + BigInt(b.x[1]).toString(2).length - 1 - (b.scale ?? 0)
    x = scale < 0 ? ['*', a.x, int(1n << BigInt(-scale))] : a.x
    scale = Math.max(0, scale)
  } else if (op === 'div' || op === 'rem') {
    check(neg(eq(r, zero)), 'DIVISION_BY_ZERO')
    if (op === 'div') {
      if (bounded) check(eq(['%', l, r], zero), 'INEXACT_DIVISION')
      scale = 0
    }
  }
  if (scale > 52) throw new ExpansionLimit('Binary fraction exceeds exact model')
  if (bounded) check(safe(x), 'UNSAFE_INTEGER')
  return number(x, scale)
}
