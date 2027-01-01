// The two inputs (compiler IR and verification-model operations) must agree
// on evaluation order, tags and conditional evaluation. No checker facts here.
import { flag, num, same, type Sort, type Term, type Span } from '../src/protocol/program.js'

type Bind = (arg: Term, body: (ref: Term) => Term) => Term
type Branch = (test: Term, yes: Term, no: Term) => Term
type Fail = (message: string) => never

export const nullable = (s: Sort) => (typeof s === 'object' && 'fields' in s && s.nullable ? s : undefined)
export const integer = (n: number): Term => ({ kind: 'literal', text: String(n), sort: 'Int' })
export const equal = (a: Term, b: Term, negate = false): Term => ({
  kind: 'binary',
  sort: 'Bool',
  op: negate ? '!==' : '===',
  a,
  b,
})

export function bindOnce(fresh: () => string): Bind {
  return (arg, next) => {
    const name = fresh()
    const body = next({ kind: 'variable', text: name, sort: arg.sort })
    return { kind: 'let', name, arg, body, sort: body.sort }
  }
}

export function unpack(ref: Term): { tag: Term; payload: Term } {
  const layout = nullable(ref.sort)
  if (!layout) return { tag: integer(0), payload: ref }
  return {
    tag: { kind: 'field', a: ref, i: 0, sort: 'Int' },
    payload: { kind: 'field', a: ref, i: 1, sort: layout.fields[1][1] },
  }
}

// A missing payload is never observed. Keep its layout total so joins,
// abrupt exits and inactive arms have the same type on every path.
export function inertValue(sort: Sort, fail: Fail): Term {
  if (typeof sort === 'string')
    return { kind: 'literal', sort, text: sort === 'Text' ? '' : sort === 'Bool' ? 'false' : '0' }
  if (!('fields' in sort)) return fail('Cannot model empty payload')
  return { kind: 'record', sort, values: sort.fields.map(([, t]) => inertValue(t, fail)) }
}

export function missingValue(tag: 1 | 2, payload: Sort, fail: Fail): Term {
  const sort: Sort = {
    fields: [
      ['tag', 'Int'],
      ['payload', payload],
    ],
    nullable: [0, tag],
  }
  return {
    kind: 'record',
    sort,
    values: [integer(tag), inertValue(payload, fail)],
  }
}

// A static type refinement does not discharge a dynamic safety obligation.
export function requirePresent(
  bind: Bind,
  value: Term,
  site: Span,
  code: 'NULL_DEREFERENCE' | 'NULLISH_OPERAND',
  read: (payload: Term) => Term = (v) => v,
): Term {
  if (!nullable(value.sort)) return read(value)
  return bind(value, (ref) => {
    const { tag, payload } = unpack(ref)
    const body = read(payload)
    return { kind: 'assert', condition: equal(tag, integer(0)), code, site, body, sort: body.sort }
  })
}

export function optionalAccess(
  bind: Bind,
  value: Term,
  read: (payload: Term) => Term,
  missing: (result: Sort) => Term,
): Term {
  return bind(value, (ref) => {
    const { tag, payload } = unpack(ref)
    const yes = read(payload)
    const no = missing(yes.sort)
    return { kind: 'if', test: equal(tag, integer(0)), yes, no, sort: yes.sort }
  })
}

export function math(name: 'min' | 'max' | 'abs', args: Term[], fail: Fail): Term {
  if (!args.length || (name === 'abs' && args.length !== 1) || args.some((v) => v.sort !== 'Number'))
    return fail('Expected number operands')
  return {
    kind: 'math',
    op: name === 'abs' ? 'Math.abs' : name === 'min' ? 'Math.min' : 'Math.max',
    args,
    sort: 'Number',
  }
}

export function semantics(bind: Bind, branch: Branch, fail: Fail) {
  function truth(v: Term): Term {
    const sort = v.sort
    if (sort === 'Bool') return v
    if (num(sort) || sort === 'Text')
      return equal(v, { kind: 'literal', sort, text: sort === 'Text' ? '' : '0' }, true)
    if (typeof sort === 'string') return fail('Unsupported truth test')
    return bind(v, (ref) => {
      if (!nullable(sort)) return flag(true)
      const { tag, payload } = unpack(ref)
      return branch(equal(tag, integer(0)), truth(payload), flag(false))
    })
  }

  function logical(op: '&&' | '||', left: Term, right: Term): Term {
    if (left.sort !== 'Bool')
      return bind(left, (ref) =>
        op === '&&' ? branch(truth(ref), right, ref) : branch(truth(ref), ref, right),
      )
    if (op === '||') return branch(left, flag(true), right)
    const result = branch(left, right, flag(false))
    if (result.kind === 'if') result.conjunction = true
    return result
  }

  function coalesce(left: Term, right: Term, byTruth = false): Term {
    return bind(left, (ref) => {
      const { tag, payload } = unpack(ref)
      const value = same(ref.sort, right.sort) ? ref : payload
      return branch(byTruth ? truth(ref) : equal(tag, integer(0)), value, right)
    })
  }

  function compare(left: Term, right: Term, negate: boolean): Term {
    return bind(left, (a) =>
      bind(right, (b) => {
        const x = unpack(a),
          y = unpack(b)
        if (
          !['Bool', 'Int', 'Number', 'Text'].includes(String(x.payload.sort)) ||
          !same(x.payload.sort, y.payload.sort)
        )
          return fail('Expected compatible scalar values')
        const payload = branch(equal(x.tag, integer(0)), equal(x.payload, y.payload), flag(true))
        const test = branch(equal(x.tag, y.tag), payload, flag(false))
        return negate ? branch(test, flag(false), flag(true)) : test
      }),
    )
  }

  function typeOf(value: Term): Term {
    return bind(value, (ref) => {
      const { tag, payload } = unpack(ref)
      const names = { Int: 'bigint', Number: 'number', Bool: 'boolean', Text: 'string' }
      const name = typeof payload.sort === 'object' ? 'object' : names[payload.sort as keyof typeof names]
      if (!name) return fail('Expected a concrete typeof operand')
      const text = (text: string): Term => ({ kind: 'literal', sort: 'Text', text })
      const result = text(name)
      if (!nullable(value.sort)) return result
      return branch(
        equal(tag, integer(0)),
        result,
        branch(equal(tag, integer(1)), text('object'), text('undefined')),
      )
    })
  }
  return { truth, logical, coalesce, compare, typeOf }
}
