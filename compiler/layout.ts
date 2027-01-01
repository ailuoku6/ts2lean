import type { ir } from '@scriptc/compiler'
import { same, type Sort, type Term } from '../src/protocol/program.js'
import { integer, nullable, inertValue } from './semantics.js'

// Compiler union indices are local to a module. Core uses tag 0 for the
// single data arm, 1 for null, and 2 for undefined. Field offsets likewise
// follow the declared Core layout, never the compiler's storage order.
export function layouts(
  records: readonly ir.IrRecordShape[],
  unions: readonly ir.IrUnionDef[],
  fail: (loc: ir.SrcLoc, why: string) => never,
) {
  const shapes = new Map(records.map((shape) => [shape.id, shape]))
  const variants = new Map(unions.map((u) => [u.id, u.arms]))
  const tags = (type: ir.IrType) => (type.kind === 'nullT' ? 1 : type.kind === 'undefinedT' ? 2 : 0)
  function tag(id: string, index: number, loc: ir.SrcLoc) {
    const arm = variants.get(id)?.[index]
    if (!arm) return fail(loc, 'Unknown scriptc union arm')
    return tags(arm)
  }
  const cache = new Map<string, Sort>()
  function sort(type: ir.IrType, loc: ir.SrcLoc, depth = 0): Sort {
    if (depth > 16) return fail(loc, 'Recursive scriptc data')
    const child = (t: ir.IrType) => sort(t, loc, depth + 1)
    switch (type.kind) {
      case 'f64':
        return 'Number'
      case 'bigint':
        return 'Int'
      case 'string':
        return 'Text'
      case 'bool':
        return 'Bool'
      case 'array':
        if (type.optionalElements) return fail(loc, 'Expected a dense scriptc array')
        return { list: child(type.elem) }
      case 'record': {
        const key = 'r:' + type.shapeId
        const known = cache.get(key)
        if (known) return known
        const shape = shapes.get(type.shapeId)
        if (
          !shape ||
          shape.tuple ||
          shape.indexValue ||
          !shape.fields.length ||
          shape.fields.length > 32 ||
          shape.fields.some((f) => f.optional)
        )
          return fail(loc, 'Unsupported scriptc record shape')
        const names = shape.declaredOrder ?? shape.fields.map((f) => f.name)
        if (new Set(names).size !== shape.fields.length || names.length !== shape.fields.length)
          return fail(loc, 'Invalid scriptc field order')
        const fields: [string, Sort][] = names.map((name) => {
          const field = shape.fields.find((f) => f.name === name)
          if (!field) return fail(loc, 'Unknown scriptc field')
          return [name, child(field.type)]
        })
        const result = { fields }
        cache.set(key, result)
        return result
      }
      case 'union': {
        const key = 'u:' + type.unionId
        const known = cache.get(key)
        if (known) return known
        const arms = variants.get(type.unionId)
        const data = arms?.filter((a) => tags(a) === 0)
        if (!arms || data?.length !== 1 || arms.length < 2 || new Set(arms.map(tags)).size !== arms.length)
          return fail(loc, 'Expected one nullable scriptc payload')
        const payload = child(data[0])
        if (nullable(payload)) return fail(loc, 'Nested scriptc union')
        const result: Sort = {
          fields: [
            ['tag', 'Int'],
            ['payload', payload],
          ],
          nullable: arms.map(tags).sort(),
        }
        cache.set(key, result)
        return result
      }
      default:
        return fail(loc, 'Unsupported scriptc type ' + type.kind)
    }
  }
  function matches(type: ir.IrType, expected: Sort, loc: ir.SrcLoc): boolean {
    const actual = sort(type, loc)
    if (same(actual, expected)) return true
    // Structurally equivalent shapes can have a different declaration order.
    // Reads by name use the Core projection; no positional coercion.
    if (
      typeof expected === 'object' &&
      'fields' in expected &&
      !expected.nullable &&
      !expected.variants &&
      !expected.tuple &&
      !expected.settlement &&
      type.kind === 'record'
    ) {
      const shape = shapes.get(type.shapeId)!
      return (
        shape.fields.length === expected.fields.length &&
        expected.fields.every(([key, s]) =>
          shape.fields.some((f) => f.name === key && matches(f.type, s, loc)),
        )
      )
    }
    if (type.kind === 'union' && typeof expected === 'object' && 'fields' in expected && expected.nullable) {
      const arms = variants.get(type.unionId)!
      return (
        arms.map(tags).sort().join() === expected.nullable.join() &&
        matches(arms.find((a) => !tags(a))!, expected.fields[1][1], loc)
      )
    }
    return false
  }
  function empty(s: Sort, loc: ir.SrcLoc): Term {
    return inertValue(s, (why) => fail(loc, why))
  }
  function wrap(type: ir.IrType, index: number, loc: ir.SrcLoc, value?: Term): Term {
    const layout = nullable(sort(type, loc))
    if (!layout || !layout.nullable!.includes(index) || (index === 0) !== !!value)
      return fail(loc, 'Invalid scriptc union construction')
    const payload = layout.fields[1][1]
    if (value && !same(value.sort, payload)) return fail(loc, 'Inconsistent scriptc payload')
    return { kind: 'record', sort: layout, values: [integer(index), value ?? empty(payload, loc)] }
  }
  return { sort, tag, matches, empty, wrap }
}
