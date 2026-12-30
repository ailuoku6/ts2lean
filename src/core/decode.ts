import type { Datum, Ty } from './cfg.js'
import { units, decodeText, textId } from './text.js'
import { InvalidCore, requireChecked, type CheckedUnit } from './validate.js'

/** Read the complete row, including inactive slots, but never expose padding. */
export function decode(checked: CheckedUnit, row: readonly string[]) {
  requireChecked(checked)
  const u = checked.unit
  let index = 0
  const visible = new Set<number>()
  const heap = new Map<number, Datum>()
  const args = u.layouts.map((layout) => {
    let pos = 0
    function next(show: boolean) {
      const c = layout.columns[pos++]
      const v = row[index]
      if (!c || c.index !== index || typeof v !== 'string' || !/^-?\d+$/.test(v))
        throw new InvalidCore('Invalid witness row')
      if (show) {
        if (c.allowed && !c.allowed.includes(v)) throw new InvalidCore('Witness outside column domain')
        if (u.types[c.type].kind === 'number' && !Number.isSafeInteger(Number(v)))
          throw new InvalidCore('Unsafe witness integer')
        visible.add(index)
      }
      index++
      return v
    }
    function read(type: Ty, show: boolean): Datum {
      const t = u.types[type]
      switch (t.kind) {
        case 'bool':
          return { kind: 'bool', value: next(show) === '1' }
        case 'int':
          return { kind: 'int', decimal: next(show) }
        case 'number':
          return { kind: 'dyadic', numerator: next(show), scale: 0 }
        case 'text': {
          const id = BigInt(next(show))
          if (id < 0n) throw new InvalidCore('Negative text ID')
          const value = decodeText(id)
          if (String(value.length) !== next(show)) throw new InvalidCore('Inconsistent UTF-16 witness length')
          return { kind: 'text', units: units(value) }
        }
        case 'promise': {
          const ok = next(show) === '1'
          return { kind: 'settled', ok, value: read(t.item, show && ok) }
        }
        case 'array': {
          const length = layout.fixedLength ?? Number(next(show))
          if (length < 0 || !Number.isSafeInteger(length) || length > (layout.maxLength ?? 4294967295))
            throw new InvalidCore('Invalid witness length')
          const items = Array.from({ length: layout.maxLength ?? 0 }, (_, i) =>
            read(t.item, show && i < length),
          ).slice(0, length)
          // Length-only models admit a concrete dense input of zero elements
          // of the corresponding scalar type repeated length times.
          if (length > items.length) return { kind: 'dense', length, item: u.types[t.item].kind }
          return { kind: 'list', items }
        }
        case 'record': {
          if (t.nullable) {
            const tag = next(show)
            const payload = read(t.fields[1].type, show && tag === '0')
            return tag === '0' ? payload : { kind: tag === '1' ? 'null' : 'undefined' }
          }
          const variant = t.variants?.find((v) => String(textId(v.label)) === row[index])
          if (t.variants && show && !variant) throw new InvalidCore('Unknown discriminant')
          const fields = t.fields.flatMap((f, i) => {
            if (variant && i > 0 && !variant.fields.includes(f.name)) {
              if (f.optional) next(false)
              read(f.type, false)
              return []
            }
            const present = !f.optional || next(show) === '1'
            if (show && !present && row[index] !== '2')
              throw new InvalidCore('Missing property must have undefined tag')
            const value = read(f.type, show && present)
            return present ? [{ name: f.name, value }] : []
          })
          return t.tuple ? { kind: 'list', items: fields.map((f) => f.value) } : { kind: 'object', fields }
        }
        default:
          throw new InvalidCore('Unsupported witness layout')
      }
    }
    let arg = read(layout.type, true)
    if (layout.encoding === 'heap') {
      const address = Number(next(true))
      if (heap.has(address) && JSON.stringify(heap.get(address)) !== JSON.stringify(arg))
        throw new InvalidCore('Inconsistent entry alias')
      heap.set(address, arg)
      arg = { kind: 'ref', address }
    }
    if (pos !== layout.columns.length) throw new InvalidCore('Unused witness columns')
    return arg
  })
  if (index !== row.length) throw new InvalidCore('Extra witness columns')
  return { args, visible, heap: [...heap].map(([address, data]) => ({ address, data })) }
}
