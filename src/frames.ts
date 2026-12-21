import type { State, Tag, Value, Variable, IR } from './types.js'
import * as ts from 'typescript/unstable/ast'
import { requireModel as need } from './project.js'
import { zero, yes, no, int, or, eq, and, implies } from './logic.js'
import { merge, sameScalar } from './values.js'
type RecordValue = Extract<Value, { kind: 'record' }>
type Root = RecordValue & { address: IR }

// Enumerate all partitions of compatible record parameters through symbolic
// addresses. Equal addresses imply equal initial fields, never the converse.
export function frames(fn: ts.Node, env: Map<string, Value>, vars: Variable[], tags: Tag[]) {
  const pure = tags.filter((t) => t.tag === 'pure'),
    writes = tags.filter((t) => t.tag === 'modifies')
  if (!pure.length && !writes.length) return
  need(
    pure.length <= 1 && !pure[0]?.text && !(pure.length && writes.length),
    fn,
    'Use either @pure or @modifies path',
    'INVALID_CONTRACT',
  )
  const roots = new Map<string, Root>()
  let domain = yes
  for (const [name, record] of env) {
    if (record.kind !== 'record') continue
    need(
      record.tag === zero &&
        !record.sparse &&
        [...record.fields.values()].every((v) => v.x && v.tag === zero),
      fn,
      'Frame parameters require non-null flat records',
    )
    const i = roots.size
    need(i < 6 && vars.length < 32, fn, 'Too many alias parameters', 'EXPANSION_LIMIT')
    const address: IR = i ? ['var', vars.length] : zero
    if (i) {
      const values = Array.from({ length: i + 1 }, (_, j) => j)
      vars.push({ name: name + '$address', kind: 'address', values })
      domain = and(domain, values.map((j) => eq(address, int(j))).reduce(or))
    }
    record.address = address
    for (const other of roots.values()) {
      need(other.fields.size === record.fields.size, fn, 'Aliasing requires the same field layout')
      const fields: IR[] = []
      for (const [k, v] of record.fields) {
        const b = other.fields.get(k)
        need(b && b.kind === v.kind, fn, 'Aliasing requires matching field types')
        fields.push(sameScalar(v, b, fn))
      }
      domain = and(domain, implies(eq(other.address, address), and(...fields)))
    }
    roots.set(name, { ...record, address, fields: new Map(record.fields), writableInput: true })
  }
  need(new Set(vars.map((v) => v.name)).size === vars.length, fn, 'Ambiguous address projection')
  need(
    !roots.size || ![...env.values()].some((v) => v.kind === 'array'),
    fn,
    'Unmodeled aliases through array arguments',
  )
  const permissions = writes.map((w) => {
    const parts = w.text.split('.'),
      base = roots.get(parts[0])
    need(
      parts.length === 2 && base && base.fields.has(parts[1]),
      w.node,
      'Expected @modifies parameter.field',
      'INVALID_CONTRACT',
    )
    return { address: base.address, key: parts[1] }
  })
  return {
    roots,
    domain,
    description: pure.length
      ? '@pure excludes observable input writes. Local allocation is allowed.'
      : 'Frame permissions by address. Arguments in postconditions are entry snapshots. Allowed writes: ' +
        writes.map((w) => w.text).join(', '),
    allowed(address: IR, key: string) {
      return permissions
        .filter((p) => p.key === key)
        .map((p) => eq(p.address, address))
        .reduce(or, no)
    },
    write(s: State, address: IR, key: string, value: Value, node: ts.Node) {
      for (const r of roots.values()) {
        const fields = new Map(s.heap!.get(r.fields) ?? r.fields)
        fields.set(
          key,
          address === r.address ? value : merge(eq(address, r.address), value, fields.get(key)!, node),
        )
        s.heap!.set(r.fields, fields)
      }
    },
  }
}
