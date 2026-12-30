import type { BlockId, Call, CoreUnit, Edge, Fn, Ty, Val, ValueDef } from './cfg.js'
import { matches, parseRegex } from './regex.js'
import { methods } from './evidence.js'
import { validText, textId } from './text.js'

export class InvalidCore extends Error {}
function requireIR(ok: unknown, message: string): asserts ok {
  if (!ok) throw new InvalidCore(message)
}
// Compute immediate dominators in reverse postorder. A chain of diamonds
// must not allocate a quadratic matrix of sets.
function dominators(succ: BlockId[][], entry: BlockId) {
  const preds = succ.map(() => [] as BlockId[])
  for (const [b, edges] of succ.entries())
    for (const e of edges) {
      requireIR(preds[e], 'Missing edge destination')
      preds[e].push(b as BlockId)
    }
  requireIR(!preds[entry]?.length, 'Invalid entry block')
  const order: BlockId[] = [],
    seen = new Set<BlockId>(),
    stack = [entry]
  while (stack.length) {
    const b = stack.at(-1)!
    if (b < 0) {
      order.push(~b as BlockId)
      stack.pop()
      continue
    }
    if (seen.has(b)) {
      stack.pop()
      continue
    }
    seen.add(b)
    stack.pop()
    // Negative markers distinguish postorder visits from forward edges.
    stack.push(~b as BlockId, ...succ[b])
  }
  requireIR(order.length === succ.length, 'Unreachable block')
  order.reverse()
  const rank = new Map(order.map((id, i) => [id, i]))
  const parent = new Map([[entry, entry]])
  let changed = true
  while (changed) {
    changed = false
    for (const id of order) {
      if (id === entry) continue
      const [first, ...rest] = preds[id].filter((v) => parent.has(v))
      let a = first
      for (let b of rest)
        while (a !== b) {
          if (rank.get(a)! > rank.get(b)!) a = parent.get(a)!
          else b = parent.get(b)!
        }
      if (parent.get(id) !== a) {
        parent.set(id, a)
        changed = true
      }
    }
  }
  return (def: BlockId, use: BlockId) => {
    while (rank.get(use)! > rank.get(def)!) use = parent.get(use)!
    return def === use
  }
}

export function validateCfg(u: CoreUnit) {
  const { functions, origins, types, bindings } = u
  const effects = new Set<Fn>(),
    calls = functions.map(() => new Set<Fn>())
  const entry = (id: Fn) => functions[id]?.blocks[functions[id].entry]
  const validSite = (s: number) => Number.isInteger(s) && !!origins[s]
  requireIR(entry(u.root) && /^[0-9a-f]{64}$/.test(u.configDigest), 'Invalid root or configuration')
  const replayCounts = { regex: 0, text: 0 }
  for (const e of u.evidence) {
    const ascii = (s: string) => validText(s) && !/[^\x00-\x7f]/.test(s)
    if (e.kind === 'regex') {
      requireIR(
        ++replayCounts.regex <= 128 &&
          ascii(e.text) &&
          matches(parseRegex(e.pattern, e.flags), e.text) === e.matched,
        'Invalid regex replay evidence',
      )
    } else {
      const unary = e.op === 'String.toLowerCase' || e.op === 'String.toUpperCase'
      requireIR(
        Object.hasOwn(methods, e.op) &&
          ++replayCounts.text <= 128 &&
          ascii(e.text) &&
          e.args.length === (unary ? 0 : 1) &&
          e.args.every(ascii),
        'Invalid text replay evidence',
      )
      const [arg] = e.args
      const expected =
        e.op === 'String.toLowerCase'
          ? e.text.toLowerCase()
          : e.op === 'String.toUpperCase'
            ? e.text.toUpperCase()
            : e.op === 'String.startsWith'
              ? e.text.startsWith(arg)
              : e.op === 'String.endsWith'
                ? e.text.endsWith(arg)
                : e.op === 'String.includes'
                  ? e.text.includes(arg)
                  : e.text.split(arg)
      requireIR(
        !(e.op === 'String.split' && (!arg || e.text.length * arg.length > 8192)) &&
          !(e.op === 'String.includes' && e.text.length * arg.length > 8192) &&
          (!Array.isArray(expected) || expected.length <= 32) &&
          JSON.stringify(expected) === JSON.stringify(e.result),
        'Invalid string replay evidence',
      )
    }
  }
  for (const t of types) {
    if (t.kind === 'literal') {
      const v = t.value
      requireIR(
        v.kind === 'int'
          ? /^-?\d+$/.test(v.decimal)
          : v.kind === 'dyadic'
            ? /^-?\d+$/.test(v.numerator) && Number.isInteger(v.scale) && v.scale >= 0 && v.scale <= 52
            : v.kind === 'text'
              ? v.units.length <= 256 && v.units.every((n) => Number.isInteger(n) && n >= 0 && n <= 0xffff)
              : v.kind === 'bool'
                ? typeof v.value === 'boolean'
                : true,
        'Invalid core literal',
      )
    } else if (t.kind === 'union')
      requireIR(t.variants.length > 0 && t.variants.every((v) => !!types[v]), 'Invalid union type')
    else if (t.kind === 'record')
      requireIR(
        t.fields.length > 0 &&
          new Set(t.fields.map((v) => v.name)).size === t.fields.length &&
          t.fields.every((v) => !!types[v.type] && typeof v.optional === 'boolean') &&
          (!t.settlement ||
            (!t.tuple &&
              !t.nullable &&
              t.fields.length === 2 &&
              t.fields.every((f) => !f.optional) &&
              t.fields[0].name === 'status' &&
              types[t.fields[0].type].kind === 'text' &&
              t.fields[1].name === 'value' &&
              ['text', 'int', 'number', 'bool'].includes(types[t.fields[1].type].kind))),
        'Invalid record type',
      )
    else if (t.kind === 'tuple')
      requireIR(
        t.items.every((v) => !!types[v]),
        'Invalid tuple type',
      )
    else if (
      t.kind === 'option' ||
      t.kind === 'array' ||
      t.kind === 'promise' ||
      t.kind === 'cell' ||
      t.kind === 'set'
    )
      requireIR(!!types[t.item], 'Invalid container type')
    else if (t.kind === 'map') requireIR(!!types[t.key] && !!types[t.value], 'Invalid map type')
    else if (t.kind === 'function')
      requireIR(t.params.every((v) => !!types[v]) && !!types[t.result], 'Invalid function type')
    else if (t.kind === 'opaque') requireIR(!!bindings[t.parameter], 'Invalid opaque type')
  }
  for (const [i, o] of origins.entries()) {
    const s = o.span
    requireIR(
      typeof s.file === 'string' &&
        [s.start, s.end, s.line, s.column].every(Number.isSafeInteger) &&
        s.start >= 0 &&
        s.end >= s.start &&
        s.column > 0 &&
        s.line > 0 &&
        o.rule &&
        o.parents.every((p) => validSite(p) && p < i),
      'Invalid origin',
    )
  }
  for (const [i, f] of functions.entries()) {
    const id = f.id
    const args = [...f.captures, ...f.params]
    requireIR(
      id === i &&
        bindings[f.binding] &&
        types[f.result] &&
        entry(id)?.params.length === args.length &&
        args.every((x, j) => bindings[x] && entry(id).params[j].binding === x),
      'Invalid function signature',
    )
    const defs = new Map<Val, { block: BlockId; index: number; type: Ty }>()
    const successors = f.blocks.map((b, j) => {
      requireIR(b.id === j && b.end && validSite(b.end.site), 'Invalid or missing terminator')
      function define(v: ValueDef, index: number) {
        requireIR(
          Number.isInteger(v.id) && v.id >= 0 && !defs.has(v.id) && types[v.type] && validSite(v.site),
          'Invalid or duplicate definition',
        )
        defs.set(v.id, { block: b.id, index, type: v.type })
      }
      for (const v of b.params) define(v, -1)
      b.instructions.forEach(({ out }, n) => define(out, n))
      const e = b.end
      switch (e.kind) {
        case 'jump':
          return [e.to.block]
        case 'branch':
          return [e.yes.block, e.no.block]
        case 'await':
        case 'invoke':
          return [e.normal.block, e.raised.block]
        case 'throw':
        case 'return':
          return []
        default:
          throw new InvalidCore('Unknown exit')
      }
    })
    const dominates = dominators(successors, f.entry)
    for (const b of f.blocks) {
      let index = 0
      const use = (v: Val) => {
        const d = defs.get(v)
        requireIR(
          d && (d.block === b.id ? d.index < index : dominates(d.block, b.id)),
          'Value does not dominate use',
        )
        return d.type
      }
      function call(c: Call, output?: Ty) {
        const callee = c.callee
        if (c.receiver !== undefined) use(c.receiver)
        const args = c.args.map(use)
        const result = output === undefined ? undefined : types[output]
        if (callee.kind === 'direct') {
          const ps = entry(callee.fn)?.params
          requireIR(
            c.callback === undefined &&
              c.receiver === undefined &&
              c.evidence === undefined &&
              callee.fn < id &&
              ps?.length === args.length &&
              args.every((t, i) => t === ps[i].type),
            'Invalid direct call',
          )
          calls[id].add(callee.fn)
          return functions[callee.fn].result
        }
        if (callee.kind === 'builtin') {
          requireIR(bindings[callee.binding]?.builtin === callee.op, 'Unresolved builtin')
          if (c.callback) {
            const { fn, captures } = c.callback
            const receiver = c.receiver === undefined ? undefined : types[use(c.receiver)]
            requireIR(
              result &&
                c.evidence === undefined &&
                ['Array.map', 'Array.filter', 'Array.some', 'Array.every', 'Array.reduce'].includes(
                  callee.op,
                ) &&
                (receiver?.kind === 'array' ||
                  (receiver?.kind === 'set' && ['Array.every', 'Array.some'].includes(callee.op))) &&
                fn < id &&
                !effects.has(fn) &&
                args.length === (callee.op === 'Array.reduce' ? 1 : 0),
              'Invalid array operation',
            )
            const actual = [...args, receiver.item]
            if (c.callback.indexed !== undefined) {
              const indexType = types.findIndex((t) => t.kind === 'number')
              requireIR(
                c.callback.indexed === true && receiver.kind === 'array' && indexType >= 0,
                'Invalid indexed callback',
              )
              actual.push(indexType as Ty, use(c.receiver!))
            }
            actual.push(...captures.map(use))
            const ps = entry(fn)?.params
            requireIR(
              ps?.length === actual.length && actual.every((v, i) => v === ps[i].type),
              'Invalid callback arity',
            )
            const ret = functions[fn].result
            requireIR(
              callee.op === 'Array.reduce'
                ? ret === args[0] && ret === output
                : callee.op === 'Array.map'
                  ? result.kind === 'array' && result.item === ret
                  : types[ret].kind === 'bool' &&
                    (callee.op === 'Array.filter' ? output === use(c.receiver!) : result.kind === 'bool'),
              'Invalid callback result',
            )
            calls[id].add(fn)
            return
          }
          if (callee.op.startsWith('Collection.') || ['equal', 'subset'].includes(callee.op)) {
            requireIR(
              args.length > 0 && c.evidence === undefined && c.receiver === undefined && result,
              'Invalid collection operation',
            )
            const a = types[args[0]],
              key = args[1],
              value = args[2]
            const set = a.kind === 'set',
              map = a.kind === 'map',
              list = a.kind === 'array'
            const lookup = map ? a.key === key : set && a.item === key
            const predicate = result.kind === 'bool' && args.length === 2
            const update = output === args[0] && lookup
            const op = callee.op
            requireIR(
              op === 'equal' || op === 'subset'
                ? predicate &&
                    args[0] === key &&
                    (list || set || (op === 'equal' && (map || a.kind === 'opaque')))
                : op === 'Collection.copy'
                  ? args.length === 1 && (set || map) && output === args[0]
                  : op === 'Collection.has'
                    ? predicate && lookup
                    : op === 'Collection.get'
                      ? args.length === 2 &&
                        map &&
                        lookup &&
                        result.kind === 'option' &&
                        result.item === a.value
                      : op === 'Collection.matches'
                        ? predicate && a.kind === 'option' && a.item === key
                        : op === 'Collection.set'
                          ? args.length === 3 && map && update && value === a.value
                          : op === 'Collection.add' || op === 'Collection.delete'
                            ? args.length === 2 && update && (set || op === 'Collection.delete')
                            : false,
              'Invalid collection signature',
            )
            return
          }
          if (['Math.min', 'Math.max', 'Math.abs'].includes(callee.op)) {
            requireIR(
              args.length > 0 &&
                args.every((t) => types[t].kind === 'number') &&
                (callee.op !== 'Math.abs' || args.length === 1) &&
                c.evidence === undefined,
              'Invalid math call',
            )
            return args[0]
          }
          const e = c.evidence === undefined ? undefined : u.evidence[c.evidence]
          requireIR(
            e &&
              c.receiver !== undefined &&
              (e.kind === 'regex'
                ? callee.op === 'RegExp.test' && types[use(c.receiver)].kind === 'handle' && args.length === 1
                : e.op === callee.op &&
                  types[use(c.receiver)].kind === 'text' &&
                  args.length === e.args.length) &&
              args.every((t) => types[t].kind === 'text'),
            'Missing replay obligation',
          )
          const value = e.kind === 'regex' ? e.matched : e.result
          requireIR(
            result &&
              (Array.isArray(value)
                ? result.kind === 'array' && types[result.item].kind === 'text'
                : result.kind === (typeof value === 'string' ? 'text' : 'bool')),
            'Invalid replay result',
          )
          return
        }
        throw new InvalidCore('Unmodeled indirect call')
      }
      for (const { out, op } of b.instructions) {
        const type = types[out.type],
          k = type.kind
        switch (op.kind) {
          case 'binary': {
            const a = use(op.left),
              r = use(op.right)
            requireIR(
              a === r &&
                (op.op === 'strictEq'
                  ? ['int', 'number', 'bool', 'text'].includes(types[a].kind)
                  : op.op === 'concat'
                    ? types[a].kind === 'text'
                    : ['int', 'number'].includes(types[a].kind)) &&
                (['strictEq', 'lt', 'le', 'gt', 'ge'].includes(op.op) ? k === 'bool' : a === out.type),
              'Invalid binary operation',
            )
            break
          }
          case 'unary': {
            const input = use(op.arg)
            const a = types[input]
            requireIR(
              op.op === 'address'
                ? a.kind === 'record' && k === 'int'
                : op.op === 'entry'
                  ? a.kind === 'record' && input === out.type
                  : op.op === 'length'
                    ? k === 'number' && (a.kind === 'array' || a.kind === 'text')
                    : op.op === 'not'
                      ? k === 'bool' && a.kind === 'bool'
                      : op.op === 'truth'
                        ? k === 'bool'
                        : op.op === 'isNullish'
                          ? k === 'bool' &&
                            (a.kind === 'null' || a.kind === 'undefined' || a.kind === 'union')
                          : (a.kind === 'int' || a.kind === 'number') && input === out.type,
              'Invalid unary operation',
            )
            break
          }
          case 'const':
            requireIR(
              (op.literal.kind === 'dyadic' ? 'number' : op.literal.kind) === k,
              'Invalid literal type',
            )
            break
          case 'regex':
            requireIR(k === 'handle', 'Invalid pattern')
            break
          case 'domain':
            op.inputs.forEach(use)
            requireIR(k === 'bool', 'Invalid domain test')
            break
          case 'fold': {
            requireIR(
              id === u.root &&
                types[use(op.tree)].kind === 'tree' &&
                k === 'int' &&
                op.arms.length === 2 &&
                op.arms[0].label !== op.arms[1].label &&
                op.arms.some((a) => a.fields.every((f) => !f.child)) &&
                op.arms.some((a) => a.fields.some((f) => f.child)),
              'Invalid fold coverage',
            )
            for (const arm of op.arms) {
              const params = entry(arm.fn)?.params
              requireIR(
                validText(arm.label) &&
                  new Set(arm.fields.map((f) => f.name)).size === arm.fields.length &&
                  arm.fields.every((f) => typeof f.child === 'boolean' && f.name !== op.tag) &&
                  arm.fn < id &&
                  !effects.has(arm.fn) &&
                  params?.length === arm.fields.length &&
                  params.every((p) => types[p.type].kind === 'int') &&
                  functions[arm.fn].result === out.type,
                'Invalid fold arm',
              )
              calls[id].add(arm.fn)
            }
            break
          }
          case 'trace': {
            effects.add(id)
            const { events, retains, exit } = op.trace
            requireIR(
              k === 'bool' &&
                id === u.root &&
                typeof retains === 'boolean' &&
                ['normal', 'return', 'throw'].includes(exit),
              'Invalid ownership result',
            )
            const acquired = new Set<number>()
            for (const e of events) {
              requireIR(
                Number.isSafeInteger(e.id) &&
                  e.id > 0 &&
                  (e.event === 'acquire'
                    ? !acquired.has(e.id) && (e.captured === undefined || typeof e.captured === 'boolean')
                    : e.event === 'release' && acquired.has(e.id) && e.captured === undefined),
                'Invalid ownership trace',
              )
              acquired.add(e.id)
            }
            break
          }
          case 'region':
            if (op.external) effects.add(id)
            requireIR(k === 'undefined', 'Invalid region')
            break
          case 'alloc': {
            const args = op.entries.map((x) => use(x.value))
            requireIR(
              type.kind === 'array'
                ? args.every((t) => t === type.item)
                : type.kind === 'record' &&
                    type.fields.length === args.length &&
                    type.fields.every((v, i) => v.name === op.entries[i].key && v.type === args[i]),
              'Invalid allocation',
            )
            break
          }
          case 'store':
          case 'load': {
            const p = op.place
            const a = types[use(p.kind === 'cell' ? p.cell : p.base)]
            const t =
              p.kind === 'cell' && a.kind === 'cell'
                ? a.item
                : p.kind === 'field' && a.kind === 'record'
                  ? a.fields.find((v) => v.name === p.key)?.type
                  : p.kind === 'element' && a.kind === 'array' && types[use(p.index)].kind === 'number'
                    ? a.item
                    : undefined
            if (op.kind === 'store') {
              requireIR(
                id === u.root &&
                  u.program[id]?.frame &&
                  p.kind === 'field' &&
                  k === 'undefined' &&
                  t === use(op.value),
                'Invalid store',
              )
              effects.add(id)
            } else requireIR(t === out.type, 'Invalid load')
            break
          }
          case 'call': {
            const t = call(op.call, out.type)
            requireIR(t === undefined || t === out.type, 'Invalid call result')
            break
          }
          case 'assert':
            requireIR(types[use(op.condition)].kind === 'bool' && k === 'undefined', 'Invalid assertion')
            break
          default:
            throw new InvalidCore('Unknown instruction')
        }
        index++
      }
      const edge = (e: Edge, implicit?: Ty | 'exception') => {
        const ps = f.blocks[e.block].params
        const offset = implicit === undefined ? 0 : 1
        requireIR(
          ps.length === e.args.length + offset &&
            (implicit === undefined ||
              (implicit === 'exception'
                ? types[ps[0].type].kind === 'undefined'
                : ps[0].type === implicit)) &&
            e.args.every((v, j) => use(v) === ps[j + offset].type),
          'Block argument mismatch',
        )
      }
      const e = b.end
      switch (e.kind) {
        case 'jump':
          edge(e.to)
          break
        case 'branch':
          requireIR(
            types[use(e.test)].kind === 'bool' && (e.join === undefined || f.blocks[e.join]),
            'Invalid branch',
          )
          if (e.join !== undefined) {
            const reaches = (from: BlockId) => {
              const seen = new Set<BlockId>()
              const pending = [from]
              while (pending.length) {
                const next = pending.pop()!
                if (next === e.join) return true
                if (seen.has(next)) continue
                seen.add(next)
                pending.push(...successors[next])
              }
              return false
            }
            requireIR(reaches(e.yes.block) && reaches(e.no.block), 'Branch edge does not reach declared join')
          }
          edge(e.yes)
          edge(e.no)
          break
        case 'return':
          requireIR(use(e.value) === f.result, 'Invalid return')
          break
        case 'throw':
          effects.add(id)
          use(e.value)
          break
        case 'invoke': {
          effects.add(id)
          const result = call(e.call)
          requireIR(result !== undefined, 'No invocation model')
          edge(e.normal, result)
          edge(e.raised, 'exception')
          break
        }
        case 'await': {
          effects.add(id)
          const t = types[use(e.promise)]
          requireIR(f.async && t.kind === 'promise', 'Invalid await')
          if (e.join !== undefined) {
            const a = f.blocks[e.normal.block]?.end,
              b = f.blocks[e.raised.block]?.end
            const params = f.blocks[e.join]?.params
            const outcome = params?.length === 1 && types[params[0].type]
            requireIR(
              a?.kind === 'jump' &&
                a.to.block === e.join &&
                b?.kind === 'jump' &&
                b.to.block === e.join &&
                outcome &&
                outcome.kind === 'record' &&
                outcome.settlement,
              'Invalid settlement join',
            )
          }
          edge(e.normal, t.item)
          edge(e.raised, 'exception')
          break
        }
      }
    }
    if (f.async || [...calls[id]].some((n) => effects.has(n))) effects.add(id)
  }
  requireIR(u.contracts.length === u.program.length, 'Missing contract')
  for (const [i, c] of u.contracts.entries()) {
    requireIR(
      c.owner === i && (c.frame !== 'pure' || !effects.has(c.owner) || u.program[i].frame?.length === 0),
      'Invalid frame',
    )
    const args = entry(c.owner).params.map((v) => v.type)
    if (typeof c.frame !== 'string')
      for (const permission of c.frame) {
        const type = types[args[functions[c.owner].params.indexOf(permission.root)]]
        requireIR(
          type?.kind === 'record' && type.fields.some((f) => f.name === permission.field),
          'Invalid frame field',
        )
      }
    function pure(fn: Fn, params: Ty[], result: string) {
      const ps = entry(fn)?.params
      requireIR(
        ps?.length === params.length &&
          params.every((t, i) => t === ps[i].type) &&
          !effects.has(fn) &&
          bindings[functions[fn].binding].role === 'contract' &&
          types[functions[fn].result].kind === result,
        'Impure or mistyped contract',
      )
    }
    for (const clause of c.requires) pure(clause.fn, args, 'bool')
    for (const clause of c.ensures) pure(clause.fn, [...args, functions[i].result], 'bool')
    if (c.initial !== undefined) {
      requireIR(
        args.length && functions[c.initial]?.result === args[0] && functions[i].result === args[0],
        'Invalid state type',
      )
      pure(c.initial, [], types[args[0]].kind)
    }
    for (const loop of c.loops) {
      const ps = functions[i].blocks[loop.header]?.params.map((v) => v.type)
      requireIR(ps, 'Invalid loop header')
      if (u.program[i].iteration?.infer) {
        requireIR(!loop.invariants.length && !loop.decreases, 'Unexpected inferred loop annotation')
        continue
      }
      requireIR(loop.invariants.length && loop.decreases, 'Missing loop annotation')
      for (const inv of loop.invariants) pure(inv.fn, ps, 'bool')
      const rank = types[functions[loop.decreases.fn].result].kind
      requireIR(rank === 'number' || rank === 'int', 'Invalid loop rank')
      pure(loop.decreases.fn, ps, rank)
    }
  }
  const rootParams = entry(u.root)!.params
  requireIR(u.layouts.length === rootParams.length, 'Missing input layout')
  let nextColumn = 0
  for (let i = 0; i < u.layouts.length; i++) {
    const layout = u.layouts[i]
    requireIR(
      layout.param === rootParams[i].binding && layout.type === rootParams[i].type,
      'Input layout does not match parameter',
    )
    const type = types[layout.type]
    if (type.kind === 'record' && type.variants) {
      const selector = layout.columns[0]
      requireIR(
        selector?.role === 'selector' &&
          selector.path.length === 1 &&
          selector.path[0] === type.fields[0].name &&
          types[type.fields[0].type].kind === 'text' &&
          selector.type === type.fields[0].type &&
          JSON.stringify(selector.allowed) ===
            JSON.stringify(type.variants.map((v) => String(textId(v.label)))),
        'Invalid variant selector',
      )
    }
    for (const column of layout.columns) {
      requireIR(
        column.index === nextColumn++ && column.root === layout.param && !!types[column.type],
        'Invalid input column',
      )
      if (column.derivedFrom !== undefined)
        requireIR(
          Number.isInteger(column.derivedFrom) &&
            column.derivedFrom >= 0 &&
            column.derivedFrom < column.index,
          'Invalid derived column',
        )
      if (column.allowed)
        requireIR(
          column.allowed.length > 0 && new Set(column.allowed).size === column.allowed.length,
          'Invalid input domain',
        )
    }
    if (layout.fixedLength !== undefined)
      requireIR(layout.fixedLength === layout.maxLength, 'Invalid fixed length')
    if (layout.maxLength !== undefined)
      requireIR(
        Number.isInteger(layout.maxLength) &&
          layout.maxLength >= 0 &&
          layout.maxLength <= (layout.fixedLength !== undefined ? 64 : 32) &&
          types[layout.type].kind === 'array',
        'Invalid array layout bound',
      )
  }
}
