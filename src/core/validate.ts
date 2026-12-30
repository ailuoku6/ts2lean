import { UnsupportedModel } from './regex.js'
import { validText } from './text.js'
import {
  num,
  restricted,
  same,
  type StructuredProgram,
  type Definition,
  type Policy,
  type Sort,
  type Span,
  type Term,
} from './program.js'
import { sha256 } from './digest.js'

import type { CoreUnit as Graph } from './cfg.js'
import { graph } from './graph.js'
import { validateCfg, InvalidCore } from './check-graph.js'
export { InvalidCore, validateCfg }
export class ExpansionLimit extends Error {}
const checked = Symbol('checked')
const issued = new WeakSet<CheckedUnit>()
export function requireChecked(unit: CheckedUnit) {
  if (!issued.has(unit)) throw new InvalidCore('Unvalidated Core snapshot')
}
export interface CheckedUnit {
  readonly [checked]: true
  readonly unit: Graph
  readonly coreDigest: string
  readonly validatorVersion: 2
}
function requireIR(ok: unknown, message: string): asserts ok {
  if (!ok) throw new InvalidCore(message)
}
function site(s: Span) {
  requireIR(
    typeof s.file === 'string' &&
      [s.start, s.end, s.line, s.column].every(Number.isSafeInteger) &&
      s.start >= 0 &&
      s.end >= s.start &&
      s.line > 0 &&
      s.column > 0,
    'Invalid source span',
  )
}
function sort(s: Sort, depth = 0): void {
  requireIR(depth < 16, 'Recursive type')
  if (typeof s === 'string')
    requireIR(
      ['Bool', 'Int', 'Number', 'Text', 'Map', 'Set', 'Optional', 'Table', 'A', 'Tree'].includes(s),
      'Unknown type',
    )
  else if ('fields' in s) {
    requireIR(
      !('list' in s || 'promise' in s) &&
        s.fields.length <= 32 &&
        s.fields.every(([k]) => typeof k === 'string') &&
        s.fields.length &&
        new Set(s.fields.map(([k]) => k)).size === s.fields.length,
      'Invalid record',
    )
    if (s.variants)
      requireIR(
        !s.settlement &&
          !s.tuple &&
          !s.nullable &&
          s.fields[0][1] === 'Text' &&
          s.variants.length >= 2 &&
          s.variants.length <= 32 &&
          new Set(s.variants.map((v) => v.label)).size === s.variants.length &&
          s.variants.every(
            (v) =>
              validText(v.label) &&
              new Set(v.fields).size === v.fields.length &&
              v.fields.every((k) => s.fields.slice(1).some(([name]) => name === k)),
          ) &&
          s.fields
            .slice(1)
            .every(
              ([name, t]) =>
                (typeof t === 'string'
                  ? ['Text', 'Bool', 'Number', 'Int'].includes(t)
                  : 'fields' in t &&
                    t.nullable &&
                    ['Text', 'Bool', 'Number', 'Int'].includes(String(t.fields[1]?.[1]))) &&
                s.variants!.some((v) => v.fields.includes(name)),
            ),
        'Invalid discriminated record',
      )
    if (s.settlement !== undefined)
      requireIR(
        s.settlement === true &&
          !s.nullable &&
          !s.tuple &&
          !s.optional &&
          s.fields.length === 2 &&
          s.fields[0][0] === 'status' &&
          s.fields[0][1] === 'Text' &&
          s.fields[1][0] === 'value' &&
          ['Int', 'Bool', 'Number', 'Text'].includes(String(s.fields[1][1])),
        'Invalid settlement record',
      )
    if (s.optional)
      requireIR(
        !s.nullable &&
          new Set(s.optional).size === s.optional.length &&
          s.optional.every((name) =>
            s.fields.some(
              ([k, v]) => k === name && typeof v === 'object' && 'fields' in v && v.nullable?.includes(2),
            ),
          ),
        'Invalid optional field',
      )
    if (s.tuple)
      requireIR(
        s.fields.every(([k], i) => k === String(i)),
        'Invalid tuple fields',
      )
    if (s.nullable)
      requireIR(
        s.nullable.length >= 2 &&
          s.nullable.length === new Set(s.nullable).size &&
          s.fields[0][0] === 'tag' &&
          s.fields[1][0] === 'payload' &&
          s.fields.length === 2 &&
          s.fields[0][1] === 'Int' &&
          (typeof s.fields[1][1] === 'string' || ('fields' in s.fields[1][1] && !s.fields[1][1].nullable)) &&
          s.nullable.includes(0) &&
          s.nullable.every((n) => [0, 1, 2].includes(n)),
        'Invalid nullable input',
      )
    for (const [, a] of s.fields) sort(a, depth + 1)
  } else {
    requireIR('list' in s !== 'promise' in s, 'Ambiguous sort')
    const item = 'list' in s ? s.list : s.promise
    requireIR(
      typeof item === 'string' ||
        ('list' in s &&
          'fields' in item &&
          !item.tuple &&
          !item.optional &&
          !item.nullable &&
          !item.variants &&
          !item.settlement &&
          item.fields.every(([, s]) => typeof s === 'string')),
      'Expected scalar or flat record item',
    )
    sort(item, depth + 1)
  }
}
type Env = Map<string, Sort>

// Strict lets and scoped branch continuations encode dominance by construction.
// Only an earlier definition may be called. Recursive edges must use iteration.
function inspect(unit: StructuredProgram) {
  requireIR(
    unit.schema === 'ts2lean.core/1' && unit.program.length && unit.program.at(-1)?.id === unit.root,
    'Invalid root',
  )
  const effects = new Set<string>()
  const previous = new Map<string, Definition>()
  let remaining = 64000
  for (const d of unit.program) {
    site(d.source)
    requireIR(d.id === 'f' + previous.size && /^[0-9a-f]{64}$/.test(d.sha256), 'Invalid definition')
    requireIR(
      typeof d.key === 'string' &&
        d.names.every((name) => typeof name === 'string') &&
        d.args.length === d.names.length &&
        new Set(d.names).size === d.names.length,
      'Invalid parameters',
    )
    const params: Env = new Map(d.args.map((s, i) => ['x' + i, s]))
    d.args.forEach((s) => sort(s))
    if (d.frame) {
      requireIR(
        d.id === unit.root && !d.iteration && !d.seed && !!d.pure === (d.frame.length === 0),
        'Invalid frame',
      )
      for (const { root, field } of d.frame) {
        const type = d.args[root]
        requireIR(
          Number.isInteger(root) &&
            typeof type === 'object' &&
            'fields' in type &&
            type.fields.some(([name]) => name === field),
          'Unknown frame field',
        )
      }
    }
    const finiteSort = (s: Sort) =>
      typeof s === 'string' || ('fields' in s && s.nullable && typeof s.fields[1][1] === 'string')
    const paths = new Set<string>()
    for (const { root, path, values } of d.fieldDomains ?? []) {
      const key = JSON.stringify([root, path])
      requireIR(
        d.id === unit.root && Number.isInteger(root) && d.args[root] && path.length && !paths.has(key),
        'Invalid field domain',
      )
      paths.add(key)
      let type = d.args[root]
      for (const name of path) {
        if (typeof type === 'object' && 'fields' in type && type.nullable) type = type.fields[1][1]
        requireIR(
          typeof type === 'object' && 'fields' in type && !type.variants,
          'Expected field domain on data',
        )
        const field = type.fields.find(([key]) => key === name)
        requireIR(field, 'Missing finite field')
        type = field[1]
      }
      requireIR(
        finiteSort(type) && values.length && values.length <= 128 && values.every((v) => /^-?\d+$/.test(v)),
        'Invalid finite field',
      )
    }
    if (d.allowed)
      requireIR(
        d.allowed.length === d.args.length &&
          d.allowed.every(
            (values, i) =>
              values === null ||
              (finiteSort(d.args[i]) && values.length && values.every((v) => /^-?\d+$/.test(v))),
          ),
        'Invalid finite input',
      )
    function visit(t: Term, env: Env, expected?: Sort, pure = true, depth = 0): Sort {
      if (--remaining < 0 || depth > 256) throw new ExpansionLimit('Core term exceeds validation budget')
      if (t.site) site(t.site)
      const s = t.sort
      sort(s)
      if (expected) requireIR(same(s, expected), 'Mismatched result type')
      const go = (a: Term, want?: Sort, scope = env) => visit(a, scope, want, pure, depth + 1)
      switch (t.kind) {
        case 'variable':
          requireIR(env.has(t.text) && same(env.get(t.text)!, s), 'Unbound or mistyped variable')
          break
        case 'literal':
          requireIR(
            typeof t.text === 'string' &&
              (s === 'Text'
                ? validText(t.text)
                : s === 'Bool'
                  ? /^(true|false)$/.test(t.text)
                  : num(s) &&
                    /^-?\d+$/.test(t.text) &&
                    (s !== 'Number' || Number.isSafeInteger(Number(t.text)))) &&
              (t.scale === undefined ||
                (s === 'Number' && Number.isInteger(t.scale) && t.scale >= 0 && t.scale <= 52)),
            'Invalid literal',
          )
          break
        case 'store': {
          const base = go(t.base)
          requireIR(
            d.frame &&
              !pure &&
              typeof base === 'object' &&
              'fields' in base &&
              base.fields.some(([k, v]) => k === t.key && same(v, t.value.sort)),
            'Invalid store',
          )
          effects.add(d.id)
          go(t.value)
          go(t.body, s)
          break
        }
        case 'address':
        case 'entry': {
          const type = go(t.a)
          requireIR(
            d.frame &&
              typeof type === 'object' &&
              'fields' in type &&
              (t.kind === 'entry' ? same(type, s) : s === 'Int'),
            'Invalid reference',
          )
          break
        }
        case 'assert':
          requireIR(
            [
              'MODEL_PRECONDITION',
              'ASSERT_FAILED',
              'UNROLL_LIMIT',
              'NULL_DEREFERENCE',
              'PROMISE_REJECTION',
              'NO_NORMAL_RETURN',
              'NULLISH_OPERAND',
            ].includes(t.code),
            'Invalid assertion kind',
          )
          go(t.condition, 'Bool')
          go(t.body, s)
          break
        case 'fold':
          requireIR(
            t === d.body &&
              unit.root === d.id &&
              s === 'Int' &&
              d.args.length === 1 &&
              d.args[0] === 'Tree' &&
              !d.requires.length &&
              !d.seed &&
              !d.iteration,
            'Invalid tree fold',
          )
          for (const arm of t.arms) {
            const cb = previous.get(arm.fn)
            requireIR(
              cb &&
                cb.pure &&
                !effects.has(arm.fn) &&
                !cb.iteration &&
                !cb.requires.length &&
                cb.body.sort === 'Int' &&
                cb.args.length === arm.fields.length &&
                cb.args.every((s) => s === 'Int'),
              'Invalid constructor function',
            )
          }
          break
        case 'iterate': {
          const base = go(t.base)
          const cb = previous.get(t.callback)
          requireIR(
            ((base === 'Set' && ['Array.some', 'Array.every'].includes(t.op)) ||
              (typeof base === 'object' && 'list' in base)) &&
              cb &&
              !effects.has(t.callback) &&
              !cb.iteration &&
              ['Array.map', 'Array.filter', 'Array.some', 'Array.every', 'Array.reduce'].includes(t.op),
            'Invalid callback',
          )
          const args: Sort[] = [base === 'Set' ? 'Int' : base.list]
          if (t.initial) args.unshift(go(t.initial))
          if (t.indexed !== undefined) {
            requireIR(t.indexed === true && base !== 'Set', 'Indexed callback requires an array')
            args.push('Number', base)
          }
          args.push(...t.captures.map((a) => go(a)))
          requireIR(
            JSON.stringify(args) === JSON.stringify(cb.args) && !!t.initial === (t.op === 'Array.reduce'),
            'Invalid callback arguments',
          )
          const result = cb.body.sort
          requireIR(
            t.initial
              ? same(s, t.initial.sort) && same(s, result)
              : t.op === 'Array.map'
                ? typeof result === 'string' && same(s, { list: result })
                : result === 'Bool' && same(s, t.op === 'Array.filter' ? base : 'Bool'),
            'Invalid callback result',
          )
          break
        }
        case 'collection': {
          const args = t.args.map((v) => go(v))
          const [base, key, v] = args
          const table = base === 'Map' || base === 'Table',
            set = base === 'Set',
            list = typeof base === 'object' && 'list' in base
          const lookup = key === (base === 'Table' ? 'Text' : 'Int')
          const ok =
            t.op === 'equal' || t.op === 'subset'
              ? args.length === 2 &&
                same(base, key) &&
                (list || set || (t.op === 'equal' && (table || base === 'A'))) &&
                s === 'Bool'
              : t.op === 'Collection.copy'
                ? args.length === 1 && (set || base === 'Map') && s === base
                : t.op === 'Collection.has'
                  ? args.length === 2 && (set || base === 'Map') && lookup && s === 'Bool'
                  : t.op === 'Collection.get'
                    ? args.length === 2 && table && lookup && s === 'Optional'
                    : t.op === 'Collection.matches'
                      ? args.length === 2 && base === 'Optional' && key === 'Int' && s === 'Bool'
                      : t.op === 'Collection.set'
                        ? args.length === 3 && table && lookup && v === 'Int' && s === base
                        : t.op === 'Collection.add' || t.op === 'Collection.delete'
                          ? args.length === 2 &&
                            lookup &&
                            s === base &&
                            (set || (base === 'Map' && t.op === 'Collection.delete'))
                          : false
          requireIR(ok, 'Invalid functional collection')
          break
        }
        case 'math':
          requireIR(
            s === 'Number' &&
              (t.op === 'Math.abs'
                ? t.args.length === 1
                : ['Math.min', 'Math.max'].includes(t.op) && t.args.length > 0),
            'Invalid numeric builtin',
          )
          for (const a of t.args) go(a, 'Number')
          break
        case 'builtin': {
          for (const a of t.args) go(a, 'Text')
          const textResult = t.op === 'String.toLowerCase' || t.op === 'String.toUpperCase'
          requireIR(
            same(s, t.op === 'String.split' ? { list: 'Text' } : textResult ? 'Text' : 'Bool'),
            'Invalid text result',
          )
          break
        }
        case 'binary': {
          const a = go(t.a)
          go(t.b, a)
          if (t.op === 'concat') {
            requireIR(a === 'Text' && s === 'Text' && t.b.kind === 'literal', 'Invalid suffix')
            break
          }
          const arithmetic = ['+', '-', '*', '/', '%'].includes(t.op)
          requireIR(
            (arithmetic ? s === a : s === 'Bool') &&
              ((num(a) && (arithmetic || ['<', '<=', '>', '>='].includes(t.op))) ||
                (typeof a === 'string' &&
                  ['Int', 'Bool', 'Number', 'Text'].includes(a) &&
                  ['===', '!=='].includes(t.op))),
            'Invalid operator',
          )
          break
        }
        case 'let':
          requireIR(/^(v\d+|slot\d+|discarded)$/.test(t.name) && !env.has(t.name), 'Invalid local binding')
          go(t.body, s, new Map(env).set(t.name, go(t.arg)))
          break
        case 'if':
          requireIR(t.split === undefined || typeof t.split === 'boolean', 'Invalid branch')
          go(t.test, 'Bool')
          go(t.yes, s)
          go(t.no, s)
          break
        case 'call': {
          const callee = previous.get(t.callee)
          requireIR(
            callee &&
              (!callee.iteration || callee.iteration.infer) &&
              same(s, callee.body.sort) &&
              callee.args.length === t.args.length &&
              (!pure || !effects.has(callee.id)),
            'Invalid call or impure specification',
          )
          if (effects.has(callee.id)) effects.add(d.id)
          t.args.forEach((v, i) => go(v, callee.args[i]))
          break
        }
        case 'trace': {
          requireIR(
            !pure &&
              s === 'Bool' &&
              d.id === unit.root &&
              typeof t.trace.retains === 'boolean' &&
              ['normal', 'throw', 'return'].includes(t.trace.exit),
            'Invalid ownership exit',
          )
          const ids = new Set<number>()
          for (const e of t.trace.events) {
            site(e.source)
            requireIR(
              (e.captured === undefined || (e.event === 'acquire' && typeof e.captured === 'boolean')) &&
                Number.isSafeInteger(e.id) &&
                e.id > 0 &&
                (e.event === 'acquire' ? !ids.has(e.id) : e.event === 'release' && ids.has(e.id)),
              'Unresolved handle',
            )
            ids.add(e.id)
          }
          effects.add(d.id)
          break
        }
        case 'region':
          if (t.external) effects.add(d.id)
          requireIR(
            !pure &&
              t === d.body &&
              typeof t.external === 'boolean' &&
              t.ops.every(
                ([op, ...ids]) =>
                  ['fresh', 'alias', 'use', 'release'].includes(op) &&
                  ids.length === (op === 'alias' || op === 'use' ? 2 : 1) &&
                  ids.every((i) => Number.isSafeInteger(i) && i >= 0),
              ),
            'Invalid region',
          )
          go(t.body, s)
          break
        case 'settle': {
          effects.add(d.id)
          const p = go(t.a)
          requireIR(
            !pure &&
              typeof p === 'object' &&
              'promise' in p &&
              (t.name === 'payload' || /^v\d+$/.test(t.name)) &&
              !env.has(t.name),
            'Invalid settlement',
          )
          go(t.yes, s, new Map(env).set(t.name, p.promise))
          go(t.no, s)
          break
        }
        case 'domain':
          requireIR(
            s === 'Bool' &&
              JSON.stringify(t.sorts) === JSON.stringify(d.args) &&
              t.inputs.length &&
              t.inputs.every((i) => Number.isInteger(i) && d.args[i] && restricted(d.args[i])),
            'Invalid domain',
          )
          break
        case 'array':
          requireIR(typeof s === 'object' && 'list' in s, 'Invalid array')
          t.values.forEach((v) => go(v, s.list))
          break
        case 'record':
          requireIR(
            typeof s === 'object' && 'fields' in s && t.values.length === s.fields.length,
            'Invalid record arity',
          )
          t.values.forEach((v, i) => go(v, s.fields[i][1]))
          break
        case 'field': {
          const r = go(t.a)
          requireIR(
            typeof r === 'object' &&
              'fields' in r &&
              Number.isInteger(t.i) &&
              r.fields[t.i] &&
              same(r.fields[t.i][1], s),
            'Invalid field',
          )
          break
        }
        case 'length':
        case 'read': {
          const a = go(t.a)
          if (a === 'Text' && t.kind === 'length' && s === 'Number') break
          requireIR(
            typeof a === 'object' && 'list' in a && same(s, t.kind === 'read' ? a.list : 'Number'),
            'Invalid list access',
          )
          if (t.kind === 'read') go(t.index, 'Number')
          break
        }
        default:
          throw new InvalidCore('Unknown operation')
      }
      return s
    }
    for (const c of d.requires) {
      site(c.source)
      visit(c.term, d.seed && !d.policy ? new Map([['x0', d.args[0]]]) : params, 'Bool')
    }
    let result: Sort
    if (d.iteration) {
      const it = d.iteration
      const reg = visit(it.start, params)
      const loop = new Map(params).set('state', reg)
      const group =
        (it.kind === 'while' || it.infer) &&
        typeof reg === 'object' &&
        'fields' in reg &&
        !reg.optional &&
        !reg.nullable &&
        !reg.tuple &&
        reg.fields.length >= 2 &&
        reg.fields.length <= 12 &&
        reg.fields.every(([, s]) => s === 'Int')
      if (it.infer !== undefined)
        requireIR(
          it.infer === true &&
            d.args.every((a) => a === 'Int') &&
            (group || reg === 'Int') &&
            !('inv' in it || 'rank' in it),
          'Invalid inferred register loop',
        )
      requireIR(
        (d.id === unit.root || it.infer) && (num(reg) || group) && (it.infer || num(visit(it.rank, loop))),
        'Invalid rank',
      )
      visit(it.guard, loop, 'Bool')
      if (!it.infer) visit(it.inv, loop, 'Bool')
      visit(it.step, loop, reg)
      requireIR(it.kind === 'while' || it.kind === 'tail', 'Invalid iteration')
      result = visit(d.body, loop)
    } else result = visit(d.body, params, undefined, false)
    if (d.returned !== undefined) {
      const lifted = previous.get(d.returned)
      let snapshot = d.body
      while (snapshot.kind === 'let') snapshot = snapshot.body
      requireIR(
        d.id === unit.root &&
          lifted?.pure &&
          !effects.has(lifted.id) &&
          !lifted.iteration &&
          !lifted.requires.length &&
          !lifted.posts.length &&
          !d.iteration &&
          !effects.has(d.id) &&
          ((snapshot.kind === 'literal' && snapshot.sort === 'Bool' && snapshot.text === 'false') ||
            (snapshot.kind === 'record' &&
              typeof snapshot.sort === 'object' &&
              'fields' in snapshot.sort &&
              snapshot.sort.fields.every(([key], i) => key === 'capture' + i) &&
              snapshot.values.every(
                (v, i) => v.kind === 'variable' && typeof v.sort === 'string' && same(v.sort, lifted.args[i]),
              ))),
        'Invalid lifted closure',
      )
    }
    const post = new Map(params).set('result', result)
    for (const c of d.posts) {
      site(c.source)
      visit(c.term, post, 'Bool')
    }
    if (d.seed) {
      requireIR(
        d.id === unit.root && !d.iteration && d.args.length >= 1 && same(result, d.args[0]),
        'Invalid transition',
      )
      visit(d.seed, new Map(), result)
    }
    function policy(p: Policy, env: Env): void {
      switch (p.kind) {
        case 'test':
          visit(p.atom, env, 'Bool')
          break
        case 'all':
        case 'any':
          requireIR(p.items.length, 'Empty policy')
          p.items.forEach((v) => policy(v, env))
          break
        case 'when':
          visit(p.guard, env, 'Bool')
          policy(p.then, env)
          break
        case 'exists':
        case 'forall':
          requireIR(
            /^q\d+$/.test(p.name) && !env.has(p.name) && (p.type === 'Int' || p.type === 'Bool'),
            'Invalid binder',
          )
          policy(p.body, new Map(env).set(p.name, p.type))
          break
        default:
          throw new InvalidCore('Invalid policy')
      }
    }
    if (d.policy) policy(d.policy, post)
    for (const b of d.products ?? [])
      requireIR(
        [b.min, b.max, b.left, b.right].every(Number.isSafeInteger) &&
          b.min <= b.max &&
          num(d.args[b.left]) &&
          d.args[b.left] === d.args[b.right],
        'Invalid product bounds',
      )
    previous.set(d.id, d)
  }
}

export function validate(input: StructuredProgram | Graph): CheckedUnit {
  try {
    const seen = new Set<object>(),
      active = new Set<object>()
    function freeze(value: unknown) {
      if (typeof value === 'number') requireIR(Number.isFinite(value), 'Invalid numeric data')
      if (value === undefined || value === null || ['string', 'number', 'boolean'].includes(typeof value))
        return
      requireIR(
        typeof value === 'object' &&
          (Array.isArray(value) || Object.getPrototypeOf(value) === Object.prototype),
        'Expected data only',
      )
      requireIR(!active.has(value), 'Cyclic core data')
      if (seen.has(value)) return
      active.add(value)
      seen.add(value)
      for (const key of Reflect.ownKeys(value)) {
        const entry = Object.getOwnPropertyDescriptor(value, key)!
        requireIR(
          typeof key === 'string' &&
            'value' in entry &&
            (entry.enumerable || (Array.isArray(value) && key === 'length')),
          'Expected plain data properties',
        )
        freeze(entry.value)
      }
      active.delete(value)
      Object.freeze(value)
    }
    freeze(input)
    const cached = typeof input.root === 'number'
    inspect({ ...input, root: cached ? 'f' + input.root : String(input.root) })
    const unit = graph(input.program, input.configDigest)
    validateCfg(unit)
    if (cached) {
      validateCfg(input as Graph)
      requireIR(JSON.stringify(unit) === JSON.stringify(input), 'Inconsistent CFG and structured definitions')
    }
    freeze(unit)
    const snapshot = Object.freeze({
      [checked]: true as const,
      unit,
      coreDigest: sha256(JSON.stringify(unit)),
      validatorVersion: 2 as const,
    })
    issued.add(snapshot)
    return snapshot
  } catch (e) {
    if (e instanceof UnsupportedModel || e instanceof ExpansionLimit || e instanceof InvalidCore) throw e
    throw new InvalidCore('Malformed core program')
  }
}
