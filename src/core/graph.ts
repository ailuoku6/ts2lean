import { units, textId } from './text.js'
import { UnsupportedModel } from './regex.js'
import { conjuncts, evidence, fixedBindings } from './evidence.js'
import type { Evidence } from './cfg.js'
import type {
  Binding,
  Block,
  BlockId,
  Column,
  Contract,
  CoreFunction,
  CoreType,
  CoreUnit,
  End,
  Fn,
  Inst,
  Layout,
  Op,
  Op2,
  Origin,
  Site,
  Span,
  Sym,
  Ty,
  Val,
  ValueDef,
} from './cfg.js'
import type { Definition, Sort, Term } from './program.js'
import { sha256 } from './digest.js'

const binary: Record<string, Op2> = {
  concat: 'concat',
  '+': 'add',
  '-': 'sub',
  '*': 'mul',
  '/': 'div',
  '%': 'rem',
  '<': 'lt',
  '<=': 'le',
  '>': 'gt',
  '>=': 'ge',
  '===': 'strictEq',
  '!==': 'strictEq',
}
type Draft = { id: BlockId; params: ValueDef[]; instructions: Inst[]; end?: End }
type Env = Map<string, Val>
type Param = [string, Sort]

export function arrayBound(d: Pick<Definition, 'requires'>, index: number) {
  // The bound must precede any potentially unsafe premise. No earlier
  // precondition safety goal can be restricted to a later input domain.
  for (const premise of d.requires)
    for (const t of conjuncts(premise.term)) {
      if (
        t?.kind === 'binary' &&
        ['===', '<='].includes(t.op) &&
        t.a.kind === 'length' &&
        t.a.a.kind === 'variable' &&
        typeof t.a.a.sort === 'object' &&
        'list' in t.a.a.sort &&
        t.b.kind === 'literal' &&
        t.b.sort === 'Number' &&
        !t.b.scale &&
        Number(t.b.text) <= (t.op === '===' ? 64 : 32) &&
        Number(t.b.text) >= 0
      ) {
        if (t.a.a.text === 'x' + index) return { max: Number(t.b.text), exact: t.op === '===' }
      } else return
    }
}

export function graph(program: Definition[], configDigest = sha256('{}')): CoreUnit {
  const types: CoreType[] = [],
    origins: Origin[] = [],
    bindings: Binding[] = [],
    functions: CoreFunction[] = [],
    contracts: Contract[] = [],
    layouts: Layout[] = []
  const proofs: Evidence[] = []
  const main = program.at(-1)!
  const fixed = fixedBindings(main)
  const interned = new Map<string, Ty>()
  function intern(type: CoreType): Ty {
    const key = JSON.stringify(type)
    const found = interned.get(key)
    if (found !== undefined) return found
    const id = types.length as Ty
    types.push(type)
    interned.set(key, id)
    return id
  }
  function ty(s: Sort): Ty {
    if (s === 'Tree') return intern({ kind: 'tree' })
    if (s === 'Map' || s === 'Table')
      return intern({ kind: 'map', key: ty(s === 'Map' ? 'Int' : 'Text'), value: ty('Int') })
    if (s === 'Set') return intern({ kind: 'set', item: ty('Int') })
    if (s === 'Optional') return intern({ kind: 'option', item: ty('Int') })
    if (s === 'A') {
      const parameter = bindings.find((b) => b.role === 'type')?.id ?? bind('A', 'type', main.source)
      return intern({ kind: 'opaque', parameter })
    }
    if (typeof s === 'string')
      return intern({
        kind: s === 'Bool' ? 'bool' : s === 'Int' ? 'int' : s === 'Number' ? 'number' : 'text',
      })
    if ('list' in s) return intern({ kind: 'array', item: ty(s.list) })
    if ('promise' in s) return intern({ kind: 'promise', item: ty(s.promise) })
    return intern({
      kind: 'record',
      nullable: s.nullable,
      tuple: s.tuple,
      variants: s.variants,
      settlement: s.settlement,
      fields: s.fields.map(([name, v]) => ({ name, type: ty(v), optional: !!s.optional?.includes(name) })),
    })
  }
  function bind(name: string, role: Binding['role'], declaration: Span): Sym {
    const id = bindings.length as Sym
    bindings.push({ id, name, role, declaration })
    return id
  }
  function locate(span: Span, rule: string, parent?: Site): Site {
    const id = origins.length as Site
    origins.push({ span, rule, parents: parent === undefined ? [] : [parent] })
    return id
  }
  const headers = new Map<Fn, BlockId>()
  function build(
    id: Fn,
    name: string,
    source: Span,
    args: Param[],
    body: Term,
    d?: Definition,
    fixedInputs: Map<string, string | null> = d === main ? fixed : new Map(),
  ): CoreFunction {
    const binding = bind(name, d ? 'function' : 'contract', source)
    const site = locate(source, d ? 'function' : 'clause')
    const params = args.map(([key], i) => bind(d?.names[i] ?? key, 'param', source))
    const drafts: Draft[] = []
    let serial = 0,
      async = false
    const value = (type: Ty, site: Site, binding?: Sym): ValueDef => ({
      id: serial++ as Val,
      type,
      binding,
      site,
    })
    function block(...params: ValueDef[]) {
      const b: Draft = { id: drafts.length as BlockId, params, instructions: [] }
      drafts.push(b)
      return b
    }
    let cur = block(...args.map(([, s], i) => value(ty(s), site, params[i])))
    const env: Env = new Map(args.map(([n], i) => [n, cur.params[i].id]))
    function emit(op: Op, type: Ty, site: Site): Val {
      const out = value(type, site)
      cur.instructions.push({ out, op })
      return out.id
    }
    function lower(t: Term, scope: Env, base: Site): Val {
      if (t.kind === 'variable') return scope.get(t.text)!
      const at = locate(t.site ?? origins[base].span, t.kind, base)
      const go = (a: Term) => lower(a, scope, at)
      const out = (op: Op) => emit(op, ty(t.sort), at)
      switch (t.kind) {
        case 'store': {
          const base = go(t.base),
            value = go(t.value)
          emit(
            { kind: 'store', place: { kind: 'field', base, key: t.key }, value },
            intern({ kind: 'undefined' }),
            at,
          )
          return go(t.body)
        }
        case 'entry':
        case 'address':
          return out({ kind: 'unary', op: t.kind, arg: go(t.a) })
        case 'assert': {
          emit(
            { kind: 'assert', condition: go(t.condition), code: t.code },
            intern({ kind: 'undefined' }),
            at,
          )
          return go(t.body)
        }
        case 'fold':
          return out({
            kind: 'fold',
            tree: scope.get('x0')!,
            tag: t.tag,
            arms: t.arms.map((a) => ({ ...a, fn: Number(a.fn.slice(1)) as Fn })),
          })
        case 'iterate': {
          const binding = bind(t.op, 'builtin', origins[at].span)
          bindings[binding].builtin = t.op
          const receiver = go(t.base)
          const callback = {
            indexed: t.indexed,
            fn: Number(t.callback.slice(1)) as Fn,
            captures: t.captures.map(go),
          }
          return out({
            kind: 'call',
            call: {
              callee: { kind: 'builtin', op: t.op, binding },
              receiver,
              callback,
              args: t.initial ? [go(t.initial)] : [],
            },
          })
        }
        case 'collection':
        case 'math': {
          const binding = bind(t.op, 'builtin', origins[at].span)
          bindings[binding].builtin = t.op
          return out({
            kind: 'call',
            call: { callee: { kind: 'builtin', op: t.op, binding }, args: t.args.map(go) },
          })
        }
        case 'builtin': {
          if (main.iteration || main.seed || (!d && name !== 'ensures'))
            throw new UnsupportedModel('Text replay requires a non-inductive body or postcondition')
          const e = evidence(t, fixedInputs)
          let index = proofs.findIndex((v) => JSON.stringify(e) === JSON.stringify(v))
          if (index < 0) {
            if (proofs.filter((v) => v.kind === e.kind).length >= 128)
              throw new UnsupportedModel('Too many replay obligations')
            index = proofs.push(e) - 1
          }
          const binding = bind(t.op, 'builtin', origins[at].span)
          bindings[binding].builtin = t.op
          const receiver =
            e.kind === 'regex'
              ? emit({ kind: 'regex', pattern: e.pattern, flags: e.flags }, intern({ kind: 'handle' }), at)
              : go(t.args[0])
          return out({
            kind: 'call',
            call: {
              callee: { kind: 'builtin', op: t.op, binding },
              receiver,
              args: t.args.slice(e.kind === 'regex' ? 0 : 1).map(go),
              evidence: index,
            },
          })
        }
        case 'literal':
          return out({
            kind: 'const',
            literal:
              t.sort === 'Text'
                ? { kind: 'text', units: units(t.text) }
                : t.sort === 'Bool'
                  ? { kind: 'bool', value: t.text === 'true' }
                  : t.sort === 'Number'
                    ? { kind: 'dyadic', numerator: t.text, scale: t.scale ?? 0 }
                    : { kind: 'int', decimal: t.text },
          })
        case 'let': {
          const arg = go(t.arg)
          return lower(t.body, new Map(scope).set(t.name, arg), at)
        }
        case 'binary': {
          const eq = out({ kind: 'binary', op: binary[t.op], left: go(t.a), right: go(t.b) })
          return t.op === '!==' ? out({ kind: 'unary', op: 'not', arg: eq }) : eq
        }
        case 'settle':
        case 'if': {
          const test = go(t.kind === 'if' ? t.test : t.a)
          const yes = block(),
            no = block(),
            join = block(value(ty(t.sort), at))
          const edge = (b: Draft) => ({ block: b.id, args: [] })
          let left = scope
          if (t.kind === 'if')
            cur.end = {
              kind: 'branch',
              site: at,
              test,
              yes: edge(yes),
              no: edge(no),
              join: join.id,
              split: t.split,
            }
          else {
            async = true
            const input = t.a.sort
            if (typeof input === 'string' || !('promise' in input)) throw Error('Invalid await')
            const payload = value(ty(input.promise), at)
            yes.params.push(payload)
            no.params.push(value(intern({ kind: 'undefined' }), at))
            left = new Map(scope).set(t.name, payload.id)
            const merge = typeof t.sort === 'object' && 'fields' in t.sort && t.sort.settlement
            cur.end = {
              kind: 'await',
              join: merge ? join.id : undefined,
              site: at,
              promise: test,
              normal: edge(yes),
              raised: edge(no),
            }
          }
          cur = yes
          const a = lower(t.yes, left, at)
          cur.end = { kind: 'jump', site: at, to: { block: join.id, args: [a] } }
          cur = no
          const b = go(t.no)
          cur.end = { kind: 'jump', site: at, to: { block: join.id, args: [b] } }
          cur = join
          return join.params[0].id
        }
        case 'call':
          return out({
            kind: 'call',
            call: { callee: { kind: 'direct', fn: Number(t.callee.slice(1)) as Fn }, args: t.args.map(go) },
          })
        case 'record':
        case 'array': {
          const s = t.sort
          const fields = typeof s === 'object' && 'fields' in s ? s.fields : undefined
          return out({
            kind: 'alloc',
            shape: t.kind,
            entries: t.values.map((v, i) => ({ key: fields?.[i][0] ?? String(i), value: go(v) })),
          })
        }
        case 'field': {
          const s = t.a.sort
          if (typeof s === 'string' || !('fields' in s)) throw Error('Invalid field')
          return out({ kind: 'load', place: { kind: 'field', base: go(t.a), key: s.fields[t.i][0] } })
        }
        case 'length':
          return out({ kind: 'unary', op: 'length', arg: go(t.a) })
        case 'read':
          return out({ kind: 'load', place: { kind: 'element', base: go(t.a), index: go(t.index) } })
        case 'trace':
          return out({ kind: 'trace', trace: t.trace })
        case 'region':
          emit({ kind: 'region', ops: t.ops, external: t.external }, intern({ kind: 'undefined' }), at)
          return go(t.body)
        case 'domain':
          return out({ kind: 'domain', inputs: t.inputs.map((i) => scope.get('x' + i)!) })
      }
    }
    if (d?.iteration) {
      const it = d.iteration
      const initial = lower(it.start, env, site)
      const state = value(ty(it.start.sort), site)
      const header = block(...curParams(), state),
        loop = block(),
        exit = block()
      function curParams() {
        return args.map(([, s], i) => value(ty(s), site, params[i]))
      }
      headers.set(id, header.id)
      cur.end = { kind: 'jump', site, to: { block: header.id, args: [...env.values(), initial] } }
      cur = header
      args.forEach(([key], i) => env.set(key, header.params[i].id))
      env.set('state', state.id)
      const test = lower(it.guard, env, site)
      cur.end = {
        kind: 'branch',
        site,
        test,
        yes: { block: loop.id, args: [] },
        no: { block: exit.id, args: [] },
      }
      cur = loop
      const next = lower(it.step, env, site)
      cur.end = {
        kind: 'jump',
        site,
        to: { block: header.id, args: [...header.params.slice(0, -1).map((p) => p.id), next] },
      }
      cur = exit
    }
    const result = lower(body, env, site)
    cur.end = { kind: 'return', site, value: result }
    const blocks = drafts.map((b): Block => ({ ...b, end: b.end! }))
    return { id, binding, params, entry: blocks[0].id, blocks, captures: [], result: ty(body.sort), async }
  }
  const inputs = (d: Definition): Param[] => d.args.map((s, i) => ['x' + i, s])
  for (const d of program)
    functions.push(build(functions.length as Fn, d.key, d.source, inputs(d), d.body, d))
  for (const [i, d] of program.entries()) {
    const owner = i as Fn
    const args = inputs(d)
    function clause(term: Term, source: Span, params: Param[], name: string) {
      const fn = functions.length as Fn
      functions.push(
        build(
          fn,
          name,
          source,
          params,
          term,
          undefined,
          d === main && name === 'ensures' ? fixed : undefined,
        ),
      )
      return { fn, site: locate(source, name) }
    }
    const it = d.iteration
    const state: Param[] = it ? [...args, ['state', it.start.sort]] : []
    contracts.push({
      owner,
      frame: d.pure
        ? 'pure'
        : (d.frame?.map(({ root, field }) => ({ root: functions[owner].params[root], field })) ??
          'unspecified'),
      throws: [],
      requires: d.requires.map((c) => clause(c.term, c.source, args, 'requires')),
      ensures: d.posts.map((c) => clause(c.term, c.source, [...args, ['result', d.body.sort]], 'ensures')),
      initial: d.seed ? clause(d.seed, d.source, [], 'initial').fn : undefined,
      loops: it?.infer
        ? [{ header: headers.get(owner)!, invariants: [] }]
        : it
          ? [
              {
                header: headers.get(owner)!,
                invariants: [clause(it.inv, it.inv.site ?? d.source, state, 'invariant')],
                decreases: clause(it.rank, it.rank.site ?? d.source, state, 'decreases'),
              },
            ]
          : [],
    })
  }
  const root = (program.length - 1) as Fn
  const d = program[root]
  let index = 0,
    addresses = 0
  d.args.forEach((s, i) => {
    const param = functions[root].params[i],
      columns: Column[] = []
    const bound = typeof s === 'object' && 'list' in s ? arrayBound(d, i) : undefined
    function add(
      type: Ty,
      path: Column['path'],
      role: Column['role'],
      allowed?: string[],
      derivedFrom?: number,
    ) {
      columns.push({ root: param, index: index++, path, role, type, allowed, derivedFrom })
    }
    function flatten(s: Sort, path: Column['path']) {
      if (typeof s === 'string') {
        add(
          ty(s),
          path,
          'payload',
          (!path.length
            ? d.allowed?.[i]
            : d.fieldDomains?.find(
                (f) => f.root === i && f.path.length === path.length && f.path.every((v, j) => v === path[j]),
              )?.values) || (s === 'Bool' ? ['0', '1'] : undefined),
        )
        if (types[ty(s)].kind === 'text') add(ty('Number'), path, 'length', undefined, index - 1)
      } else if ('fields' in s) {
        s.fields.forEach(([name, v], j) => {
          if (s.optional?.includes(name)) add(ty('Bool'), [...path, name], 'own', ['0', '1'])
          if (s.nullable && j === 0) add(ty(v), path, 'tag', s.nullable.map(String))
          else if (s.variants && j === 0) {
            add(
              ty(v),
              [...path, name],
              'selector',
              s.variants.map((a) => String(textId(a.label))),
            )
            add(ty('Number'), [...path, name], 'length', undefined, index - 1)
          } else flatten(v, s.nullable ? path : [...path, name])
        })
      } else if ('promise' in s) {
        add(ty('Bool'), path, 'fulfilled', ['0', '1'])
        flatten(s.promise, [...path, '$value'])
      } else {
        if (!bound?.exact)
          add(
            ty('Number'),
            path,
            'length',
            bound ? Array.from({ length: bound.max + 1 }, (_, i) => String(i)) : undefined,
          )
        for (let j = 0; j < (bound?.max ?? 0); j++) flatten(s.list, [...path, j])
      }
    }
    const structural =
      ['Tree', 'Map', 'Set', 'Table', 'A'].includes(String(s)) ||
      (typeof s === 'object' && 'list' in s && s.list === 'A')
    if (!structural) flatten(s, [])
    const heap = !!d.frame && typeof s === 'object' && 'fields' in s
    if (heap)
      add(
        ty('Int'),
        [],
        'address',
        Array.from({ length: ++addresses }, (_, j) => String(j)),
      )
    layouts.push({
      param,
      type: ty(s),
      columns,
      encoding: heap ? 'heap' : structural ? 'structural' : bound ? 'boundedArray' : 'scalar',
      maxLength: bound?.max,
      fixedLength: bound?.exact ? bound.max : undefined,
    })
  })
  return {
    schema: 'ts2lean.core/1',
    evidence: proofs,
    program,
    root,
    types,
    functions,
    contracts,
    origins,
    bindings,
    layouts,
    configDigest,
    dependencies: program.map((d) => ({ file: d.source.file, start: d.source.start, digest: d.sha256 })),
  }
}
