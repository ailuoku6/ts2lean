import type { Checker, Type } from 'typescript/unstable/sync'
import type { IR, Value, Scalar, ScalarKind, Variable, FunctionNode } from './types.js'
import * as ts from 'typescript/unstable/ast'
import { TypeFlags as T, SymbolFlags } from 'typescript/unstable/sync'
import { requireModel as need } from './project.js'
import { int, zero, eq, neg, and, or, ite, safe } from './logic.js'

// Bijective base 65536, with the empty string represented by zero.
export function textId(value: string) {
  let id = 0n
  for (let i = 0; i < value.length; i++) id = id * 65536n + BigInt(value.charCodeAt(i) + 1)
  return id
}
export function literalId(value: string, node: ts.Node) {
  // TS7 may normalize isolated surrogates in type metadata to replacement characters.
  need(!/[\ud800-\udfff]/u.test(value) && !value.includes('\uFFFD'), node, 'Ambiguous UTF-16 literal')
  need(value.length <= 256, node, 'String literal exceeds encoding budget', 'EXPANSION_LIMIT')
  return textId(value)
}
export function sizeOf(a: Extract<Value, { kind: 'array' }>): IR {
  return a.size ?? int(a.items.length)
}
export const scalar = (kind: ScalarKind, x: IR): Scalar => ({ kind, x, tag: zero })
export const bool = (x: IR): Scalar => scalar('boolean', x)
export const absent = (code: number): Extract<Value, { kind: 'absent' }> => ({
  kind: 'absent',
  tag: int(code),
})
export const present = (v: Value): IR => eq(v.tag ?? int(0), zero)
export const numeric = (v: Value): v is Scalar & { kind: 'number' | 'bigint' } =>
  v.kind === 'number' || v.kind === 'bigint'
export function sameScalar(a: Value, b: Value, n: ts.Node): IR {
  if (a.kind === 'record' && b.kind === 'record' && a.address && b.address) {
    return and(eq(a.tag, b.tag), or(neg(present(a)), eq(a.address, b.address)))
  }
  if (a.kind === 'absent' || b.kind === 'absent') return eq(a.tag ?? zero, b.tag ?? zero)
  need(a.kind === b.kind && a.x && b.x, n, 'Strict equality requires like scalar types')
  const [l, r] = align(a, b)
  return and(
    eq(a.tag, b.tag),
    or(neg(present(a)), and(eq(l, r), a.size && b.size ? eq(a.size, b.size) : ['true'])),
  )
}
export function merge(test: IR, a: Value, b: Value, n: ts.Node): Value {
  need(a.kind !== 'closure' && b.kind !== 'closure', n, 'Conditional closures are not modeled')
  const tag = ite(test, a.tag ?? zero, b.tag ?? zero)
  need(
    a.kind !== 'promise' && b.kind !== 'promise' && a.kind !== 'handle' && b.kind !== 'handle',
    n,
    'Conditional handles or promises are not modeled',
  )
  if (a.kind === 'absent') return { ...b, tag }
  if (b.kind === 'absent') return { ...a, tag }
  if (a.kind === 'record' && b.kind === 'record') {
    need(
      !a.methods && !b.methods && !a.fresh && !b.fresh && !a.writableInput && !b.writableInput,
      n,
      'Conditional references to fresh records require identity tracking',
    )
    need(
      a.fields.size === b.fields.size && [...a.fields.keys()].every((k) => b.fields.has(k)),
      n,
      'Conditional records must have the same fields',
    )
    return {
      kind: 'record',
      tag,
      sparse: a.sparse || b.sparse,
      partial: a.partial || b.partial,
      target: ite(test, a.target ?? ['false'], b.target ?? ['false']),
      fields: new Map([...a.fields].map(([k, v]) => [k, merge(test, v, b.fields.get(k)!, n)])),
    }
  }
  if (a.kind === 'array' && b.kind === 'array') {
    need(
      !a.opaque && !b.opaque && a.items.length === b.items.length,
      n,
      'Conditional arrays must have the same length',
    )
    return {
      kind: 'array',
      tag,
      size: ite(test, sizeOf(a), sizeOf(b)),
      items: a.items.map((v, i) => merge(test, v, b.items[i], n)),
    }
  }
  need(a.kind === b.kind && a.x && b.x, n, 'Conditional results must be scalar values of one type')
  const [left, right, scale] = align(a, b)
  return {
    kind: a.kind,
    x: ite(test, left, right),
    tag,
    scale,
    size: a.size && b.size ? ite(test, a.size, b.size) : undefined,
  }
}
export function align(a: Scalar, b: Scalar): [IR, IR, number] {
  const scale = Math.max(a.scale ?? 0, b.scale ?? 0)
  const adjust = (v: Scalar): IR =>
    (v.scale ?? 0) === scale ? v.x : ['*', v.x, int(1n << BigInt(scale - (v.scale ?? 0)))]
  return [adjust(a), adjust(b), scale]
}
export function truth(v: Value, n: ts.Node): IR {
  if (v.kind === 'absent') return ['false'] as IR
  if (v.kind === 'record' || v.kind === 'array') return present(v)
  need(v.x, n, 'Expected a boolean or numeric test')
  return and(present(v), v.kind === 'boolean' ? v.x : neg(eq(v.x, zero)))
}
export function symbol(checker: Checker, n: ts.Node) {
  const s = checker.getSymbolAtLocation(n)
  return s && s.flags & SymbolFlags.Alias ? checker.getAliasedSymbol(s) : s
}
export function parameters(fn: FunctionNode, allowAsync = false, allowGeneric = false): string[] {
  need(
    fn.body &&
      (allowGeneric || !fn.typeParameters?.length) &&
      !('asteriskToken' in fn && fn.asteriskToken) &&
      (allowAsync || !fn.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)),
    fn,
    'Expected a synchronous non-generic implementation',
  )
  for (const p of fn.parameters)
    need(
      ts.isIdentifier(p.name) &&
        !p.initializer &&
        (!p.questionToken || allowAsync) &&
        !p.dotDotDotToken &&
        p.name.text !== 'this',
      p,
      'Use plain named parameters without defaults or rest',
      'UNSUPPORTED_PARAMETER',
    )
  return fn.parameters.map((p) => (p.name as ts.Identifier).text)
}

export function inputs(
  fn: ts.FunctionDeclaration,
  checker: Checker,
  lengths: Map<string, number>,
  bounds: Set<string>,
  inputLimit = 32,
) {
  const vars: Variable[] = [],
    domains: IR[] = []
  function variable(name: string, kind: string, values?: number[]): IR {
    need(vars.length < inputLimit, fn, 'Too many symbolic inputs')
    const x: IR = ['var', vars.length]
    vars.push({ name, kind, values })
    if (values) domains.push(values.map((v) => eq(x, int(v))).reduce(or))
    if (kind === 'number') domains.push(safe(x))
    return x
  }
  let nodes = 0
  function input(t: Type | undefined, name: string, n: ts.Node, depth = 0): Value {
    need(t && depth <= 3 && ++nodes <= 256, n, 'Unsupported or recursive input type', 'UNSUPPORTED_TYPE')
    const parts = t.isUnionType() ? t.getTypes() : [t]
    const nullable = parts.filter((p) => p.flags & T.Nullable)
    const actual = parts.filter((p) => !(p.flags & T.Nullable))
    const codes: number[] = nullable.map((p) => (p.flags & T.Null ? 1 : 2))
    if (actual.length) codes.unshift(0)
    const tag =
      codes.length === 1 ? (codes[0] === 0 ? zero : int(codes[0])) : variable(name + '$tag', 'tag', codes)
    if (!actual.length) return { kind: 'absent', tag }
    if (actual.every((p) => p.flags & T.BooleanLiteral) && actual.length === 2)
      return { ...bool(eq(variable(name, 'boolean', [0, 1]), int(1))), tag }
    if (actual.every((p) => p.isStringLiteralType() || p.flags & T.String)) {
      const x = variable(name, 'string')
      if (actual.every((p) => p.isStringLiteralType())) {
        const codes = actual.map((p) => literalId(p.value, n))
        domains.push(codes.map((c) => eq(x, int(c))).reduce(or))
        vars.at(-1)!.literals = codes.map(String)
        let size = int(actual[0].value.length)
        for (const [i, p] of actual.entries()) size = ite(eq(x, int(codes[i])), int(p.value.length), size)
        return { kind: 'string', x, tag, size }
      }
      // Length is a conservative abstraction. Only concrete ID/length pairs
      // are eligible for existence proofs or reported witnesses (see search).
      const size = variable(name + '.length', 'utf16Length')
      domains.push(
        or(
          and(eq(x, zero), eq(size, zero)),
          and(['>', x, zero], ['>', size, zero], ['<=', size, int(Number.MAX_SAFE_INTEGER)]),
        ),
      )
      return { kind: 'string', x, tag, size }
    }
    if (actual.every((p) => p.isNumberLiteralType() && Number.isSafeInteger(p.value))) {
      const values = actual.map((p) => (p.isNumberLiteralType() ? p.value : 0))
      return { kind: 'number', x: variable(name, 'number', values), tag }
    }
    if (actual.length === 1 && actual[0].isBooleanLiteralType())
      return { ...bool(eq(variable(name, 'boolean', [actual[0].value ? 1 : 0]), int(1))), tag }
    if (actual.length > 1 && actual.every((p) => p.flags & T.Object)) {
      const choice = variable(
        name + '$variant',
        'variant',
        actual.map((_, i) => i),
      )
      const options = actual.map((p, i) => input(p, name + '#' + i, n, depth + 1))
      const keys = new Set<string>()
      for (const item of options) {
        need(item.kind === 'record', n, 'Expected a union of plain records')
        for (const k of item.fields.keys()) keys.add(k)
      }
      for (const item of options)
        if (item.kind === 'record')
          for (const k of keys) if (!item.fields.has(k)) item.fields.set(k, absent(2))
      const v = options.reduceRight((rest, item, i) => merge(eq(choice, int(i)), item, rest, n))
      need(v.kind === 'record', n, 'Expected records')
      return { ...v, tag, sparse: true }
    }
    need(actual.length === 1, n, 'Only nullish unions of one data type are supported', 'UNSUPPORTED_TYPE')
    const a = actual[0]
    if (a.flags & T.Object) {
      if (
        a.isTypeReference() &&
        ts.isParameterDeclaration(n) &&
        depth === 0 &&
        n.type &&
        ts.isTypeReferenceNode(n.type) &&
        ts.isIdentifier(n.type.typeName) &&
        n.type.typeName.text === 'Promise'
      ) {
        const decls = symbol(checker, n.type.typeName)?.declarations
        need(
          tag === zero && decls?.length && decls.every((d) => /\/lib\.[^/]+\.d\.ts$/.test(d.path)),
          n,
          'Only native Promise inputs',
        )
        const args = checker.getTypeArguments(a)
        need(args.length === 1, n, 'Expected a Promise payload')
        const ok = eq(variable(name + '$fulfilled', 'boolean', [0, 1]), int(1))
        const payload = args[0].flags & T.Void ? absent(2) : input(args[0], name + '$value', n, depth + 1)
        return { kind: 'promise', ok, payload, tag }
      }
      if (a.isTypeReference() && (checker.isArrayType(a) || checker.isTupleType(a))) {
        const types = checker.getTypeArguments(a)
        const tuple = checker.isTupleType(a),
          length = lengths.get(name)
        if (tuple) {
          const target = a.getTarget()
          need(
            target.isTupleType() && target.elementFlags.every((f) => f === 1),
            n,
            'Only required tuple slots are modeled',
            'UNSUPPORTED_TYPE',
          )
        } else {
          if (length === undefined) {
            // A nonempty length must have an inhabited element type. Check
            // the element model without adding a phantom slot to the input.
            const oldVars = vars.length,
              oldDomains = domains.length
            input(types[0], name + '[0]', n, depth + 1)
            vars.length = oldVars
            domains.length = oldDomains
            const size = variable(name + '.length', 'length')
            domains.push(and(['>=', size, zero], ['<=', size, int(4294967295)]))
            return { kind: 'array', tag, size, items: [], opaque: true }
          }
          need(
            types.length === 1 && tag === zero,
            n,
            'Non-null arrays require a leading @requires ' + name + '.length === N or <= N',
            'UNSUPPORTED_TYPE',
          )
        }
        const size = tuple ? types.length : length!
        need(size <= inputLimit, n, 'At most ' + inputLimit + ' array elements')
        return {
          kind: 'array',
          size:
            !tuple && bounds.has(name)
              ? variable(
                  name + '.length',
                  'length',
                  Array.from({ length: size + 1 }, (_, i) => i),
                )
              : undefined,
          tag,
          items: Array.from({ length: size }, (_, i) =>
            input(types[tuple ? i : 0], name + '[' + i + ']', n, depth + 1),
          ),
        }
      }
      const props = checker.getPropertiesOfType(a)
      need(
        props.length > 0 && props.length <= 16,
        n,
        'Expected a small plain data record',
        'UNSUPPORTED_TYPE',
      )
      const fields = new Map<string, Value>()
      const sparse = props.some((p) => p.flags & SymbolFlags.Optional)
      for (const prop of props) {
        const d = prop.valueDeclaration?.resolve()
        need(
          d && ts.isPropertySignatureDeclaration(d),
          n,
          'Only data fields in interfaces and type literals',
          'UNSUPPORTED_TYPE',
        )
        const field = input(checker.getTypeOfSymbol(prop), name + '.' + prop.name, n, depth + 1)
        if (prop.flags & SymbolFlags.Optional) {
          const own = variable(name + '.' + prop.name + '$own', 'boolean', [0, 1])
          field.tag = ite(eq(own, int(1)), field.tag ?? zero, int(2))
        }
        fields.set(prop.name, field)
      }
      return { kind: 'record', tag, fields, sparse }
    }
    const model =
      a.flags & T.Number ? 'number' : a.flags & T.BigInt ? 'bigint' : a.flags & T.Boolean ? 'boolean' : null
    need(model, n, 'Unsupported input ' + checker.typeToString(t), 'UNSUPPORTED_TYPE')
    if (model === 'boolean') return { ...bool(eq(variable(name, model, [0, 1]), int(1))), tag }
    return { kind: model, x: variable(name, model), tag }
  }
  const names = parameters(fn, true)
  const env = new Map(
    names.map((name, i) => [
      name,
      input(checker.getTypeAtLocation(fn.parameters[i]), name, fn.parameters[i]),
    ]),
  )
  need(new Set(vars.map((v) => v.name)).size === vars.length, fn, 'Ambiguous input projection')

  return { vars, env, domain: and(...domains) }
}
