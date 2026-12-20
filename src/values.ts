import type { Checker, Type } from 'typescript/unstable/sync'
import type { IR, Value, Scalar, ScalarKind, Variable, FunctionNode } from './types.js'
import * as ts from 'typescript/unstable/ast'
import { TypeFlags as T, SymbolFlags } from 'typescript/unstable/sync'
import { requireModel as need } from './project.js'
import { int, zero, eq, neg, and, or, ite, safe } from './logic.js'

export const scalar = (kind: ScalarKind, x: IR): Scalar => ({ kind, x, tag: zero })
export const bool = (x: IR): Scalar => scalar('boolean', x)
export const absent = (code: number): Extract<Value, { kind: 'absent' }> => ({
  kind: 'absent',
  tag: int(code),
})
export const present = (v: Value): IR => eq(v.tag ?? int(0), zero)
export const numeric = (v: Value): v is Scalar & { kind: 'number' | 'bigint' } =>
  v.kind === 'number' || v.kind === 'bigint'
export function merge(test: IR, a: Value, b: Value, n: ts.Node): Value {
  need(a.kind !== 'closure' && b.kind !== 'closure', n, 'Conditional closures are not modeled')
  const tag = ite(test, a.tag ?? zero, b.tag ?? zero)
  if (a.kind === 'absent') return { ...b, tag }
  if (b.kind === 'absent') return { ...a, tag }
  need(a.kind === b.kind && a.x && b.x, n, 'Conditional results must be scalar values of one type')
  return { kind: a.kind, x: ite(test, a.x, b.x), tag }
}
export function truth(v: Value, n: ts.Node): IR {
  if (v.kind === 'absent') return ['false'] as IR
  if (v.kind === 'record') return present(v)
  need(v.x, n, 'Expected a boolean or numeric test')
  return and(present(v), v.kind === 'boolean' ? v.x : neg(eq(v.x, zero)))
}
export function symbol(checker: Checker, n: ts.Node) {
  const s = checker.getSymbolAtLocation(n)
  return s && s.flags & SymbolFlags.Alias ? checker.getAliasedSymbol(s) : s
}
export function parameters(fn: FunctionNode): string[] {
  need(
    fn.body &&
      !fn.typeParameters?.length &&
      !(ts.isFunctionDeclaration(fn) && fn.asteriskToken) &&
      !fn.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword),
    fn,
    'Expected a synchronous non-generic implementation',
  )
  for (const p of fn.parameters)
    need(
      ts.isIdentifier(p.name) &&
        !p.initializer &&
        !p.questionToken &&
        !p.dotDotDotToken &&
        p.name.text !== 'this',
      p,
      'Only required named parameters',
      'UNSUPPORTED_PARAMETER',
    )
  return fn.parameters.map((p) => (p.name as ts.Identifier).text)
}

export function inputs(fn: ts.FunctionDeclaration, checker: Checker) {
  const vars: Variable[] = [],
    domains: IR[] = []
  function variable(name: string, kind: string, values?: number[]): IR {
    need(vars.length < 32, fn, 'Too many symbolic inputs')
    const x: IR = ['var', vars.length]
    vars.push({ name, kind, values })
    if (values) domains.push(values.map((v) => eq(x, int(v))).reduce(or))
    if (kind === 'number') domains.push(safe(x))
    return x
  }
  function input(t: Type | undefined, name: string, n: ts.Node, depth = 0): Value {
    need(t && depth <= 3, n, 'Unsupported or recursive input type', 'UNSUPPORTED_TYPE')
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
    need(actual.length === 1, n, 'Only nullish unions of one data type are supported', 'UNSUPPORTED_TYPE')
    const a = actual[0]
    if (a.flags & T.Object) {
      const props = checker.getPropertiesOfType(a)
      need(
        props.length > 0 && props.length <= 16,
        n,
        'Expected a small plain data record',
        'UNSUPPORTED_TYPE',
      )
      const fields = new Map<string, Value>()
      for (const prop of props) {
        const d = prop.valueDeclaration?.resolve()
        need(
          d && ts.isPropertySignatureDeclaration(d),
          n,
          'Only data fields in interfaces and type literals',
          'UNSUPPORTED_TYPE',
        )
        fields.set(prop.name, input(checker.getTypeOfSymbol(prop), name + '.' + prop.name, n, depth + 1))
      }
      return { kind: 'record', tag, fields }
    }
    const model =
      a.flags & T.Number ? 'number' : a.flags & T.BigInt ? 'bigint' : a.flags & T.Boolean ? 'boolean' : null
    need(model, n, 'Unsupported input ' + checker.typeToString(t), 'UNSUPPORTED_TYPE')
    if (model === 'boolean') return { ...bool(eq(variable(name, model, [0, 1]), int(1))), tag }
    return { kind: model, x: variable(name, model), tag }
  }
  const names = parameters(fn)
  const env = new Map(
    names.map((name, i) => [
      name,
      input(checker.getTypeAtLocation(fn.parameters[i]), name, fn.parameters[i]),
    ]),
  )
  need(new Set(vars.map((v) => v.name)).size === vars.length, fn, 'Ambiguous input projection')
  return { vars, env, domain: and(...domains) }
}
