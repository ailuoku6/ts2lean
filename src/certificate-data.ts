import * as ts from 'typescript/unstable/ast'
import { requireModel as need, Failure } from './project.js'
import type { Term } from './certify.js'
import { symbol } from './values.js'
import type { Checker } from 'typescript/unstable/sync'

type Scalar = 'Int' | 'Bool' | 'Number'
export type Sort = Scalar | { fields: [string, Sort][] } | { list: Scalar } | { promise: Scalar }
export const same = (a: Sort, b: Sort) => JSON.stringify(a) === JSON.stringify(b)
export const num = (a: Sort) => a === 'Int' || a === 'Number'
export function typeOf(s: Sort): string {
  if (typeof s === 'string') return s === 'Number' ? 'Int' : s
  if ('list' in s) return '(List ' + typeOf(s.list) + ')'
  if ('promise' in s) return '(Option ' + typeOf(s.promise) + ')'
  return (
    '(' +
    s.fields
      .map(([, a]) => typeOf(a))
      .concat('Unit')
      .join(' × ') +
    ')'
  )
}
export function witness(s: Sort, i: number): string {
  if (typeof s === 'string') return s === 'Bool' ? String(!!i) : String(i)
  if ('list' in s) return '[]'
  if ('promise' in s) return 'none'
  return (
    '(' +
    s.fields
      .map(([, v]) => witness(v, i))
      .concat('()')
      .join(',') +
    ')'
  )
}
export const project = (i: number) => '.2'.repeat(i) + '.1'
export const range = (a: string) => '(-9007199254740991 ≤ ' + a + ' ∧ ' + a + ' ≤ 9007199254740991)'
export function domain(s: Sort, x: string): string[] {
  if (s === 'Number') return [range(x)]
  if (typeof s === 'string') return []
  if ('list' in s)
    return [
      x + '.length ≤ 4294967295',
      ...(s.list === 'Number' ? ['(' + x + '.all (fun v => decide ' + range('v') + ')) = true'] : []),
    ]
  if ('promise' in s) return s.promise === 'Number' ? [range('(' + x + '.getD 0)')] : []
  return s.fields.flatMap(([, a], i) => domain(a, x + project(i)))
}
export function parseSort(n: ts.TypeNode, c: Checker, depth = 0): Sort {
  need(depth < 6, n, 'Nested or recursive type exceeds certificate depth')
  if (n.kind === ts.SyntaxKind.NumberKeyword) return 'Number'
  if (n.kind === ts.SyntaxKind.BigIntKeyword) return 'Int'
  if (n.kind === ts.SyntaxKind.BooleanKeyword) return 'Bool'
  const go = (t: ts.TypeNode) => parseSort(t, c, depth + 1)
  if (ts.isParenthesizedTypeNode(n)) return go(n.type)
  if (ts.isTypeOperatorNode(n) && n.operator === ts.SyntaxKind.ReadonlyKeyword) return go(n.type)
  if (ts.isTypeReferenceNode(n)) {
    const decl = symbol(c, n.typeName)
      ?.declarations?.map((d) => d.resolve())
      .find((d) => d && ts.isTypeAliasDeclaration(d))
    if (decl && ts.isTypeAliasDeclaration(decl) && n.typeName.getText() !== 'Readonly') {
      need(!decl.typeParameters && !n.typeArguments, n, 'Use a concrete data alias')
      return go(decl.type)
    }
    const name = n.typeName.getText()
    if (['Promise', 'Array', 'ReadonlyArray', 'Readonly'].includes(name) && n.typeArguments?.length === 1) {
      const refs = symbol(c, n.typeName)?.declarations
      need(
        refs?.length &&
          refs.every((r) => /\/lib\.[\w.]+\.d\.ts$/.test(r.resolve()?.getSourceFile().fileName ?? '')),
        n,
        'Expected a standard library binding',
      )
      const t = go(n.typeArguments[0])
      if (name === 'Readonly') return t
      need(typeof t === 'string', n, 'Use scalar elements')
      return name === 'Promise' ? { promise: t } : { list: t }
    }
  }
  if (ts.isArrayTypeNode(n)) {
    const t = go(n.elementType)
    need(typeof t === 'string', n, 'Use scalar elements')
    return { list: t }
  }
  if (ts.isTypeLiteralNode(n) || ts.isTupleTypeNode(n)) {
    const fields: [string, Sort][] = []
    if (ts.isTupleTypeNode(n)) {
      n.elements.forEach((e, i) => fields.push([String(i), go(e)]))
    } else
      for (const p of n.members) {
        need(
          ts.isPropertySignatureDeclaration(p) &&
            ts.isIdentifier(p.name) &&
            !(p.postfixToken?.kind === ts.SyntaxKind.QuestionToken) &&
            p.type,
          n,
          'Expected required data fields',
        )
        fields.push([p.name.text, go(p.type)])
      }
    need(
      fields.length && fields.length <= 32 && new Set(fields.map(([k]) => k)).size === fields.length,
      n,
      'Expected 1..32 unique fields',
    )
    return { fields }
  }
  throw new Failure(n, 'UNSUPPORTED_TYPE', 'Use data records, arrays, tuples or scalar types')
}
export function data(n: ts.Expression, go: (n: ts.Expression) => Term): Term | undefined {
  if (ts.isObjectLiteralExpression(n)) {
    const fields: [string, Sort][] = [],
      values: Term[] = []
    for (const p of n.properties) {
      need(
        (ts.isPropertyAssignment(p) || ts.isShorthandPropertyAssignment(p)) &&
          ts.isIdentifier(p.name) &&
          p.name.text !== '__proto__',
        p,
        'Expected a plain data field',
      )
      const t = go(ts.isPropertyAssignment(p) ? p.initializer : p.name)
      fields.push([p.name.text, t.sort])
      values.push(t)
    }
    need(
      fields.length && fields.length <= 32 && new Set(fields.map(([k]) => k)).size === fields.length,
      n,
      'Invalid record shape',
    )
    return { kind: 'record', sort: { fields }, values }
  }
  if (ts.isArrayLiteralExpression(n)) {
    const values = n.elements.map(go),
      list = values[0]?.sort
    need(
      values.length &&
        values.length <= 128 &&
        typeof list === 'string' &&
        values.every((v) => v.sort === list),
      n,
      'Expected nonempty homogeneous scalar array',
    )
    return { kind: 'array', sort: { list }, values }
  }
  if (ts.isElementAccessExpression(n) || ts.isPropertyAccessExpression(n)) {
    const a = go(n.expression),
      s = a.sort
    need(typeof s !== 'string' && !(n.flags & ts.NodeFlags.OptionalChain), n, 'Expected direct data read')
    if ('list' in s) {
      if (ts.isPropertyAccessExpression(n)) {
        need(n.name.text === 'length', n, 'Only .length on lists')
        return { kind: 'length', sort: 'Number', a }
      }
      const index = go(n.argumentExpression)
      need(index.sort === 'Number', n, 'Expected safe integer index')
      return { kind: 'read', a, index, sort: s.list }
    }
    need('fields' in s, n, 'Cannot read an unsettled value')
    const key = ts.isPropertyAccessExpression(n)
      ? n.name.text
      : ts.isNumericLiteral(n.argumentExpression)
        ? n.argumentExpression.text
        : undefined
    const i = s.fields.findIndex(([k]) => k === key)
    need(i >= 0, n, 'Unknown field or dynamic tuple index')
    return { kind: 'field', a, i, sort: s.fields[i][1] }
  }
}
