import { same } from '../core/program.js'
import { textId, validText } from '../core/text.js'
import * as ts from 'typescript/unstable/ast'
import { requireModel as need, Failure } from '../project.js'
import type { Term, Sort } from '../core/program.js'
import { standard } from './builtins.js'
import { symbol } from './bind.js'
import type { Checker } from 'typescript/unstable/sync'

// Restricted input domains belong to the root layout. Widening a helper
// parameter would lose its call-site constraint, so reject that case.
export function structuralInput(
  n: ts.TypeNode,
  c: Checker,
  generic?: ts.TypeParameterDeclaration,
): Sort | undefined {
  if (ts.isTypeOperatorNode(n) && n.operator === ts.SyntaxKind.ReadonlyKeyword)
    return structuralInput(n.type, c, generic)
  if (ts.isArrayTypeNode(n) && generic && structuralInput(n.elementType, c, generic) === 'A')
    return { list: 'A' }
  if (!ts.isTypeReferenceNode(n) || !ts.isIdentifier(n.typeName)) return
  if (generic && symbol(c, n.typeName)?.declarations?.some((r) => r.resolve() === generic)) return 'A'
  if (!standard(c, n.typeName)) return
  const name = n.typeName.text
  const args = n.typeArguments ?? []
  if (
    ['Array', 'ReadonlyArray'].includes(name) &&
    args.length === 1 &&
    generic &&
    structuralInput(args[0], c, generic) === 'A'
  )
    return { list: 'A' }
  if (
    args.length === 1 &&
    args[0].kind === ts.SyntaxKind.BigIntKeyword &&
    ['Set', 'ReadonlySet'].includes(name)
  )
    return 'Set'
  if (args.length === 2 && args[1].kind === ts.SyntaxKind.BigIntKeyword) {
    if (args[0].kind === ts.SyntaxKind.BigIntKeyword && ['Map', 'ReadonlyMap'].includes(name)) return 'Map'
    if (args[0].kind === ts.SyntaxKind.StringKeyword && name === 'Record') return 'Table'
  }
}
export function finiteInput(
  n: ts.TypeNode,
  c: Checker,
  depth = 0,
): { sort: Sort; values: string[] } | undefined {
  if (depth > 6) return
  if (ts.isTypeReferenceNode(n)) {
    const decl = symbol(c, n.typeName)?.declarations?.[0]?.resolve()
    if (decl && ts.isTypeAliasDeclaration(decl) && !decl.typeParameters)
      return finiteInput(decl.type, c, depth + 1)
  }
  const tags = [0]
  const parts = ts.isUnionTypeNode(n)
    ? n.types.filter((t) => {
        if (t.kind === ts.SyntaxKind.UndefinedKeyword) tags.push(2)
        else if (ts.isLiteralTypeNode(t) && t.literal.kind === ts.SyntaxKind.NullKeyword) tags.push(1)
        else return true
        return false
      })
    : [n]
  let sort: Sort | undefined
  const set = new Set<string>()
  for (const part of parts) {
    if (!ts.isLiteralTypeNode(part)) return
    const x = part.literal
    let type: Sort, value: string
    if (ts.isStringLiteral(x) && validText(x.text)) {
      type = 'Text'
      value = String(textId(x.text))
    } else if (
      ts.isPrefixUnaryExpression(x) &&
      x.operator === ts.SyntaxKind.MinusToken &&
      ts.isNumericLiteral(x.operand) &&
      Number.isSafeInteger(Number(x.operand.text))
    ) {
      type = 'Number'
      value = String(-Number(x.operand.text))
    } else if (ts.isNumericLiteral(x) && Number.isSafeInteger(Number(x.text))) {
      type = 'Number'
      value = String(Number(x.text))
    } else if (ts.isBigIntLiteral(x)) {
      type = 'Int'
      value = String(BigInt(x.text.slice(0, -1)))
    } else if (x.kind === ts.SyntaxKind.TrueKeyword || x.kind === ts.SyntaxKind.FalseKeyword) {
      type = 'Bool'
      value = x.kind === ts.SyntaxKind.TrueKeyword ? '1' : '0'
    } else return
    if (sort && type !== sort) return
    sort = type
    set.add(value)
  }
  if (sort && set.size <= 128)
    return {
      sort:
        tags.length === 1
          ? sort
          : {
              fields: [
                ['tag', 'Int'],
                ['payload', sort],
              ],
              nullable: [...new Set(tags)].sort(),
            },
      values: [...set],
    }
}
// The discriminant is the first column. Only the fields in the selected
// arm are observable. A read of a partial field must prove its guard.
export function taggedInput(n: ts.TypeNode, c: Checker, depth = 0): Sort | undefined {
  if (depth > 5) return
  if (ts.isTypeReferenceNode(n) && !n.typeArguments) {
    const decl = symbol(c, n.typeName)?.declarations?.[0]?.resolve()
    if (decl && ts.isTypeAliasDeclaration(decl) && !decl.typeParameters)
      return taggedInput(decl.type, c, depth + 1)
  }
  if (
    !ts.isUnionTypeNode(n) ||
    n.types.length < 2 ||
    n.types.length > 32 ||
    !n.types.every(ts.isTypeLiteralNode)
  )
    return
  const fields = new Map<string, Sort>()
  const optional = new Set<string>()
  const variants: { label: string; fields: string[] }[] = []
  let tag: string | undefined
  for (const arm of n.types) {
    let label: string | undefined
    const names: string[] = []
    for (const p of arm.members) {
      if (!ts.isPropertySignatureDeclaration(p) || !p.type || !ts.isIdentifier(p.name)) return
      const key = p.name.text
      if (ts.isLiteralTypeNode(p.type) && ts.isStringLiteral(p.type.literal)) {
        if (
          p.postfixToken ||
          label !== undefined ||
          (tag !== undefined && tag !== key) ||
          !validText(p.type.literal.text)
        )
          return
        tag = key
        label = p.type.literal.text
      } else {
        const opt = p.postfixToken?.kind === ts.SyntaxKind.QuestionToken
        const raw = parseSort(p.type, c)
        const type = opt ? withUndefined(raw, p) : raw
        if (
          typeof type !== 'string' &&
          !('fields' in type && type.nullable && typeof type.fields[1][1] === 'string')
        )
          return
        if (
          (fields.has(key) && (optional.has(key) !== opt || !same(fields.get(key)!, type))) ||
          names.includes(key)
        )
          return
        if (opt) optional.add(key)
        fields.set(key, type)
        names.push(key)
      }
    }
    if (label === undefined || variants.some((a) => a.label === label)) return
    variants.push({ label, fields: names })
  }
  if (tag && !fields.has(tag) && fields.size < 32)
    return {
      fields: [[tag, 'Text'], ...fields],
      variants,
      ...(optional.size ? { optional: [...optional] } : {}),
    }
}
type DomainSink = (path: string[], values: string[]) => void
export function parseSort(n: ts.TypeNode, c: Checker, depth = 0, domain?: DomainSink): Sort {
  need(depth < 6, n, 'Nested or recursive type exceeds certificate depth')
  if (n.kind === ts.SyntaxKind.StringKeyword) return 'Text'
  if (n.kind === ts.SyntaxKind.NumberKeyword) return 'Number'
  if (n.kind === ts.SyntaxKind.BigIntKeyword) return 'Int'
  if (n.kind === ts.SyntaxKind.BooleanKeyword) return 'Bool'
  const go = (t: ts.TypeNode) => parseSort(t, c, depth + 1, domain)
  function member(name: string, t: ts.TypeNode) {
    if (!domain) return go(t)
    const finite = finiteInput(t, c)
    if (finite) {
      domain([name], finite.values)
      return finite.sort
    }
    return parseSort(t, c, depth + 1, (path, values) => domain!([name, ...path], values))
  }
  if (ts.isUnionTypeNode(n)) {
    const tags: number[] = [0]
    const payload: Sort[] = []
    for (const t of n.types) {
      if (t.kind === ts.SyntaxKind.UndefinedKeyword) tags.push(2)
      else if (ts.isLiteralTypeNode(t) && t.literal.kind === ts.SyntaxKind.NullKeyword) tags.push(1)
      else payload.push(go(t))
    }
    need(
      tags.length > 1 &&
        new Set(tags).size === tags.length &&
        payload.length === 1 &&
        (typeof payload[0] === 'string' || ('fields' in payload[0] && !payload[0].nullable)),
      n,
      'Expected a nullable scalar or record',
      'UNSUPPORTED_TYPE',
    )
    return {
      fields: [
        ['tag', 'Int'],
        ['payload', payload[0]],
      ],
      nullable: tags.sort(),
    }
  }
  if (ts.isParenthesizedTypeNode(n)) return go(n.type)
  if (ts.isTypeOperatorNode(n) && n.operator === ts.SyntaxKind.ReadonlyKeyword) return go(n.type)
  if (ts.isTypeReferenceNode(n)) {
    const declarations = symbol(c, n.typeName)?.declarations?.map((d) => d.resolve())
    const single = declarations?.length === 1 ? declarations[0] : undefined
    if (
      single &&
      ts.isInterfaceDeclaration(single) &&
      !single.typeParameters &&
      !single.heritageClauses?.length &&
      !n.typeArguments &&
      !single.getSourceFile().isDeclarationFile
    )
      return recordSort(single.members, n)
    const decl = declarations?.find((d) => d && ts.isTypeAliasDeclaration(d))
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
    const t = parseSort(n.elementType, c, depth + 1)
    need(
      typeof t === 'string' ||
        ('fields' in t &&
          !t.tuple &&
          !t.optional &&
          !t.nullable &&
          t.fields.every(([, s]) => typeof s === 'string')),
      n,
      'Expected scalar or flat record elements',
    )
    return { list: t }
  }
  if (ts.isTypeLiteralNode(n) || ts.isTupleTypeNode(n))
    return recordSort(ts.isTupleTypeNode(n) ? [] : n.members, n)
  function recordSort(members: readonly ts.TypeElement[], n: ts.TypeNode): Sort {
    const fields: [string, Sort][] = []
    const optional: string[] = []
    if (ts.isTupleTypeNode(n)) {
      n.elements.forEach((e, i) => fields.push([String(i), member(String(i), e)]))
    } else
      for (const p of members) {
        need(
          ts.isPropertySignatureDeclaration(p) && ts.isIdentifier(p.name) && p.type,
          n,
          'Expected required data fields',
        )
        const field = member(p.name.text, p.type)
        const opt = p.postfixToken?.kind === ts.SyntaxKind.QuestionToken
        if (opt) optional.push(p.name.text)
        fields.push([p.name.text, opt ? withUndefined(field, n) : field])
      }
    need(
      fields.length && fields.length <= 32 && new Set(fields.map(([k]) => k)).size === fields.length,
      n,
      'Expected 1..32 unique fields',
    )
    return {
      fields,
      ...(optional.length ? { optional } : {}),
      ...(ts.isTupleTypeNode(n) ? { tuple: true } : {}),
    }
  }
  throw new Failure(n, 'UNSUPPORTED_TYPE', 'Use data records, arrays, tuples or scalar types')
}
export function withUndefined(s: Sort, n: ts.Node): Sort {
  need(typeof s === 'string' || 'fields' in s, n, 'Expected nullable data')
  if (typeof s === 'object' && s.nullable) return { ...s, nullable: [...new Set([...s.nullable, 2])] }
  return {
    fields: [
      ['tag', 'Int'],
      ['payload', s],
    ],
    nullable: [0, 2],
  }
}

export function absent(tag: 1 | 2, payload: Sort, n: ts.Node): Term {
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
    values: [{ kind: 'literal', text: String(tag), sort: 'Int' }, inert(payload, n)],
  }
}
export function absentTag(t: Term) {
  if (t.kind !== 'record' || typeof t.sort !== 'object' || !('fields' in t.sort) || !t.sort.nullable) return
  const tag = t.values[0]
  if (tag.kind === 'literal' && (tag.text === '1' || tag.text === '2')) return tag.text === '1' ? 1 : 2
}
// Conditional returns have a common representation even when one arm
// produces a missing value. Preserve evaluation of the selected arm.
export function nullableArms(a: Term, b: Term, n: ts.Node): [Term, Term] {
  const nullable = (s: Sort) => (typeof s === 'object' && 'fields' in s && s.nullable ? s : undefined)
  const left = nullable(a.sort),
    right = nullable(b.sort)
  if (!left && !right) return [a, b]
  const payload = absentTag(a) ? (right?.fields[1][1] ?? b.sort) : (left?.fields[1][1] ?? a.sort)
  const tags = [...new Set([...(left?.nullable ?? [0]), ...(right?.nullable ?? [0])])].sort()
  const sort: Sort = {
    fields: [
      ['tag', 'Int'],
      ['payload', payload],
    ],
    nullable: tags,
  }
  function wrap(t: Term): Term {
    const tag = absentTag(t)
    if (tag) return { ...absent(tag, payload, n), sort }
    if (same(t.sort, payload))
      return { kind: 'record', sort, values: [{ kind: 'literal', sort: 'Int', text: '0' }, t] }
    return t
  }
  return [wrap(a), wrap(b)]
}

function field(a: Term, i: number): Term {
  const s = a.sort as Extract<Sort, { fields: unknown }>
  return { kind: 'field', a, i, sort: s.fields[i][1] }
}

export function data(
  n: ts.Expression,
  go: (n: ts.Expression) => Term,
  fresh: () => string,
): Term | undefined {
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
    // The rest of a continuous optional chain belongs to the non-null
    // branch. Parentheses end the chain and start a separate access.
    type Access = ts.PropertyAccessExpression | ts.ElementAccessExpression
    const chain: Access[] = []
    let receiver: ts.Expression = n
    while (receiver.flags & ts.NodeFlags.OptionalChain) {
      if (ts.isNonNullExpression(receiver)) {
        receiver = receiver.expression
        continue
      }
      need(
        ts.isElementAccessExpression(receiver) || ts.isPropertyAccessExpression(receiver),
        receiver,
        'Expected an optional field chain',
      )
      chain.unshift(receiver)
      receiver = receiver.expression
    }
    if (!chain.length) {
      chain.push(n)
      receiver = n.expression
    }
    return access(go(receiver), 0)
    function access(base: Term, index: number): Term {
      if (index === chain.length) return base
      const n = chain[index]
      const project = (a: Term): Term => {
        const s = a.sort
        if (s === 'Text' && ts.isPropertyAccessExpression(n) && n.name.text === 'length')
          return { kind: 'length', a, sort: 'Number' }
        need(typeof s !== 'string', n, 'Expected direct data read')
        if ('list' in s) {
          if (ts.isPropertyAccessExpression(n)) {
            need(n.name.text === 'length', n, 'Only .length on lists')
            return { kind: 'length', sort: 'Number', a }
          }
          const index = go(n.argumentExpression)
          need(index.sort === 'Number', n, 'Expected safe integer index')
          return { kind: 'read', a, index, sort: s.list }
        }
        need('fields' in s && !s.nullable, n, 'Cannot read an unsettled value')
        if (s.tuple && ts.isPropertyAccessExpression(n) && n.name.text === 'length') {
          const body: Term = { kind: 'literal', text: String(s.fields.length), sort: 'Number' }
          return { kind: 'let', arg: a, name: fresh(), body, sort: 'Number' }
        }
        if (s.tuple && ts.isElementAccessExpression(n) && !ts.isNumericLiteral(n.argumentExpression)) {
          const list = s.fields[0][1]
          need(
            typeof list === 'string' && s.fields.every(([, t]) => t === list),
            n,
            'Expected homogeneous tuple',
          )
          const name = fresh(),
            ref: Term = { kind: 'variable', text: name, sort: s }
          const array: Term = { kind: 'array', values: s.fields.map((_, i) => field(ref, i)), sort: { list } }
          const index = go(n.argumentExpression)
          need(index.sort === 'Number', n, 'Expected numeric index')
          return {
            kind: 'let',
            arg: a,
            name,
            body: { kind: 'read', a: array, index, sort: list },
            sort: list,
          }
        }
        const key = ts.isPropertyAccessExpression(n)
          ? n.name.text
          : ts.isNumericLiteral(n.argumentExpression)
            ? n.argumentExpression.text
            : undefined
        const i = s.fields.findIndex(([k]) => k === key)
        need(i >= 0, n, 'Unknown field or dynamic tuple index')
        if (s.variants && i > 0) {
          const cases = s.variants.filter((v) => v.fields.includes(s.fields[i][0]))
          if (cases.length !== s.variants.length) {
            const name = fresh(),
              ref: Term = { kind: 'variable', text: name, sort: s }
            const condition = cases.reduceRight<Term>(
              (no, v) => ({
                kind: 'if',
                sort: 'Bool',
                test: {
                  kind: 'binary',
                  sort: 'Bool',
                  op: '===',
                  a: field(ref, 0),
                  b: { kind: 'literal', sort: 'Text', text: v.label },
                },
                yes: { kind: 'literal', sort: 'Bool', text: 'true' },
                no,
              }),
              { kind: 'literal', sort: 'Bool', text: 'false' },
            )
            const sort = s.fields[i][1]
            return {
              kind: 'let',
              arg: a,
              name,
              sort,
              body: { kind: 'assert', condition, code: 'MODEL_PRECONDITION', sort, body: field(ref, i) },
            }
          }
        }
        if (s.settlement && i === 1) {
          const test: Term = {
            kind: 'binary',
            op: '===',
            sort: 'Bool',
            a: field(a, 0),
            b: { kind: 'literal', sort: 'Text', text: 'fulfilled' },
          }
          return {
            kind: 'assert',
            condition: test,
            code: 'PROMISE_REJECTION',
            body: field(a, i),
            sort: s.fields[i][1],
          }
        }
        return field(a, i)
      }
      const s = base.sort
      if (typeof s !== 'object' || !('fields' in s) || !s.nullable) return access(project(base), index + 1)
      const name = fresh(),
        ref: Term = { kind: 'variable', text: name, sort: s }
      const condition: Term = {
        kind: 'binary',
        op: '===',
        sort: 'Bool',
        a: field(ref, 0),
        b: { kind: 'literal', sort: 'Int', text: '0' },
      }
      const read = access(project(field(ref, 1)), index + 1)
      let body: Term
      if (n.questionDotToken) {
        const sort = withUndefined(read.sort, n)
        const nullable = typeof read.sort === 'object' && 'fields' in read.sort && read.sort.nullable
        const wrap = (tag: Term, payload: Term): Term => ({ kind: 'record', sort, values: [tag, payload] })
        const num = (i: string): Term => ({ kind: 'literal', sort: 'Int', text: i })
        const id = fresh(),
          value: Term = { kind: 'variable', text: id, sort: read.sort }
        const yes: Term = nullable
          ? { kind: 'let', name: id, arg: read, sort, body: wrap(field(value, 0), field(value, 1)) }
          : wrap(num('0'), read)
        const payload = nullable ? field(read, 1).sort : read.sort
        body = { kind: 'if', test: condition, yes, no: wrap(num('2'), inert(payload, n)), sort }
      } else {
        body = { kind: 'assert', condition, code: 'NULL_DEREFERENCE', body: read, sort: read.sort }
      }
      return { kind: 'let', name, arg: base, body, sort: body.sort }
    }
  }
}

export function inert(sort: Sort, n: ts.Node): Term {
  if (typeof sort === 'string')
    return { kind: 'literal', sort, text: sort === 'Text' ? '' : sort === 'Bool' ? 'false' : '0' }
  need('fields' in sort, n, 'Cannot model empty payload')
  return { kind: 'record', sort, values: sort.fields.map(([, v]) => inert(v, n)) }
}
