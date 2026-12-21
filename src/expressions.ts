import type { IR, Value, State, CheckFn, CallFn } from './types.js'
import * as ts from 'typescript/unstable/ast'
import { requireModel as need, Failure } from './project.js'
import {
  sameScalar,
  align,
  literalId,
  sizeOf,
  scalar,
  bool,
  absent,
  numeric,
  present,
  truth,
  merge,
  symbol,
} from './values.js'
import { construct } from './objects.js'
import { int, zero, yes, no, and, or, neg, eq, ite, safe } from './logic.js'

export const branch = (s: State, test: IR): State => ({ ...s, path: and(s.path, test) })

export function expressions(
  check: CheckFn,
  call: CallFn,
  step: (node: ts.Node) => void,
  jsx?: (n: ts.JsxSelfClosingElement | ts.JsxElement, s: State) => Value,
) {
  const initializing = new Set<ts.Node>()
  function binary(n: ts.BinaryExpression, s: State): Value {
    const op = n.operatorToken.getText(),
      a = expr(n.left, s)
    if (op === '&&' || op === '||') {
      need(a.kind === 'boolean', n, 'Boolean operands required')
      check(s, present(a), n, 'NULLISH_BOOLEAN')
      if (a.tag === zero && ((op === '&&' && a.x === no) || (op === '||' && a.x === yes))) return a
      const right = branch(s, op === '&&' ? a.x : neg(a.x))
      const b = expr(n.right, right)
      need(b.kind === 'boolean', n, 'Boolean operands required')
      check(right, present(b), n, 'NULLISH_BOOLEAN')
      return bool(op === '&&' ? and(a.x, b.x) : or(a.x, b.x))
    }
    if (op === '??') return merge(present(a), a, expr(n.right, branch(s, neg(present(a)))), n)
    const b = expr(n.right, s)
    if (['===', '!==', '==', '!='].includes(op)) {
      let same
      if (op.length === 2) {
        need(
          a.kind === 'absent' || b.kind === 'absent',
          n,
          'Loose equality is supported only against nullish literals',
        )
        same = neg(or(present(a), present(b)))
      } else same = sameScalar(a, b, n)
      return bool(op.startsWith('!') ? neg(same) : same)
    }
    if (op === '+' && a.kind === 'string' && b.kind === 'string') {
      need(
        a.size && b.size && b.size[0] === 'int' && BigInt(b.size[1]) <= 256n,
        n,
        'String concatenation needs a fixed short suffix',
      )
      check(s, and(present(a), present(b)), n, 'NULLISH_OPERAND')
      const size: IR = ['+', a.size, b.size]
      check(s, safe(size), n, 'STRING_LENGTH')
      return { ...scalar('string', ['+', ['*', a.x, int(1n << (16n * BigInt(b.size[1])))], b.x]), size }
    }
    need(numeric(a) && numeric(b) && a.kind === b.kind, n, 'Expected operands of the same integer type')
    if (a.tag !== zero || b.tag !== zero) check(s, and(present(a), present(b)), n, 'NULLISH_OPERAND')
    const [l, r, power] = align(a, b)
    let x = [op, l, r] as IR
    let scale = power
    if (['<', '>', '<=', '>='].includes(op)) return bool(x)
    need(['+', '-', '*', '/', '%'].includes(op), n, 'Unsupported operator ' + op)
    if (op === '*') {
      x = ['*', a.x, b.x]
      scale = (a.scale ?? 0) + (b.scale ?? 0)
      // Cancel literal powers of two before checking the numerator bound.
      if (scale) {
        const factor = a.x[0] === 'int' ? a : b
        if (factor.x[0] === 'int') {
          let m = BigInt(factor.x[1])
          while (scale && m % 2n === 0n) {
            scale--
            m /= 2n
          }
          x = ['*', factor === a ? b.x : a.x, int(m)]
        }
      }
    }
    if (
      op === '/' &&
      a.kind === 'number' &&
      b.x[0] === 'int' &&
      BigInt(b.x[1]) > 0n &&
      (BigInt(b.x[1]) & (BigInt(b.x[1]) - 1n)) === 0n
    ) {
      scale = (a.scale ?? 0) + BigInt(b.x[1]).toString(2).length - 1 - (b.scale ?? 0)
      x = scale < 0 ? ['*', a.x, int(1n << BigInt(-scale))] : a.x
      scale = Math.max(0, scale)
    } else if (op === '/' || op === '%') {
      need(!power || op === '%', n, 'Scaled division requires a positive power of two')
      check(s, neg(eq(b.x, zero)), n, 'DIVISION_BY_ZERO')
      if (op === '/' && a.kind === 'number') check(s, eq(['%', a.x, b.x], zero), n, 'INEXACT_DIVISION')
    }
    if (a.kind === 'number') check(s, safe(x), n, 'UNSAFE_INTEGER')
    need(scale <= 52, n, 'Binary fraction exceeds exact model')
    return { ...scalar(a.kind, x), scale }
  }
  function expr(n: ts.Node, s: State): Value {
    step(n)
    if (
      ts.isParenthesizedExpression(n) ||
      ts.isNonNullExpression(n) ||
      ts.isAsExpression(n) ||
      ts.isTypeAssertion(n) ||
      ts.isSatisfiesExpression(n)
    )
      return expr(n.expression, s)
    if ((ts.isJsxSelfClosingElement(n) || ts.isJsxElement(n)) && jsx) return jsx(n, s)
    if (ts.isNewExpression(n)) return construct(n, s, expr)
    if (n.kind === ts.SyntaxKind.ThisKeyword && s.env.has('this')) return s.env.get('this')!
    if (ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n)) {
      return { ...scalar('string', int(literalId(n.text, n))), size: int(n.text.length) }
    }
    if (ts.isNumericLiteral(n)) {
      const v = Number(n.text.replaceAll('_', ''))
      let scale = 0
      while (scale < 52 && !Number.isInteger(v * 2 ** scale)) scale++
      const m = v * 2 ** scale
      need(Number.isSafeInteger(m), n, 'Expected an exact binary fraction or safe integer')
      return { ...scalar('number', int(m)), scale }
    }
    if (ts.isBigIntLiteral(n))
      return scalar('bigint', int(BigInt(n.text.replaceAll('_', '').replace(/n$/, ''))))
    if (n.kind === ts.SyntaxKind.NullKeyword) return absent(1)
    if (n.kind === ts.SyntaxKind.TrueKeyword) return bool(yes)
    if (n.kind === ts.SyntaxKind.FalseKeyword) return bool(no)
    if (ts.isIdentifier(n)) {
      if (s.env.has(n.text)) return s.env.get(n.text)!
      const sym = symbol(s.checker, n)
      if (n.text === 'undefined' && !sym?.valueDeclaration) return absent(2)
      const d = sym?.valueDeclaration?.resolve()
      if (
        d &&
        ts.isVariableDeclaration(d) &&
        ts.isSourceFile(d.parent.parent.parent) &&
        d.parent.flags & ts.NodeFlags.Const &&
        d.initializer &&
        !initializing.has(d) &&
        !d.getSourceFile().isDeclarationFile
      ) {
        initializing.add(d)
        const v = expr(d.initializer, { ...s, env: new Map() })
        initializing.delete(d)
        need(v.x, d, 'Only immutable scalar module constants')
        return v
      }
      throw new Failure(n, 'UNSUPPORTED_CAPTURE', 'Unmodeled binding ' + n.text)
    }
    if (ts.isObjectLiteralExpression(n)) {
      const fields = new Map<string, Value>()
      let sparse = false
      for (const p of n.properties) {
        if (ts.isSpreadAssignment(p)) {
          const source = expr(p.expression, s)
          need(
            source.kind === 'record' && source.tag === zero && !source.methods && !source.partial,
            p,
            'Spread requires a non-null plain record',
          )
          sparse ||= !!source.sparse
          for (const [k, v] of s.heap?.get(source.fields) ?? source.fields) {
            need(
              !source.sparse || !fields.has(k),
              p,
              'A missing optional field cannot overwrite a previous field',
            )
            fields.set(k, v)
          }
        } else {
          need(
            (ts.isPropertyAssignment(p) || ts.isShorthandPropertyAssignment(p)) &&
              ts.isIdentifier(p.name) &&
              p.name.text !== '__proto__',
            p,
            'Only named data fields',
          )
          const v = expr(ts.isPropertyAssignment(p) ? p.initializer : p.name, s)
          need(
            v.kind !== 'handle' && v.kind !== 'closure' && v.kind !== 'promise',
            p,
            'Escaping fields are not modeled',
          )
          fields.set(p.name.text, v)
        }
      }
      return { kind: 'record', fields, tag: zero, sparse, fresh: true }
    }
    if (ts.isArrayLiteralExpression(n)) {
      need(n.elements.length <= 32, n, 'At most 32 array elements')
      const items = n.elements.map((e) => {
        const v = expr(e, s)
        need(
          v.kind !== 'handle' && v.kind !== 'closure' && v.kind !== 'promise',
          e,
          'Expected immutable data',
        )
        return v
      })
      return { kind: 'array', items, tag: zero }
    }
    if (ts.isElementAccessExpression(n)) {
      const a = expr(n.expression, s),
        i = expr(n.argumentExpression, s)
      need(
        a.kind === 'array' &&
          !(n.flags & ts.NodeFlags.OptionalChain) &&
          i.kind === 'number' &&
          !i.scale &&
          a.items.length > 0,
        n,
        'Expected index into a nonempty fixed array',
      )
      if (a.tag !== zero) check(s, present(a), n, 'NULL_DEREFERENCE')
      check(s, and(present(i), ['<=', zero, i.x], ['<', i.x, sizeOf(a)]), n, 'INDEX_OUT_OF_BOUNDS')
      if (i.x[0] === 'int') return a.items[Number(i.x[1])] ?? a.items[0]
      return a.items.reduceRight((rest, v, j) => merge(eq(i.x, int(j)), v, rest, n))
    }
    if (ts.isPropertyAccessExpression(n)) {
      const a = expr(n.expression, s)
      if (
        a.kind === 'string' &&
        a.size &&
        n.name.text === 'length' &&
        !(n.flags & ts.NodeFlags.OptionalChain)
      ) {
        if (a.tag !== zero) check(s, present(a), n, 'NULL_DEREFERENCE')
        return scalar('number', a.size)
      }
      if (a.kind === 'array' && n.name.text === 'length' && !(n.flags & ts.NodeFlags.OptionalChain)) {
        if (a.tag !== zero) check(s, present(a), n, 'NULL_DEREFERENCE')
        return scalar('number', sizeOf(a))
      }
      need(a.kind === 'record' && a.fields.has(n.name.text), n, 'Expected a declared data field')
      const field = (s.heap?.get(a.fields) ?? a.fields).get(n.name.text)!
      need(field.kind !== 'closure', n, 'Closure fields are not modeled')
      if (n.questionDotToken) return { ...field, tag: ite(present(a), field.tag, int(2)) }
      need(
        !(n.flags & ts.NodeFlags.OptionalChain),
        n,
        'Use explicit optional chaining on every nullable receiver',
      )
      if (a.tag !== zero) check(s, present(a), n, 'NULL_DEREFERENCE')
      return field
    }
    if (ts.isPrefixUnaryExpression(n)) {
      const a = expr(n.operand, s)
      if (n.operator === ts.SyntaxKind.ExclamationToken) return bool(neg(truth(a, n)))
      need(n.operator === ts.SyntaxKind.MinusToken && numeric(a), n, 'Expected unary minus or negation')
      if (a.tag !== zero) check(s, present(a), n, 'NULLISH_OPERAND')
      return { ...scalar(a.kind, ['-', zero, a.x]), scale: a.scale }
    }
    if (ts.isBinaryExpression(n)) return binary(n, s)
    if (ts.isConditionalExpression(n)) {
      const test = truth(expr(n.condition, s), n.condition)
      return merge(test, expr(n.whenTrue, branch(s, test)), expr(n.whenFalse, branch(s, neg(test))), n)
    }
    if (ts.isArrowFunction(n)) {
      return { kind: 'closure', fn: n, captures: new Map(s.env), cells: new Map(s.cells) }
    }
    if (ts.isCallExpression(n)) return call(n, s)
    throw new Failure(n, 'UNSUPPORTED_EXPRESSION', 'Unmodeled expression ' + n.getText().slice(0, 100))
  }
  return expr
}
