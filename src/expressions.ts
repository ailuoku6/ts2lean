import type { IR, Value, State, CheckFn, CallFn } from './types.js'
import * as ts from 'typescript/unstable/ast'
import { requireModel as need, Failure } from './project.js'
import { scalar, bool, absent, numeric, present, truth, merge, symbol } from './values.js'
import { int, zero, yes, no, and, or, neg, eq, ite, safe } from './logic.js'

export const branch = (s: State, test: IR): State => ({ ...s, path: and(s.path, test) })

export function expressions(check: CheckFn, call: CallFn, step: (node: ts.Node) => void) {
  const initializing = new Set<ts.Node>()
  function binary(n: ts.BinaryExpression, s: State): Value {
    const op = n.operatorToken.getText(),
      a = expr(n.left, s)
    if (op === '&&' || op === '||') {
      need(a.kind === 'boolean', n, 'Boolean operands required')
      check(s, present(a), n, 'NULLISH_BOOLEAN')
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
      } else if (a.kind === 'absent' || b.kind === 'absent') same = eq(a.tag ?? zero, b.tag ?? zero)
      else {
        need(a.kind === b.kind && a.x && b.x, n, 'Strict equality requires like scalar types')
        same = and(eq(a.tag ?? zero, b.tag ?? zero), or(neg(present(a)), eq(a.x, b.x)))
      }
      return bool(op.startsWith('!') ? neg(same) : same)
    }
    need(numeric(a) && numeric(b) && a.kind === b.kind, n, 'Expected operands of the same integer type')
    if (a.tag !== zero || b.tag !== zero) check(s, and(present(a), present(b)), n, 'NULLISH_OPERAND')
    const x = [op, a.x, b.x] as IR
    if (['<', '>', '<=', '>='].includes(op)) return bool(x)
    need(['+', '-', '*', '/', '%'].includes(op), n, 'Unsupported operator ' + op)
    if (op === '/' || op === '%') {
      check(s, neg(eq(b.x, zero)), n, 'DIVISION_BY_ZERO')
      if (op === '/' && a.kind === 'number') check(s, eq(['%', a.x, b.x], zero), n, 'INEXACT_DIVISION')
    }
    if (a.kind === 'number') check(s, safe(x), n, 'UNSAFE_INTEGER')
    return scalar(a.kind, x)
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
    if (ts.isNumericLiteral(n)) {
      const v = Number(n.text.replaceAll('_', ''))
      need(Number.isSafeInteger(v), n, 'Expected a safe integer literal')
      return scalar('number', int(v))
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
    if (ts.isPropertyAccessExpression(n)) {
      const a = expr(n.expression, s)
      need(a.kind === 'record' && a.fields.has(n.name.text), n, 'Expected a declared data field')
      const field = a.fields.get(n.name.text)!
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
      return scalar(a.kind, ['-', zero, a.x])
    }
    if (ts.isBinaryExpression(n)) return binary(n, s)
    if (ts.isConditionalExpression(n)) {
      const test = truth(expr(n.condition, s), n.condition)
      return merge(test, expr(n.whenTrue, branch(s, test)), expr(n.whenFalse, branch(s, neg(test))), n)
    }
    if (ts.isArrowFunction(n)) return { kind: 'closure', fn: n, captures: new Map(s.env) }
    if (ts.isCallExpression(n)) return call(n, s)
    throw new Failure(n, 'UNSUPPORTED_EXPRESSION', 'Unmodeled expression ' + n.getText().slice(0, 100))
  }
  return expr
}
