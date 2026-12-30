import * as ts from 'typescript/unstable/ast'
import type { Checker } from 'typescript/unstable/sync'
import { symbol } from './bind.js'
import type { Term } from '../core/program.js'
import type { TextOp } from '../core/cfg.js'
import { methods } from '../core/evidence.js'
import { requireModel as need } from '../project.js'

export function standard(c: Checker, n: ts.Node) {
  const refs = symbol(c, n)?.declarations
  return refs?.length && refs.every((d) => /\/lib\.[\w.]+\.d\.ts$/.test(d.path))
}
function constant(node: ts.Expression, c: Checker, method: 'join' | 'some' | 'test') {
  if (!ts.isIdentifier(node)) return node
  const d = symbol(c, node)?.valueDeclaration?.resolve()
  need(
    d &&
      ts.isVariableDeclaration(d) &&
      ts.isIdentifier(d.name) &&
      d.initializer &&
      d.parent.flags & ts.NodeFlags.Const &&
      ts.isVariableStatement(d.parent.parent) &&
      ts.isSourceFile(d.parent.parent.parent) &&
      !d.parent.parent.modifiers?.length &&
      d.getSourceFile() === node.getSourceFile(),
    node,
    'Expected private immutable pattern data',
  )
  const declared = d.name
  function check(x: ts.Node) {
    if (ts.isIdentifier(x) && x !== declared && x.text === node.getText()) {
      const parent = x.parent
      // A re-export or shorthand can expose the array without an obvious assignment.
      need(!ts.isExportSpecifier(parent), x, 'Exported pattern data')
      if (symbol(c, x)?.valueDeclaration?.resolve() === d)
        need(
          ts.isPropertyAccessExpression(parent) &&
            parent.expression === x &&
            parent.name.text === method &&
            ts.isCallExpression(parent.parent) &&
            parent.parent.expression === parent &&
            standard(c, parent.name),
          x,
          'Pattern data may escape',
        )
    }
    x.forEachChild(check)
  }
  node.getSourceFile().forEachChild(check)
  const v = d.initializer
  return ts.isAsExpression(v) && v.type.getText() === 'const' ? v.expression : v
}
function pattern(node: ts.Expression, c: Checker): { pattern: string; flags: '' | 'i' } {
  const n = constant(node, c, 'test')
  if (ts.isNewExpression(n)) {
    const args = n.arguments
    need(
      ts.isIdentifier(n.expression) &&
        n.expression.text === 'RegExp' &&
        standard(c, n.expression) &&
        args &&
        args.length === 2 &&
        ts.isStringLiteral(args[1]) &&
        args[1].text === 'i',
      n,
      'Expected standard case-insensitive regex',
    )
    const join = args[0]
    need(
      ts.isCallExpression(join) &&
        ts.isPropertyAccessExpression(join.expression) &&
        join.expression.name.text === 'join' &&
        standard(c, join.expression.name) &&
        join.arguments.length === 1 &&
        ts.isStringLiteral(join.arguments[0]) &&
        join.arguments[0].text === '|',
      n,
      'Expected constant regex alternation',
    )
    const parts = constant(join.expression.expression, c, 'join')
    need(ts.isArrayLiteralExpression(parts) && parts.elements.length <= 128, n, 'Expected constant array')
    return {
      pattern: parts.elements
        .map((p) => {
          need(ts.isStringLiteral(p), p, 'Expected literal regex source')
          return p.text
        })
        .join('|'),
      flags: 'i',
    }
  }
  need(ts.isRegularExpressionLiteral(n), n, 'Expected a stateless regular expression literal')
  const raw = n.getText(),
    end = raw.lastIndexOf('/')
  const flags = raw.slice(end + 1)
  need(flags === '' || flags === 'i', n, 'Only empty flags and i are modeled')
  return { pattern: raw.slice(1, end), flags: flags as '' | 'i' }
}
export function builtin(n: ts.CallExpression, c: Checker, go: (a: ts.Expression) => Term): Term | undefined {
  const callee = n.expression
  if (
    !ts.isPropertyAccessExpression(callee) ||
    !standard(c, callee.name) ||
    n.flags & ts.NodeFlags.OptionalChain ||
    callee.flags & ts.NodeFlags.OptionalChain
  )
    return
  const name = callee.name.text
  if (
    ['min', 'max', 'abs'].includes(name) &&
    ts.isIdentifier(callee.expression) &&
    callee.expression.text === 'Math' &&
    standard(c, callee.expression)
  ) {
    const args = n.arguments.map(go)
    need(
      args.length > 0 && (name !== 'abs' || args.length === 1) && args.every((a) => a.sort === 'Number'),
      n,
      'Expected number operands',
    )
    return {
      kind: 'math',
      op: name === 'abs' ? 'Math.abs' : name === 'min' ? 'Math.min' : 'Math.max',
      args,
      sort: 'Number',
    }
  }
  if (name === 'some' && n.arguments.length === 1) {
    const cb = n.arguments[0]
    if (
      ts.isArrowFunction(cb) &&
      ts.isCallExpression(cb.body) &&
      ts.isPropertyAccessExpression(cb.body.expression) &&
      cb.body.expression.name.text === 'test' &&
      standard(c, cb.body.expression.name)
    ) {
      const test = cb.body
      const method = cb.body.expression
      need(
        !cb.modifiers?.length &&
          cb.parameters.length === 1 &&
          !cb.parameters[0].initializer &&
          !cb.parameters[0].dotDotDotToken &&
          ts.isIdentifier(cb.parameters[0].name) &&
          ts.isIdentifier(method.expression) &&
          symbol(c, method.expression)?.valueDeclaration?.resolve() === cb.parameters[0] &&
          !(test.flags & ts.NodeFlags.OptionalChain) &&
          test.arguments.length === 1,
        cb,
        'Expected a direct pattern test',
      )
      const list = constant(callee.expression, c, 'some')
      need(
        ts.isArrayLiteralExpression(list) && list.elements.length > 0 && list.elements.length <= 128,
        n,
        'Expected private pattern list',
      )
      const arg = go(test.arguments[0])
      need(
        arg.sort === 'Text' && (arg.kind === 'variable' || arg.kind === 'literal'),
        test,
        'Expected stable text operand',
      )
      const patterns = list.elements.map((p) => pattern(p, c))
      return patterns.reduceRight<Term>(
        (no, regex) => ({
          kind: 'if',
          sort: 'Bool',
          test: { kind: 'builtin', op: 'RegExp.test', regex, args: [arg], sort: 'Bool' },
          yes: { kind: 'literal', sort: 'Bool', text: 'true' },
          no,
        }),
        { kind: 'literal', text: 'false', sort: 'Bool' },
      )
    }
  }
  if (name === 'test') {
    need(n.arguments.length === 1, n, 'Expected one test argument')
    const arg = go(n.arguments[0])
    need(arg.sort === 'Text', n, 'Expected string input')
    return {
      kind: 'builtin',
      op: 'RegExp.test',
      regex: pattern(callee.expression, c),
      args: [arg],
      sort: 'Bool',
    }
  }
  const op = ('String.' + name) as TextOp
  if (!Object.hasOwn(methods, op)) return
  const args = [go(callee.expression), ...n.arguments.map(go)]
  need(
    args.every((a) => a.sort === 'Text') && args.length === (name.endsWith('Case') ? 1 : 2),
    n,
    'Expected string operands',
  )
  return {
    kind: 'builtin',
    op,
    args,
    sort: name === 'split' ? { list: 'Text' } : name.endsWith('Case') ? 'Text' : 'Bool',
  }
}
