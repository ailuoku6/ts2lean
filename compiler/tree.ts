import * as ts from 'typescript/unstable/ast'
import type { Checker } from 'typescript/unstable/sync'
import type { Term, TreeArm } from '../src/protocol/program.js'
import { validText } from '../src/protocol/text.js'
import { requireModel as need } from './project.js'
import { symbol } from './bind.js'

// Extract each constructor into a pure function over its payloads and
// the results of folding its direct children. No recursive code escapes.
export function treeFold(fn: ts.FunctionDeclaration, c: Checker) {
  const [p] = fn.parameters
  if (
    fn.parameters.length !== 1 ||
    !p.type ||
    !ts.isTypeReferenceNode(p.type) ||
    fn.type?.kind !== ts.SyntaxKind.BigIntKeyword
  )
    return
  const alias = symbol(c, p.type.typeName)?.declarations?.[0]?.resolve()
  if (
    !alias ||
    !ts.isTypeAliasDeclaration(alias) ||
    !ts.isUnionTypeNode(alias.type) ||
    !alias.type.types.every(ts.isTypeLiteralNode)
  )
    return
  need(!alias.typeParameters && alias.type.types.length === 2, fn, 'Use two tagged record variants')
  const [cond, last] = fn.body!.statements
  need(
    fn.body!.statements.length === 2 &&
      ts.isIfStatement(cond) &&
      !cond.elseStatement &&
      ts.isBinaryExpression(cond.expression) &&
      ts.isReturnStatement(cond.thenStatement) &&
      cond.thenStatement.expression &&
      ts.isReturnStatement(last) &&
      last.expression,
    fn,
    'Expected two direct constructor returns',
  )
  const { left, right, operatorToken } = cond.expression
  const param = (n: ts.Expression) => ts.isIdentifier(n) && symbol(c, n)?.valueDeclaration?.resolve() === p
  need(
    ts.isPropertyAccessExpression(left) &&
      param(left.expression) &&
      !left.questionDotToken &&
      operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken &&
      ts.isStringLiteral(right),
    cond,
    'Test the discriminant directly',
  )
  const tag = left.name.text
  const cases = alias.type.types.map((variant) => {
    need(ts.isTypeLiteralNode(variant), variant, 'Expected a data constructor')
    const fields: TreeArm['fields'] = []
    let label: string | undefined
    for (const f of variant.members) {
      need(
        ts.isPropertySignatureDeclaration(f) && ts.isIdentifier(f.name) && f.type && !f.postfixToken,
        f,
        'Expected required data fields',
      )
      if (f.name.text === tag) {
        need(
          label === undefined &&
            ts.isLiteralTypeNode(f.type) &&
            ts.isStringLiteral(f.type.literal) &&
            validText(f.type.literal.text),
          f,
          'Expected a string tag',
        )
        label = f.type.literal.text
      } else {
        const child =
          ts.isTypeReferenceNode(f.type) && symbol(c, f.type.typeName)?.declarations?.[0]?.resolve() === alias
        need(child || f.type.kind === ts.SyntaxKind.BigIntKeyword, f, 'Expected bigint or direct child')
        fields.push({ name: f.name.text, child })
      }
    }
    need(label !== undefined && fields.length <= 32, variant, 'Missing tag or oversized tree')
    const expression =
      label === right.text ? (cond.thenStatement as ts.ReturnStatement).expression! : last.expression!
    function projection(n: ts.Expression): Term | undefined {
      const call = ts.isCallExpression(n)
      if (call)
        need(
          !n.questionDotToken &&
            !n.typeArguments &&
            ts.isIdentifier(n.expression) &&
            symbol(c, n.expression)?.valueDeclaration?.resolve() === fn &&
            n.arguments.length === 1,
          n,
          'Expected direct recursion',
        )
      const x = call ? n.arguments[0] : n
      if (!ts.isPropertyAccessExpression(x)) return
      const index = fields.findIndex((f) => f.name === x.name.text)
      need(
        !x.questionDotToken && param(x.expression) && index >= 0 && fields[index].child === call,
        x,
        'Unbound constructor projection',
      )
      return { kind: 'variable', text: 'x' + index, sort: 'Int' }
    }
    return { label, fields, expression, projection }
  })
  need(
    cases[0].label !== cases[1].label &&
      cases.some((v) => v.label === right.text) &&
      cases.some((v) => v.fields.some((f) => f.child)) &&
      cases.some((v) => !v.fields.some((f) => f.child)),
    fn,
    'Expected a recursive step and an inhabited base',
  )
  return { tag, cases }
}
