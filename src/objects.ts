import * as ts from 'typescript/unstable/ast'
import type { State, Value } from './types.js'
import { symbol, literalId, scalar, absent } from './values.js'
import { requireModel as need } from './project.js'
import { zero, yes, int } from './logic.js'

type Evaluate = (n: ts.Node, s: State) => Value

// A sealed constructor with parameter properties has a fixed field layout.
// Method invocation still interprets the actual body with an explicit receiver.
export function construct(n: ts.NewExpression, s: State, expr: Evaluate): Value {
  need(
    ts.isIdentifier(n.expression) && !s.env.has(n.expression.text),
    n,
    'Expected a statically resolved class',
  )
  const decl = symbol(s.checker, n.expression)?.valueDeclaration?.resolve()
  need(
    decl &&
      ts.isClassDeclaration(decl) &&
      ts.isSourceFile(decl.parent) &&
      !decl.heritageClauses?.length &&
      !decl.modifiers?.some(ts.isDecorator) &&
      !decl.getSourceFile().isDeclarationFile,
    n,
    'Expected a concrete class without decorators or inheritance',
  )
  const fields = new Map<string, Value>(),
    methods = new Map<string, ts.MethodDeclaration>()
  let found = false
  const args = n.arguments ?? []
  for (const m of decl.members) {
    need(ts.isConstructorDeclaration(m) || ts.isMethodDeclaration(m), m, 'Only constructors and methods')
    need(
      !m.modifiers?.some((mod) => ts.isDecorator(mod) || mod.kind === ts.SyntaxKind.StaticKeyword),
      m,
      'No decorators or static members',
    )
    if (ts.isConstructorDeclaration(m)) {
      need(
        !found && m.body && !m.body.statements.length && m.parameters.length === args.length,
        m,
        'Use a single empty parameter-property constructor',
      )
      found = true
      m.parameters.forEach((p, i) => {
        need(
          ts.isIdentifier(p.name) &&
            p.name.text !== '__proto__' &&
            !p.initializer &&
            !p.dotDotDotToken &&
            !p.questionToken &&
            p.modifiers?.some((mod) => mod.kind === ts.SyntaxKind.ReadonlyKeyword) &&
            !p.modifiers.some(ts.isDecorator),
          p,
          'Use required readonly parameter properties',
        )
        const v = expr(args[i], s)
        need(
          v.kind !== 'handle' && v.kind !== 'closure' && v.kind !== 'promise',
          n,
          'Expected plain constructor arguments',
        )
        fields.set(p.name.text, v)
      })
    } else {
      need(
        ts.isMethodDeclaration(m) &&
          ts.isIdentifier(m.name) &&
          m.body &&
          !m.parameters.some((p) => p.modifiers?.some(ts.isDecorator)),
        m,
        'Expected an ordinary method',
      )
      need(m.name.text !== 'then', m, 'Thenable objects are not modeled')
      methods.set(m.name.text, m)
    }
  }
  need(found, n, 'Expected a parameter-property constructor')
  return { kind: 'record', tag: zero, fields, methods }
}

export function jsxArguments(n: ts.JsxSelfClosingElement | ts.JsxElement, s: State, expr: Evaluate): Value[] {
  const opening = ts.isJsxElement(n) ? n.openingElement : n
  const tag = opening.tagName
  need(ts.isIdentifier(tag) && /^[a-z][a-zA-Z0-9-]*$/.test(tag.text), n, 'Expected an intrinsic tag')
  const fields = new Map<string, Value>()
  for (const p of opening.attributes.properties) {
    need(
      ts.isJsxAttribute(p) && ts.isIdentifier(p.name) && p.name.text !== '__proto__',
      p,
      'Expected named attributes',
    )
    const v = p.initializer
    need(!v || (ts.isJsxExpression(v) && v.expression), p, 'Use expression attributes')
    const field = v ? expr(v.expression!, s) : scalar('boolean', yes)
    need(
      field.kind !== 'closure' && field.kind !== 'handle' && field.kind !== 'promise',
      p,
      'Expected a data attribute',
    )
    fields.set(p.name.text, field)
  }
  const args: Value[] = [
    { ...scalar('string', int(literalId(tag.text, n))), size: int(tag.text.length) },
    fields.size ? { kind: 'record', fields, tag: zero } : absent(1),
  ]
  if (ts.isJsxElement(n))
    for (const child of n.children) {
      if (ts.isJsxExpression(child)) {
        need(!child.dotDotDotToken, child, 'Spread children are not modeled')
        if (child.expression) args.push(expr(child.expression, s))
      } else {
        need(
          ts.isJsxElement(child) || ts.isJsxSelfClosingElement(child),
          child,
          'Use nested elements or explicit child expressions',
        )
        args.push(expr(child, s))
      }
    }
  return args
}
