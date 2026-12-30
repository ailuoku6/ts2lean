import * as ts from 'typescript/unstable/ast'
import { SymbolFlags, type Checker, type CompilerOptions } from 'typescript/unstable/sync'
import { symbol } from './bind.js'
import { requireModel as need } from '../project.js'

// A sealed constructor with parameter properties has a fixed field layout.
// Method invocation still interprets the actual body with an explicit receiver.
export function classShape(n: ts.NewExpression, checker: Checker) {
  need(ts.isIdentifier(n.expression), n, 'Expected a statically resolved class')
  const decl = symbol(checker, n.expression)?.valueDeclaration?.resolve()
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
  const fields = new Map<string, ts.Expression>(),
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
        need(!fields.has(p.name.text), p, 'Duplicate parameter property')
        fields.set(p.name.text, args[i])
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
  return { fields, methods }
}

// Classic JSX has an implicit use of the configured name. Resolve it at
// the element, just as a direct call at that lexical position would be.
export function jsxFactory(
  n: ts.JsxSelfClosingElement | ts.JsxElement,
  c: Checker,
  options?: CompilerOptions,
) {
  const name = options?.jsxFactory
  const file = n.getSourceFile()
  need(
    options?.jsx === 3 && name && !/@jsx/i.test(file.text),
    n,
    'Expected a classic project with an explicit JSX factory',
  )
  const decl = c.resolveName(name, SymbolFlags.Value | SymbolFlags.Alias, n)?.valueDeclaration?.resolve()
  need(
    decl &&
      ts.isFunctionDeclaration(decl) &&
      decl.name?.text === name &&
      decl.parent === file &&
      decl.body &&
      !decl.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword),
    n,
    'Expected a synchronous factory implementation in this file',
  )
  return decl
}

export function jsxShape(n: ts.JsxSelfClosingElement | ts.JsxElement) {
  const opening = ts.isJsxElement(n) ? n.openingElement : n
  const tag = opening.tagName
  need(ts.isIdentifier(tag) && /^[a-z][a-zA-Z0-9-]*$/.test(tag.text), n, 'Expected an intrinsic tag')
  const fields = new Map<string, ts.Expression | undefined>()
  for (const p of opening.attributes.properties) {
    need(
      ts.isJsxAttribute(p) && ts.isIdentifier(p.name) && p.name.text !== '__proto__',
      p,
      'Expected named attributes',
    )
    const v = p.initializer
    need(!v || (ts.isJsxExpression(v) && v.expression), p, 'Use expression attributes')
    need(!fields.has(p.name.text), p, 'Duplicate attribute')
    fields.set(p.name.text, v?.expression)
  }
  const children: ts.Expression[] = []
  if (ts.isJsxElement(n))
    for (const child of n.children) {
      if (ts.isJsxExpression(child)) {
        need(!child.dotDotDotToken, child, 'Spread children are not modeled')
        if (child.expression) children.push(child.expression)
      } else {
        need(
          ts.isJsxElement(child) || ts.isJsxSelfClosingElement(child),
          child,
          'Use nested elements or explicit child expressions',
        )
        children.push(child)
      }
    }
  return { tag: tag.text, fields, children }
}
