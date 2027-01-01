import * as ts from 'typescript/unstable/ast'
import { SymbolFlags, type Checker } from 'typescript/unstable/sync'
import type { FunctionNode } from './types.js'
import { at, requireModel as need } from './project.js'
import type { Span } from '../src/protocol/program.js'

export function span(n: ts.Node): Span {
  return { ...at(n), start: n.getStart(n.getSourceFile()), end: n.end }
}
export function symbol(checker: Checker, n: ts.Node) {
  const s =
    ts.isIdentifier(n) && ts.isShorthandPropertyAssignment(n.parent)
      ? checker.getShorthandAssignmentValueSymbol(n.parent)
      : checker.getSymbolAtLocation(n)
  return s && s.flags & SymbolFlags.Alias ? checker.getAliasedSymbol(s) : s
}
export function parameters(
  fn: FunctionNode,
  allowAsync = false,
  allowGeneric = false,
  allowOptional = false,
): string[] {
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
        (!p.questionToken || allowOptional) &&
        !p.dotDotDotToken &&
        p.name.text !== 'this',
      p,
      'Use plain named parameters without defaults or rest',
      'UNSUPPORTED_PARAMETER',
    )
  return fn.parameters.map((p) => (p.name as ts.Identifier).text)
}
