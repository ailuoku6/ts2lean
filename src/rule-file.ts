import { readFile } from 'node:fs/promises'
import { resolve } from 'node:path'
import * as ts from 'typescript/unstable/ast'
import { API } from 'typescript/unstable/sync'
import { defineRules, type RuleSet } from './rules.js'

// Parse the data-only subset of .ts manifests. Never import the supplied file.
// This allowlist is intentionally independent of future exports of the package.
function decode(sf: ts.SourceFile): RuleSet {
  const imports = new Map<string, string>()
  const constructors = ['contract', 'machine', 'equivalent', 'stateHook', 'eventProperty', 'pageInvariant']
  const allowed = new Set([
    ...constructors,
    'defineRules',
    'ref',
    'all',
    'any',
    'when',
    'forall',
    'exists',
    'productBound',
    'resourcePair',
  ])
  const fail = (n: ts.Node): never => {
    const { line, character } = sf.getLineAndCharacterOfPosition(n.getStart(sf))
    throw Error(
      sf.fileName +
        ':' +
        (line + 1) +
        ':' +
        (character + 1) +
        ' Expected literal data and named ts2lean rule constructors',
    )
  }
  function read(n: ts.Expression, depth = 0): unknown {
    if (depth > 72) return fail(n)
    const child = (x: ts.Expression) => read(x, depth + 1)
    if (ts.isParenthesizedExpression(n)) return child(n.expression)
    if (ts.isStringLiteral(n)) return n.text
    if (ts.isNumericLiteral(n)) return Number(n.text)
    if (
      ts.isPrefixUnaryExpression(n) &&
      n.operator === ts.SyntaxKind.MinusToken &&
      ts.isNumericLiteral(n.operand)
    )
      return -Number(n.operand.text)
    if (ts.isArrayLiteralExpression(n)) return n.elements.map(child)
    if (ts.isObjectLiteralExpression(n)) {
      const obj: Record<string, unknown> = {}
      for (const p of n.properties) {
        if (
          !ts.isPropertyAssignment(p) ||
          (!ts.isIdentifier(p.name) && !ts.isStringLiteral(p.name)) ||
          p.name.text === '__proto__' ||
          Object.hasOwn(obj, p.name.text)
        )
          return fail(p)
        obj[p.name.text] = child(p.initializer)
      }
      return obj
    }
    if (!ts.isCallExpression(n) || !ts.isIdentifier(n.expression) || n.questionDotToken || n.typeArguments)
      return fail(n)
    const kind = imports.get(n.expression.text)
    if (!kind) return fail(n)
    const args = n.arguments.map(child)
    if (kind === 'all' || kind === 'any') return { kind, items: args }
    if (kind === 'productBound' && args.length === 4)
      return { left: args[0], right: args[1], min: args[2], max: args[3] }
    const [a, b] = args
    if (args.length === 2) {
      switch (kind) {
        case 'resourcePair':
          return { acquire: a, release: b }
        case 'ref':
          return { file: a, export: b }
        case 'when':
          return { kind, guard: a, then: b }
        case 'forall':
        case 'exists':
          return { kind, type: a, body: b }
      }
    }
    if (args.length !== 1 || !a || typeof a !== 'object' || Array.isArray(a)) return fail(n)
    if (kind === 'defineRules' && depth === 0) return a
    if (constructors.includes(kind) && !('kind' in a)) return { ...a, kind }
    return fail(n)
  }
  const stmts = sf.statements
  for (const s of stmts.slice(0, -1)) {
    if (
      !ts.isImportDeclaration(s) ||
      !ts.isStringLiteral(s.moduleSpecifier) ||
      s.moduleSpecifier.text !== 'ts2lean' ||
      s.attributes ||
      !s.importClause?.namedBindings ||
      s.importClause.name ||
      s.importClause.phaseModifier ||
      !ts.isNamedImports(s.importClause.namedBindings)
    )
      return fail(s)
    for (const item of s.importClause.namedBindings.elements) {
      const symbol = (item.propertyName ?? item.name).text
      if (!allowed.has(symbol) || item.isTypeOnly || imports.has(item.name.text)) return fail(item)
      imports.set(item.name.text, symbol)
    }
  }
  const last = stmts.at(-1)
  if (
    !last ||
    !ts.isExportAssignment(last) ||
    last.isExportEquals ||
    !ts.isCallExpression(last.expression) ||
    !ts.isIdentifier(last.expression.expression) ||
    imports.get(last.expression.expression.text) !== 'defineRules'
  )
    return fail(last ?? sf)
  return contractRules(read(last.expression) as RuleSet)
}
function contractRules(set: RuleSet) {
  if (set && typeof set === 'object' && 'mode' in set)
    throw Error('Expected a contract manifest. Use check --rules for symbolic JSON.')
  return defineRules(set)
}
export async function readRules(filename: string): Promise<RuleSet> {
  const text = await readFile(filename, 'utf8')
  if (filename.endsWith('.json')) return contractRules(JSON.parse(text))
  if (!filename.endsWith('.ts')) throw Error('Expected a JSON or declarative TS rules file')
  const file = resolve(filename).replaceAll('\\', '/')
  const config = file + '.tsconfig.json'
  const files = new Map([
    [file, text],
    [config, JSON.stringify({ files: [file], compilerOptions: { types: [], noLib: true, noResolve: true } })],
  ])
  const api = new API({ fs: { fileExists: (f) => files.has(f), readFile: (f) => files.get(f) ?? null } })
  try {
    const p = api.updateSnapshot({ openProjects: [config] }).getProject(config)
    const sf = p?.program.getSourceFile(file)
    if (!p || !sf || p.program.getSyntacticDiagnostics(file).length)
      throw Error('Invalid TypeScript rule declaration ' + filename)
    return decode(sf)
  } finally {
    api.close()
  }
}
