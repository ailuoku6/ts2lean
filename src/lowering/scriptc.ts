import * as ts from 'typescript/unstable/ast'
import { TypeFlags, type Checker, type CompilerOptions } from 'typescript/unstable/sync'
import { Failure, keyOf } from '../project.js'
import type { FunctionNode, Target } from '../types.js'
import { parseSort } from './data.js'
import { parameterType, type ScalarBody } from './scriptc-ir.js'
import { compileRegions, type Region } from './compiler.js'
import { span, symbol } from './bind.js'

export type CompiledRegion = (ScalarBody & { inputs?: ts.Expression[] }) | Failure
export type ScriptcBodies = Map<ts.Node, CompiledRegion>

const primitives = ['bigint', 'number', 'boolean', 'string'] as const
type Primitive = (typeof primitives)[number]
function types(c: Checker) {
  const cache = new Map<ts.Node, Primitive | undefined>()
  const base = [c.getBigIntType(), c.getNumberType(), c.getBooleanType(), c.getStringType()]
  const lookup = (n: ts.Node) => {
    if (!cache.has(n)) {
      const t = c.getTypeAtLocation(n)
      const i =
        !t || t.flags & (TypeFlags.Any | TypeFlags.Unknown | TypeFlags.Never)
          ? -1
          : base.findIndex((b) => c.isTypeAssignableTo(t, b))
      cache.set(n, primitives[i])
    }
    return cache.get(n)
  }
  return Object.assign(lookup, {
    isUnknown: (n: ts.Node) => !!((c.getTypeAtLocation(n)?.flags ?? 0) & TypeFlags.Unknown),
  })
}
type TypeOf = ReturnType<typeof types>
// Type assertions are erased at run time. Equality and truth tests must
// observe an actual null value rather than demand the asserted payload.
function runtimeValue(n: ts.Expression) {
  while (
    ts.isParenthesizedExpression(n) ||
    ts.isNonNullExpression(n) ||
    ts.isAsExpression(n) ||
    ts.isTypeAssertion(n) ||
    ts.isSatisfiesExpression(n)
  )
    n = n.expression
  return n
}
function operandType(n: ts.Expression, type: TypeOf) {
  // A string-keyed Record lookup has an explicit missing-key state in Core.
  // It must enter the collection model even when TS reports a scalar.
  if (ts.isElementAccessExpression(n) && type(n.argumentExpression) === 'string') return
  const t = type(n)
  if (
    t ||
    !ts.isIdentifier(n) ||
    !ts.isBinaryExpression(n.parent) ||
    !['===', '!=='].includes(n.parent.operatorToken.getText())
  )
    return t
  // A caught value may have TypeScript type unknown. Only specialize a
  // comparison against a literal. The actual Core sort must still agree.
  const other = n.parent.left === n ? n.parent.right : n.parent.left
  return literal(other) && type.isUnknown(n) ? type(other) : undefined
}
const literal = (n: ts.Node) =>
  ts.isNumericLiteral(n) ||
  ts.isBigIntLiteral(n) ||
  ts.isStringLiteral(n) ||
  ts.isNoSubstitutionTemplateLiteral(n) ||
  n.kind === ts.SyntaxKind.TrueKeyword ||
  n.kind === ts.SyntaxKind.FalseKeyword

// TypeScript supplies binding identity and the boundary types. Keep operations
// whose semantics involve a proof model (e.g. alias identity) outside scriptc.
function operation(n: ts.Expression, type: TypeOf) {
  if (literal(n)) return true
  if (ts.isPrefixUnaryExpression(n))
    return (
      n.operator === ts.SyntaxKind.MinusToken ||
      (n.operator === ts.SyntaxKind.ExclamationToken && !!type(runtimeValue(n.operand)))
    )
  if (ts.isConditionalExpression(n))
    return (
      !!type(runtimeValue(n.condition)) &&
      !!type(runtimeValue(n.whenTrue)) &&
      type(runtimeValue(n.whenTrue)) === type(runtimeValue(n.whenFalse))
    )
  if (!ts.isBinaryExpression(n)) return false
  switch (n.operatorToken.getText()) {
    case '===':
    case '!==': {
      const left = operandType(runtimeValue(n.left), type)
      return !!left && left === operandType(runtimeValue(n.right), type)
    }
    case '&&':
    case '||':
      return (
        !literal(runtimeValue(n.left)) &&
        type(runtimeValue(n.left)) === 'boolean' &&
        type(runtimeValue(n.right)) === 'boolean'
      )
    case '+':
      return type(n) !== 'string'
    case '-':
    case '*':
    case '/':
    case '%':
    case '<':
    case '<=':
    case '>':
    case '>=':
      return true
    default:
      return false
  }
}

// The store (frame, local or register) owns authorization and aliasing.
// scriptc supplies the calculation of the new value for every compound write.
export interface Write {
  site: ts.Expression
  target: ts.Expression
  rhs?: ts.Expression
  operator: string
}
export function writeOf(site: ts.Expression): Write | undefined {
  if (ts.isBinaryExpression(site)) {
    const operator = site.operatorToken.getText()
    if (['=', '+=', '-=', '*=', '/=', '%='].includes(operator))
      return { site, target: site.left, rhs: site.right, operator }
  } else if (ts.isPostfixUnaryExpression(site) || ts.isPrefixUnaryExpression(site)) {
    const operator = ts.tokenToString(site.operator)
    if (operator === '++' || operator === '--') return { site, target: site.operand, operator }
  }
}
function modification(write: Write, type: TypeOf): Region | undefined {
  const { site, target, rhs, operator } = write
  const t = type(target)
  if (operator === '=' || (t !== 'number' && t !== 'bigint')) return
  const params = [{ name: 'x', type: t }]
  if (rhs) params.push({ name: 'y', type: t })
  const code = ts.isPrefixUnaryExpression(site) ? operator + 'x' : 'x' + operator + (rhs ? 'y' : '')
  return { params, source: '{' + code + ';return x}', site: () => span(site) }
}

// Keep complete lexical scopes together. scriptc owns statement lowering,
// including control flow, destructuring, temporary locals and value updates.
// Only boundaries requiring another model or an external binding split a scope.
function lexical(fn: FunctionNode, c: Checker, type: TypeOf): Region | undefined {
  if (
    !fn.body ||
    !ts.isBlock(fn.body) ||
    fn.typeParameters?.length ||
    ('asteriskToken' in fn && fn.asteriskToken) ||
    fn.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)
  )
    return
  const params: Region['params'] = []
  const nullable = new Set<ts.Node>()
  for (const p of fn.parameters) {
    if (!ts.isIdentifier(p.name) || p.questionToken || p.initializer || p.dotDotDotToken) return
    const scalar = type(p.name)
    if (scalar) {
      params.push({ name: p.name.text, type: scalar })
      continue
    }
    if (!p.type) return
    // Only plain layouts can cross the compiler boundary. Generic,
    // structural and domain-constrained inputs need the enclosing model.
    try {
      const layout = parseSort(p.type, c)
      const description = parameterType(layout)
      if (!description) return
      if (typeof layout === 'object' && 'fields' in layout && layout.nullable) nullable.add(p)
      params.push({ name: p.name.text, type: description })
    } catch (e) {
      if (e instanceof Failure) return
      throw e
    }
  }
  const body = fn.body
  const signature = c.getSignatureFromDeclaration(fn)
  const result = signature && c.getReturnTypeOfSignature(signature)
  if (!result || result.flags & (TypeFlags.Void | TypeFlags.Never)) return
  const inside = (n: ts.Node) =>
    n.getSourceFile() === body.getSourceFile() && n.pos >= body.pos && n.end <= body.end
  function boundary(n: ts.Node): true | undefined {
    if (ts.isTypeNode(n)) return ts.isTypeReferenceNode(n) ? true : undefined
    if (ts.isIdentifier(n)) {
      const parent = n.parent
      if (
        (ts.isPropertyAccessExpression(parent) && parent.name === n) ||
        (ts.isBindingElement(parent) && parent.propertyName === n)
      )
        return
      const d = symbol(c, n)?.valueDeclaration?.resolve()
      if (!d || (!inside(d) && !fn.parameters.some((p) => p === d))) return true
      if (nullable.has(d)) {
        const x = ts.isPropertyAccessExpression(parent) && parent.questionDotToken ? parent : n
        if (
          !ts.isBinaryExpression(x.parent) ||
          x.parent.left !== x ||
          x.parent.operatorToken.getText() !== '??'
        )
          return true
      }
      return
    }
    if (ts.isPropertyAccessExpression(n) && type(n.expression)) return true
    if (
      ts.isSwitchStatement(n) &&
      (!n.caseBlock.clauses.some(ts.isDefaultClause) || type(n.expression) === 'bigint')
    )
      return true

    if (ts.isReturnStatement(n) && (!n.expression || !type(n.expression))) return true
    if (
      ts.isVariableDeclarationList(n) &&
      (!(n.flags & (ts.NodeFlags.Const | ts.NodeFlags.Let)) || n.flags & ts.NodeFlags.Using)
    )
      return true
    if (ts.isVariableDeclaration(n) && (!n.initializer || (ts.isIdentifier(n.name) && !type(n.name))))
      return true
    if (
      ts.isWhileStatement(n) ||
      ts.isForStatement(n) ||
      ts.isForOfStatement(n) ||
      ts.isDoStatement(n) ||
      ts.isTryStatement(n) ||
      ts.isThrowStatement(n) ||
      ts.isFunctionDeclaration(n)
    )
      return true
    if (
      ts.isExpression(n) &&
      !literal(n) &&
      !ts.isParenthesizedExpression(n) &&
      !ts.isPropertyAccessExpression(n)
    ) {
      const write = writeOf(n)
      if (write) {
        if (!ts.isIdentifier(write.target) || (write.rhs && !ts.isExpressionStatement(n.parent))) return true
      } else if (
        !operation(n, type) &&
        !(ts.isBinaryExpression(n) && nullable.size && n.operatorToken.getText() === '??')
      )
        return true
    }
    return n.forEachChild(boundary)
  }
  if (body.forEachChild(boundary)) return
  return { params, source: body.getText(), site: sourceMap(body) }
}

function sourceMap(node: ts.Node, tag?: ts.Node) {
  const sf = node.getSourceFile()
  const start = node.getStart(sf)
  return (from: number, to: number) => {
    if (tag || from < 0 || start + to > node.end) return span(tag ?? node)
    const { line, character } = sf.getLineAndCharacterOfPosition(start + from)
    return { file: sf.fileName, line: line + 1, column: character + 1, start: start + from, end: start + to }
  }
}

// Capture each read separately, even repeated reads of one binding. No
// pre-evaluation: the Core expression is substituted at the IR use site.
function fragment(node: ts.Expression, type: TypeOf, tag?: ts.Node) {
  const params: Region['params'] = []
  const inputs: ts.Expression[] = []
  const start = node.getStart()
  const text = node.getText().split('')
  function capture(x: ts.Expression): boolean {
    if (literal(x)) return true
    if (ts.isParenthesizedExpression(x)) return capture(x.expression)
    if (operation(x, type)) {
      // Compile the guard as a distinct input. Otherwise constant folding
      // can remove a branch and invalidate the one-use check for its reads.
      if (ts.isBinaryExpression(x)) {
        const lazy = ['&&', '||'].includes(x.operatorToken.getText())
        return (lazy ? input(x.left) : capture(x.left)) && capture(x.right)
      }
      if (ts.isConditionalExpression(x))
        return input(x.condition) && capture(x.whenTrue) && capture(x.whenFalse)
      if (ts.isPrefixUnaryExpression(x)) return capture(x.operand)
    }
    return input(x)
  }
  function input(x: ts.Expression) {
    const t = operandType(x, type)
    if (!t || params.length >= 4096) return false
    // Single UTF-16 names let us preserve every source offset.
    const name = String.fromCharCode(0x4e00 + params.length)
    const from = x.getStart() - start
    text.fill(' ', from, x.end - start)
    text[from] = name
    params.push({ name, type: t })
    inputs.push(x)
    return true
  }
  if (!capture(node)) return
  return { params, inputs, source: text.join(''), expression: true, site: sourceMap(node, tag) }
}

export async function compileBodies(
  roots: Target[],
  targets: Map<string, Target>,
  checker: Checker,
  options?: CompilerOptions,
): Promise<ScriptcBodies> {
  const pending = new Map<ts.Node, Region & { inputs?: ts.Expression[] }>()
  const seen = new Set<ts.Node>()
  const queue = new Set(roots)
  const typesByChecker = new Map<Checker, TypeOf>()
  function collect(root: ts.Node, c: Checker, tag?: ts.Node) {
    const type = typesByChecker.get(c) ?? types(c)
    typesByChecker.set(c, type)
    function visit(n: ts.Node) {
      if (seen.has(n) || ts.isTypeNode(n)) return
      seen.add(n)
      if (ts.isIdentifier(n)) {
        const d = symbol(c, n)?.valueDeclaration?.resolve()
        if (!d || d.getSourceFile().isDeclarationFile) return
        if (ts.isFunctionDeclaration(d)) {
          const target = targets.get(keyOf(d))
          if (target) queue.add(target)
        } else if (ts.isVariableDeclaration(d) && d.initializer && ts.isSourceFile(d.parent.parent.parent))
          visit(d.initializer)
        else if (ts.isClassDeclaration(d)) visit(d)
        return
      }
      if (
        c === checker &&
        (ts.isArrowFunction(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)) &&
        n.body &&
        ts.isBlock(n.body)
      ) {
        const whole = lexical(n, c, type)
        if (whole) {
          pending.set(n.body, whole)
          return
        }
      }
      if (ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n)) {
        for (const s of n.getSourceFile().statements)
          if (ts.isFunctionDeclaration(s) && s.name?.text === options?.jsxFactory) {
            const target = targets.get(keyOf(s))
            if (target) queue.add(target)
          }
      }
      if (
        ts.isExpression(n) &&
        (ts.isExpressionStatement(n.parent) || (ts.isForStatement(n.parent) && n === n.parent.incrementor))
      ) {
        const write = writeOf(n)
        const update = write && modification(write, type)
        if (update) pending.set(n, update)
      }
      if (ts.isExpression(n) && operation(n, type)) {
        const region = fragment(n, type, tag)
        if (region) {
          pending.set(n, region)
          region.inputs.forEach(visit)
          // A guarded recursive definition is also consumed as separate
          // guard, base case and register expressions by recurrence analysis.
          if (ts.isReturnStatement(n.parent) && region.inputs.some(ts.isCallExpression)) {
            const next = ts.isConditionalExpression(n) ? n.whenFalse : n
            if (ts.isConditionalExpression(n)) {
              visit(n.condition)
              visit(n.whenTrue)
            }
            if (ts.isBinaryExpression(next)) visit(next.left)
          }
          return
        }
      }
      n.forEachChild(visit)
    }
    visit(root)
  }
  const type = types(checker)
  typesByChecker.set(checker, type)
  for (const { fn, tags, error, invalid } of queue) {
    if (error || invalid || !ts.isFunctionDeclaration(fn) || !fn.body) continue
    const whole =
      !tags.some((t) => ['assert', 'invariant', 'decreases', 'modifies'].includes(t.tag)) &&
      lexical(fn, checker, type)
    if (whole) pending.set(fn.body, whole)
    else collect(fn.body, checker)
    for (const tag of tags) if (tag.expr && tag.checker) collect(tag.expr, tag.checker, tag.node)
  }
  const results = await compileRegions([...pending.values()])
  const out: ScriptcBodies = new Map()
  let i = 0
  for (const [node, { inputs }] of pending) {
    const result = results[i++]
    out.set(
      node,
      result instanceof Error ? new Failure(node, result.name, result.message) : { ...result, inputs },
    )
  }
  return out
}
