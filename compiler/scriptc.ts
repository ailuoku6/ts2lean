import * as ts from 'typescript/unstable/ast'
import { TypeFlags, type Checker, type CompilerOptions } from 'typescript/unstable/sync'
import { Failure, keyOf } from './project.js'
import type { FunctionNode, Target } from './types.js'
import { standard } from './builtins.js'
import { parseSort, withUndefined } from './data.js'
import { parameterType, type ScalarBody } from './scriptc-ir.js'
import { compileRegions, type Region } from './compiler.js'
import { span, symbol } from './bind.js'

type Links = { inputs?: ts.Expression[]; imports?: Target[] }
export type CompiledRegion = (ScalarBody & Links) | Failure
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
    hasScalarPayload(n: ts.Node) {
      const t = c.getTypeAtLocation(n)
      const value = t && c.getNonNullableType(t)
      return (
        value &&
        !(value.flags & (TypeFlags.Any | TypeFlags.Never | TypeFlags.Unknown)) &&
        base.some((b) => c.isTypeAssignableTo(value, b))
      )
    },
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
  // Fragment inputs have no state. An update needs an authorized store,
  // and nullable/opaque operands must keep their own model until observed.
  if (ts.isAssignmentOperator(n.operatorToken.kind)) return false
  const op = n.operatorToken.getText()
  const left = runtimeValue(n.left)
  const right = runtimeValue(n.right)
  if (op === '===' || op === '!==') {
    const t = operandType(left, type)
    return !!t && t === operandType(right, type)
  }
  if (op === '&&' || op === '||')
    return !literal(left) && type(left) === 'boolean' && type(right) === 'boolean'
  if (op === '??' || op === '==' || op === '!=' || op === ',' || type(n) === 'string') return false
  return !!type(n) && !!type(n.left) && !!type(n.right)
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
function lexical(
  fn: FunctionNode,
  c: Checker,
  type: TypeOf,
  targets: Map<string, Target>,
  bounded: boolean,
): (Region & Links) | undefined {
  if (
    !fn.body ||
    fn.typeParameters?.length ||
    ('asteriskToken' in fn && fn.asteriskToken) ||
    fn.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)
  )
    return
  const params: Region['params'] = []
  for (const p of fn.parameters) {
    if (!ts.isIdentifier(p.name) || p.initializer || p.dotDotDotToken) return
    let description: string | undefined = type(p.name)
    if (!description || p.questionToken) {
      if (!p.type) return
      try {
        const s = parseSort(p.type, c)
        description = parameterType(p.questionToken ? withUndefined(s, p) : s)
      } catch (e) {
        if (e instanceof Failure) return
        throw e
      }
    }
    if (!description) return
    params.push({ name: p.name.text, type: description })
  }
  const body = fn.body
  const signature = c.getSignatureFromDeclaration(fn)
  const result = signature && c.getReturnTypeOfSignature(signature)
  if (!result || result.flags & (TypeFlags.Void | TypeFlags.Never | TypeFlags.Any | TypeFlags.Unknown)) return
  const inside = (n: ts.Node) =>
    n.getSourceFile() === body.getSourceFile() && n.pos >= body.pos && n.end <= body.end
  // Bind named dependencies by declaration, never by matching their spelling
  // against a runtime intrinsic. Pass their signatures to the compiler; the
  // actual implementation and all its obligations are linked at Core creation.
  const imports = new Map<string, Target>()
  function link(n: ts.Identifier, call: ts.CallExpression): boolean {
    if (call.typeArguments || call.questionDotToken || call.flags & ts.NodeFlags.OptionalChain) return false
    const d = symbol(c, n)?.valueDeclaration?.resolve()
    const target = d && targets.get(keyOf(d))
    if (
      !target ||
      !d ||
      d === fn ||
      !ts.isFunctionDeclaration(d) ||
      !d.body ||
      d.typeParameters ||
      (bounded && d.type && d.body.statements.length === 1) ||
      d.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) ||
      d.parameters.length !== call.arguments.length ||
      call.arguments.some(ts.isSpreadElement)
    )
      return false
    const ret = type(call)
    if (
      !ret ||
      d.parameters.some((p) => !type(p.name) || p.initializer || p.questionToken || p.dotDotDotToken)
    )
      return false
    if (imports.has(n.text)) return imports.get(n.text) === target
    if (params.some((p) => p.name === n.text)) return false
    imports.set(n.text, target)
    params.push({
      name: n.text,
      type: '(' + d.parameters.map((p, i) => 'p' + i + ':' + type(p.name)).join(',') + ')=>' + ret,
    })
    return true
  }
  // In a test, scriptc can compile mixed operands directly to boolean
  // control flow. In a value context JS may instead return either operand.
  function testPosition(n: ts.Expression): boolean {
    const p = n.parent
    if (
      ts.isParenthesizedExpression(p) ||
      (ts.isBinaryExpression(p) && ['&&', '||'].includes(p.operatorToken.getText()))
    )
      return testPosition(p)
    return (
      ((ts.isIfStatement(p) || ts.isWhileStatement(p)) && p.expression === n) ||
      ((ts.isConditionalExpression(p) || ts.isForStatement(p)) && p.condition === n) ||
      (ts.isPrefixUnaryExpression(p) && p.operator === ts.SyntaxKind.ExclamationToken)
    )
  }
  function record(n: ts.Expression) {
    return (
      ts.isObjectLiteralExpression(n) &&
      n.properties.length > 0 &&
      n.properties.length <= 32 &&
      n.properties.every(
        (p) =>
          (ts.isPropertyAssignment(p) || ts.isShorthandPropertyAssignment(p)) &&
          ts.isIdentifier(p.name) &&
          p.name.text !== '__proto__' &&
          type(ts.isPropertyAssignment(p) ? p.initializer : p.name),
      )
    )
  }
  // Select by model boundaries. The opcode inventory and all computations
  // belong to the IR reader, not an AST whitelist for closed functions.
  function boundary(n: ts.Node): true | undefined {
    if (ts.isTypeNode(n)) return ts.isTypeReferenceNode(n) ? true : undefined
    if (ts.isIdentifier(n)) {
      const parent = n.parent
      if (
        (ts.isPropertyAssignment(parent) && parent.name === n) ||
        (ts.isPropertyAccessExpression(parent) && parent.name === n) ||
        (ts.isBindingElement(parent) && parent.propertyName === n)
      )
        return
      if (
        n.text === 'Math' &&
        ts.isPropertyAccessExpression(parent) &&
        standard(c, n) &&
        standard(c, parent.name)
      )
        return
      const d = symbol(c, n)?.valueDeclaration?.resolve()
      if (!d && n.text === 'undefined') return
      if (d && (inside(d) || fn.parameters.some((p) => p === d))) return
      if (ts.isCallExpression(parent) && parent.expression === n && link(n, parent)) return
      return true
    }
    if (ts.isCallExpression(n)) {
      const callee = n.expression
      if (
        !ts.isIdentifier(callee) &&
        !(
          ts.isPropertyAccessExpression(callee) &&
          ts.isIdentifier(callee.expression) &&
          callee.expression.text === 'Math' &&
          standard(c, callee.expression) &&
          ['min', 'max', 'abs'].includes(callee.name.text) &&
          n.arguments.length &&
          (callee.name.text !== 'abs' || n.arguments.length === 1) &&
          !n.arguments.some(ts.isSpreadElement)
        )
      )
        return true
    }
    if (
      ts.isVariableDeclarationList(n) &&
      (!(n.flags & (ts.NodeFlags.Const | ts.NodeFlags.Let)) || n.flags & ts.NodeFlags.Using)
    )
      return true
    if (ts.isVariableDeclaration(n) && (!n.initializer || (ts.isIdentifier(n.name) && !type(n.name))))
      return true
    if (ts.isReturnStatement(n) && (!n.expression || (!type(n.expression) && !record(n.expression))))
      return true
    if (ts.isSwitchStatement(n) && type(n.expression) === 'bigint') return true
    if ((ts.isWhileStatement(n) || ts.isForStatement(n)) && !bounded) return true
    if (
      ts.isForOfStatement(n) ||
      ts.isDoStatement(n) ||
      ts.isFunctionDeclaration(n) ||
      ts.isArrowFunction(n) ||
      ts.isFunctionExpression(n) ||
      (ts.isCatchClause(n) && n.variableDeclaration) ||
      ts.isLabeledStatement(n)
    )
      return true
    if (ts.isExpression(n)) {
      if (
        ts.isNonNullExpression(n) ||
        ts.isAsExpression(n) ||
        ts.isTypeAssertion(n) ||
        ts.isSatisfiesExpression(n) ||
        ts.isElementAccessExpression(n) ||
        ts.isNewExpression(n) ||
        (ts.isObjectLiteralExpression(n) && (!ts.isReturnStatement(n.parent) || !record(n))) ||
        ts.isArrayLiteralExpression(n) ||
        n.kind === ts.SyntaxKind.ThisKeyword ||
        ts.isJsxElement(n) ||
        ts.isJsxSelfClosingElement(n)
      )
        return true
      const write = writeOf(n)
      // Expression callbacks also serve as pure functions for unbounded
      // collection proofs. Keep updates out of that representation.
      if (
        !ts.isBlock(body) &&
        (write || (ts.isBinaryExpression(n) && ts.isAssignmentOperator(n.operatorToken.kind)))
      )
        return true
      if (
        write &&
        (!ts.isIdentifier(write.target) ||
          (write.rhs && !ts.isExpressionStatement(n.parent) && !ts.isForStatement(n.parent)))
      )
        return true
      if (ts.isBinaryExpression(n)) {
        const op = n.operatorToken.getText()
        if ((op === '||' || op === '&&') && type(n.left) === 'bigint' && !testPosition(n)) return true
        if (
          ['==', '!='].includes(op) &&
          ![n.left, n.right].some(
            (v) =>
              v.kind === ts.SyntaxKind.NullKeyword ||
              (ts.isIdentifier(v) && v.text === 'undefined' && !symbol(c, v)?.valueDeclaration),
          )
        )
          return true
        if (op === '+' && type(n) === 'string' && !ts.isStringLiteral(n.right)) return true
        if (
          ['===', '!=='].includes(op) &&
          !type(n.left) &&
          !type(n.right) &&
          !type.hasScalarPayload(n.left) &&
          ![n.left, n.right].some(
            (x) => x.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(x) && x.text === 'undefined'),
          )
        )
          return true
      }
    }
    return n.forEachChild(boundary)
  }
  const expression = !ts.isBlock(body)
  if (expression && !type(body)) return
  if (boundary(body)) return
  return { params, expression, source: body.getText(), site: sourceMap(body), imports: [...imports.values()] }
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
  policy: {
    unroll?: number
    trace?: boolean
    boundedTargets?: ReadonlySet<Target>
  } = {},
): Promise<ScriptcBodies> {
  const { unroll, trace, boundedTargets } = policy
  const pending = new Map<ts.Node, Region & Links>()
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
        n.body
      ) {
        const whole = lexical(n, c, type, targets, unroll !== undefined)
        if (whole) {
          pending.set(n.body, whole)
          whole.imports?.forEach((t) => queue.add(t))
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
  for (const target of queue) {
    const { fn, tags, error, invalid } = target
    if (error || invalid || !ts.isFunctionDeclaration(fn) || !fn.body) continue
    const whole =
      !tags.some((t) => ['assert', 'invariant', 'decreases', 'modifies'].includes(t.tag)) &&
      lexical(fn, checker, type, targets, unroll !== undefined || !!boundedTargets?.has(target))
    if (whole) {
      pending.set(fn.body, whole)
      whole.imports?.forEach((t) => queue.add(t))
    }
    if (!whole || trace) collect(fn.body, checker)
    for (const tag of tags) if (tag.expr && tag.checker) collect(tag.expr, tag.checker, tag.node)
  }
  const results = await compileRegions([...pending.values()])
  const out: ScriptcBodies = new Map()
  let i = 0
  for (const [node, { inputs, imports }] of pending) {
    const result = results[i++]
    out.set(
      node,
      result instanceof Error
        ? new Failure(node, result.name, result.message)
        : { ...result, inputs, imports },
    )
  }
  return out
}
