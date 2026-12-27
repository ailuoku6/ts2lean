import type { ProductBound } from './rules.js'
import { lowerPage } from './rule-page.js'
import { buildPolicy, type BoundRule, type Policy } from './rule-ir.js'
import * as ts from 'typescript/unstable/ast'
import { TypeFlags, type Checker } from 'typescript/unstable/sync'
import { createHash } from 'node:crypto'
import { dirname, relative } from 'node:path'
import { at, Failure, intrinsic, keyOf, requireModel as need } from './project.js'
import { parameters, symbol } from './values.js'
import type { Tag, Target } from './types.js'
import type { Deduction } from './deduction.js'
import type { Source } from './public-types.js'
import { generateProofs } from './certificate-lean.js'

import { localHeap, type Access } from './certificate-heap.js'
import { data, domain, num, parseSort, same, type Sort } from './certificate-data.js'
export type { Sort }

export type Term = { sort: Sort } & (
  | { kind: 'literal' | 'variable'; text: string }
  | { kind: 'region'; ops: Access[]; body: Term; external: boolean }
  | { kind: 'domain'; predicates: string[] }
  | { kind: 'record' | 'array'; values: Term[] }
  | { kind: 'field'; a: Term; i: number }
  | { kind: 'length'; a: Term }
  | { kind: 'read'; a: Term; index: Term }
  | { kind: 'settle'; a: Term; name: string; yes: Term; no: Term }
  | { kind: 'binary'; op: string; a: Term; b: Term }
  | { kind: 'if'; test: Term; yes: Term; no: Term }
  | { kind: 'let'; name: string; arg: Term; body: Term }
  | { kind: 'call'; callee: string; args: Term[] }
)
export interface Iteration {
  kind: 'tail' | 'while'
  start: Term
  guard: Term
  inv: Term
  step: Term
  rank: Term
  exit: Term
}
export interface Definition {
  products?: readonly ProductBound[]
  policy?: Policy
  events?: Source[]
  mappingIndices?: number[]
  iteration?: Iteration
  seed?: Term
  id: string
  key: string
  source: Source
  sha256: string
  args: Sort[]
  pre: Term
  body: Term
  posts: { source: Source; term: Term }[]
}
export interface Certified extends Deduction {
  program: Definition[]
}
export const sha256 = (text: string) => createHash('sha256').update(text).digest('hex')
const flag = (b: boolean): Term => ({ kind: 'literal', sort: 'Bool', text: String(b) })
const variable = (text: string, sort: Sort): Term => ({ kind: 'variable', text, sort })
type Scope = Map<string, Term>
function expect(t: Term, sort: Sort, n: ts.Node) {
  need(same(t.sort, sort), n, 'Expected ' + sort + ' in certified expression')
  return t
}
function branch(test: Term, yes: Term, no: Term, n: ts.Node): Term {
  expect(test, 'Bool', n)
  expect(no, yes.sort, n)
  return { kind: 'if', sort: yes.sort, test, yes, no }
}

// Resolve every edge against the checker belonging to that expression. Contract
// nodes belong to a virtual program, so join on the original file and position.
export function certify(
  root: Target,
  checker: Checker,
  targets: Map<string, Target>,
  config: string,
  proofs: Map<string, string>,
  resources: Record<string, string> = {},
  binding?: BoundRule,
): Certified {
  const manifest = binding?.rule.kind === 'contract' ? binding.rule : undefined
  if (manifest?.resources) {
    need(
      !Object.keys(resources).length,
      root.fn,
      'Choose manifest resources or command resources',
      'INVALID_CONTRACT',
    )
    resources = Object.fromEntries(manifest.resources.map((p) => [p.acquire, p.release]))
  }
  const done = new Map<string, Definition>()
  const visiting = new Set<string>()
  let budget = 4096
  function visit(t: Target): Definition {
    const fn = t.fn,
      key = keyOf(fn)
    const found = done.get(key)
    if (found) return found
    need(!visiting.has(key), fn, 'Recursive calls cannot be certified', 'CERTIFICATE_CYCLE')
    need(
      visiting.size < 32 && done.size + visiting.size < 128,
      fn,
      'Certificate graph too large',
      'EXPANSION_LIMIT',
    )
    visiting.add(key)
    need(!t.invalid, fn, t.invalid ?? 'Invalid contract', 'INVALID_CONTRACT')
    need(
      !t.error && ts.isFunctionDeclaration(fn) && fn.body && fn.name,
      fn,
      t.error ?? 'Expected a named implementation',
    )
    for (const tag of t.tags)
      need(
        ['requires', 'prove', 'initial', 'invariant', 'decreases'].includes(tag.tag) ||
          (['lemma', 'pure'].includes(tag.tag) && !tag.text),
        tag.node,
        'Unsupported certificate annotation',
      )
    if (!t.tags.length) {
      function inline(n: ts.Node) {
        need(
          !ts
            .getJSDocTags(n)
            .some((tag) =>
              ['assert', 'invariant', 'decreases', 'prove', 'requires', 'pure', 'modifies', 'lemma'].includes(
                tag.tagName.text,
              ),
            ),
          n,
          'Inline annotations need an explicit certified contract',
        )
        n.forEachChild(inline)
      }
      fn.body.forEachChild(inline)
    }
    const scope: Scope = new Map()
    const asyncFn = fn.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) ?? false
    if (binding)
      need(!asyncFn && !fn.typeParameters?.length, fn, 'Use synchronous named functions in rule graphs')
    const args = parameters(fn, asyncFn).map((name, i): Sort => {
      const p = fn.parameters[i]
      need(p.type && !p.questionToken && !scope.has(name), p, 'Expected explicit required parameter type')
      const sort = parseSort(p.type, checker)
      scope.set(name, variable('x' + i, sort))
      return sort
    })
    const sf = fn.getSourceFile()
    const label = relative(dirname(config), sf.fileName).replaceAll('\\', '/') + '#' + fn.name.text
    let serial = 0
    function expr(n: ts.Expression, env: Scope, c: Checker): Term {
      need(--budget >= 0, n, 'Certificate expression budget exceeded', 'EXPANSION_LIMIT')
      const go = (e: ts.Expression) => expr(e, env, c)
      if (ts.isParenthesizedExpression(n)) return go(n.expression)
      if (ts.isIdentifier(n)) {
        const v = env.get(n.text)
        need(v, n, 'Unbound or external value ' + n.text)
        return v
      }
      const structured = data(n, go)
      if (structured) return structured
      if (ts.isNumericLiteral(n)) {
        const value = Number(n.text)
        need(Number.isSafeInteger(value), n, 'Number literals must be safe integers')
        return { kind: 'literal', sort: 'Number', text: String(value) }
      }
      if (ts.isBigIntLiteral(n)) {
        need(n.text.length < 1024, n, 'Integer literal too large', 'EXPANSION_LIMIT')
        return {
          kind: 'literal',
          sort: 'Int',
          text: BigInt(n.text.replaceAll('_', '').slice(0, -1)).toString(),
        }
      }
      if (n.kind === ts.SyntaxKind.TrueKeyword || n.kind === ts.SyntaxKind.FalseKeyword)
        return flag(n.kind === ts.SyntaxKind.TrueKeyword)
      if (ts.isPrefixUnaryExpression(n)) {
        const a = go(n.operand)
        if (n.operator === ts.SyntaxKind.ExclamationToken) return branch(a, flag(false), flag(true), n)
        need(n.operator === ts.SyntaxKind.MinusToken, n, 'Unsupported unary operator')
        need(num(a.sort), n, 'Expected integer')
        return {
          kind: 'binary',
          sort: a.sort,
          op: '-',
          a: { kind: 'literal', sort: a.sort, text: '0' },
          b: a,
        }
      }
      if (ts.isConditionalExpression(n)) return branch(go(n.condition), go(n.whenTrue), go(n.whenFalse), n)
      if (ts.isBinaryExpression(n)) {
        const a = go(n.left),
          b = go(n.right),
          op = n.operatorToken.getText()
        if (op === '&&') return branch(a, b, flag(false), n)
        if (op === '||') return branch(a, flag(true), b, n)
        expect(b, a.sort, n)
        const arithmetic = ['+', '-', '*', '/', '%'].includes(op)
        need(
          (typeof a.sort === 'string' && ['===', '!=='].includes(op)) ||
            (num(a.sort) && (arithmetic || ['<', '<=', '>', '>='].includes(op))),
          n,
          'Unsupported certificate operator ' + op,
        )
        return { kind: 'binary', op, a, b, sort: arithmetic ? a.sort : 'Bool' }
      }
      if (ts.isCallExpression(n)) {
        const callee = n.expression
        const namespace =
          ts.isPropertyAccessExpression(callee) &&
          ts.isIdentifier(callee.expression) &&
          c.getSymbolAtLocation(callee.expression)?.declarations?.some((ref) => {
            const d = ref.resolve()
            return d && ts.isNamespaceImport(d)
          })
        need(
          !n.typeArguments &&
            !(n.flags & ts.NodeFlags.OptionalChain) &&
            (ts.isIdentifier(callee) || namespace),
          n,
          'Use a direct named function or imported alias',
        )
        const actual = n.arguments.map(go)
        if (ts.isIdentifier(callee) && intrinsic(callee, c)) {
          need(
            actual.length === 2 && ['implies', 'iff', 'equal'].includes(callee.text),
            n,
            'Unsupported logical operator',
          )
          const [a, b] = actual
          if (callee.text === 'implies') return branch(a, b, flag(true), n)
          need(typeof a.sort === 'string', n, 'Only scalar equality')
          if (callee.text === 'iff') expect(a, 'Bool', n)
          return { kind: 'binary', op: '===', a, b: expect(b, a.sort, n), sort: 'Bool' }
        }
        const decl = symbol(
          c,
          ts.isPropertyAccessExpression(callee) ? callee.name : callee,
        )?.valueDeclaration?.resolve()
        const target = decl && targets.get(keyOf(decl))
        need(target, n, 'Call needs a named top-level source implementation', 'CERTIFICATE_DEPENDENCY')
        need(
          !(target.fn as ts.FunctionDeclaration).modifiers?.some(
            (m) => m.kind === ts.SyntaxKind.AsyncKeyword,
          ),
          n,
          'No implicit async calls',
        )
        const child = visit(target)
        need(child.args.length === actual.length, n, 'Arity mismatch')
        actual.forEach((a, i) => expect(a, child.args[i], n))
        return { kind: 'call', callee: child.id, args: actual, sort: child.body.sort }
      }
      throw new Failure(n, 'UNSUPPORTED_EXPRESSION', 'Unsupported certified expression')
    }
    // A local declaration shadows its outer name for the entire block (TDZ).
    // Reject shadowing. Each assignment introduces a fresh, strict local binding.
    function block(
      stmts: readonly ts.Statement[],
      outer: Scope,
      depth = 0,
      mutable = new Set<string>(),
    ): Term {
      need(
        depth < 128 && stmts.length <= 256 && --budget >= 0,
        fn,
        'Certificate block too large',
        'EXPANSION_LIMIT',
      )
      const env = new Map(outer)
      const locals = new Set<string>()
      for (const st of stmts)
        if (ts.isVariableStatement(st))
          for (const d of st.declarationList.declarations) {
            need(
              ts.isIdentifier(d.name) && !outer.has(d.name.text) && !locals.has(d.name.text),
              d,
              'Use unique local names without shadowing',
            )
            locals.add(d.name.text)
          }
      const binds: { name: string; arg: Term }[] = []
      function bind(name: string, arg: Term) {
        const id = 'v' + serial++
        env.set(name, variable(id, arg.sort))
        binds.push({ name: id, arg })
      }
      const finish = (body: Term) =>
        binds.reduceRight<Term>((body, b) => ({ kind: 'let', sort: body.sort, ...b, body }), body)
      for (const [i, st] of stmts.entries()) {
        const last = i === stmts.length - 1
        if (ts.isVariableStatement(st)) {
          const list = st.declarationList
          need(
            list.flags & (ts.NodeFlags.Const | ts.NodeFlags.Let) && !(list.flags & ts.NodeFlags.Using),
            st,
            'Use const or let in a certified function',
          )
          for (const d of list.declarations) {
            need(ts.isIdentifier(d.name) && d.initializer, d, 'Expected a const initializer')
            bind(d.name.text, expr(d.initializer, env, checker))
            if (list.flags & ts.NodeFlags.Let) mutable.add(d.name.text)
          }
        } else if (ts.isExpressionStatement(st) && ts.isBinaryExpression(st.expression)) {
          const { left, right, operatorToken } = st.expression,
            op = operatorToken.getText()
          need(
            ts.isIdentifier(left) && mutable.has(left.text) && ['=', '+=', '-=', '*='].includes(op),
            st,
            'Only assignments to local let variables are certified',
          )
          const a = env.get(left.text)!,
            b = expect(expr(right, env, checker), a.sort, right)
          if (op === '=') bind(left.text, b)
          else {
            need(num(a.sort), st, 'Expected numeric assignment')
            bind(left.text, { kind: 'binary', sort: a.sort, op: op[0], a, b })
          }
        } else if (ts.isReturnStatement(st) && st.expression && last) {
          return finish(expr(st.expression, env, checker))
        } else if (ts.isIfStatement(st)) {
          const arm = (s: ts.Statement) =>
            block(ts.isBlock(s) ? s.statements : [s], env, depth + 1, new Set(mutable))
          need(
            st.elseStatement ? last : !last,
            st,
            'Both branches must return, or follow an early return with its fallback',
          )
          return finish(
            branch(
              expr(st.expression, env, checker),
              arm(st.thenStatement),
              st.elseStatement
                ? arm(st.elseStatement)
                : block(stmts.slice(i + 1), env, depth + 1, new Set(mutable)),
              st,
            ),
          )
        } else
          throw new Failure(
            st,
            'UNSUPPORTED_CONTROL_FLOW',
            'Expected local binding, assignment, returning if or terminal return',
          )
      }
      throw new Failure(fn, 'UNSUPPORTED_CONTROL_FLOW', 'Missing terminal return')
    }
    function contract(tag: Tag, result?: Sort): Term {
      const n = tag.expr!
      try {
        if (!result) return expect(expr(n, scope, tag.checker!), 'Bool', tag.node)
        need(
          ts.isArrowFunction(n) &&
            !n.modifiers?.length &&
            !n.typeParameters?.length &&
            n.parameters.length === 1 &&
            !ts.isBlock(n.body),
          tag.node,
          'Expected a single postcondition binder',
          'INVALID_CONTRACT',
        )
        const [name] = parameters(n)
        need(!scope.has(name), tag.node, 'Postcondition shadows input', 'INVALID_CONTRACT')
        return expect(
          expr(n.body, new Map(scope).set(name, variable('result', result)), tag.checker!),
          'Bool',
          tag.node,
        )
      } catch (e) {
        if (
          e instanceof Failure &&
          e.source.file === sf.fileName &&
          e.source.line > sf.getLineAndCharacterOfPosition(sf.text.length).line + 1
        )
          e.source = at(tag.node)
        throw e
      }
    }
    let pre = t.tags
      .filter((x) => x.tag === 'requires')
      .map((x) => contract(x))
      .reduceRight((b, a) => branch(a, b, flag(false), fn), flag(true))
    const predicates = args.flatMap((a, i) => domain(a, 'x' + i))
    if (predicates.length) pre = branch({ kind: 'domain', sort: 'Bool', predicates }, pre, flag(false), fn)
    function implementation(stmts: readonly ts.Statement[]): Term {
      const st = stmts[0]
      if (stmts.length !== 1 || !ts.isTryStatement(st)) return block(stmts, scope)
      need(
        st.catchClause && !st.catchClause.variableDeclaration && !st.finallyBlock,
        st,
        'Use catch without a binding and no finally',
      )
      const failed = block(st.catchClause.block.statements, scope)
      const [first, ...rest] = st.tryBlock.statements
      need(first, st, 'Expected await or conditional throw')
      if (ts.isIfStatement(first)) {
        const arm = first.thenStatement
        const thrown = ts.isBlock(arm) && arm.statements.length === 1 ? arm.statements[0] : arm
        need(
          !first.elseStatement && ts.isThrowStatement(thrown) && thrown.expression,
          first,
          'Expected guarded throw',
        )
        const arg = expr(thrown.expression, scope, checker)
        return branch(
          expr(first.expression, scope, checker),
          { kind: 'let', arg, name: 'discarded', sort: failed.sort, body: failed },
          block(rest, scope),
          first,
        )
      }
      need(asyncFn, first, 'Await requires async')
      const binding =
        ts.isVariableStatement(first) &&
        first.declarationList.flags & ts.NodeFlags.Const &&
        first.declarationList.declarations.length === 1 &&
        !(first.declarationList.flags & ts.NodeFlags.Using)
          ? first.declarationList.declarations[0]
          : undefined
      const value = binding
        ? binding.initializer
        : ts.isReturnStatement(first) && !rest.length
          ? first.expression
          : undefined
      need(
        value && ts.isAwaitExpression(value) && ts.isIdentifier(value.expression),
        first,
        'Expected direct await of Promise input',
      )
      const a = expr(value.expression, scope, checker)
      need(typeof a.sort === 'object' && 'promise' in a.sort, first, 'Expected Promise input')
      const payload = variable('payload', a.sort.promise)
      let yes = payload
      if (binding) {
        need(
          ts.isIdentifier(binding.name) && !scope.has(binding.name.text),
          binding,
          'Expected unique binding',
        )
        yes = block(rest, new Map(scope).set(binding.name.text, payload))
      }
      expect(failed, yes.sort, first)
      return { kind: 'settle', a, name: 'payload', yes, no: failed, sort: yes.sort }
    }
    const stmts = fn.body.statements
    const [init, loop, ret] = stmts
    let iteration: Iteration | undefined
    const invariants = t.tags.filter((x) => x.tag === 'invariant')
    const ranks = t.tags.filter((x) => x.tag === 'decreases')
    // Recognize a single evolving register with immutable outer inputs.
    // The claimed equality supplies only a candidate closed form. Lean must
    // prove it from initialization, each source step and every reachable exit.
    if (loop && ts.isWhileStatement(loop)) {
      need(
        t === root &&
          stmts.length === 3 &&
          ts.isVariableStatement(init) &&
          init.declarationList.flags & ts.NodeFlags.Let &&
          init.declarationList.declarations.length === 1 &&
          ts.isReturnStatement(ret) &&
          ret.expression &&
          invariants.length &&
          ranks.length === 1,
        loop,
        'Expected let, annotated while and return',
      )
      const local = init.declarationList.declarations[0]
      need(
        ts.isIdentifier(local.name) && local.initializer && !scope.has(local.name.text),
        local,
        'Expected one initialized loop variable',
      )
      const start = expr(local.initializer, scope, checker)
      need(num(start.sort), local, 'Integer loop register required')
      const cell = variable('state', start.sort)
      const context = new Map(scope).set(local.name.text, cell)
      const body = loop.statement
      const update = ts.isBlock(body) && body.statements.length === 1 ? body.statements[0] : body
      need(
        ts.isExpressionStatement(update) && ts.isBinaryExpression(update.expression),
        body,
        'Expected one loop assignment',
      )
      const { left, operatorToken, right } = update.expression
      const op = operatorToken.getText()
      need(
        ts.isIdentifier(left) && left.text === local.name.text && ['=', '+=', '-='].includes(op),
        update,
        'Only update the loop register',
      )
      const rhs = expect(expr(right, context, checker), cell.sort, right)
      const step: Term = op === '=' ? rhs : { kind: 'binary', a: cell, b: rhs, op: op[0], sort: cell.sort }
      const inv = invariants
        .map((tag) => expect(expr(tag.expr!, context, tag.checker!), 'Bool', tag.node))
        .reduceRight((b, a) => branch(a, b, flag(false), loop), flag(true))
      const rank = expr(ranks[0].expr!, context, ranks[0].checker!)
      need(num(rank.sort), loop, 'Expected an integral rank')
      iteration = {
        kind: 'while',
        start,
        inv,
        rank,
        step,
        guard: expect(expr(loop.expression, context, checker), 'Bool', loop),
        exit: expr(ret.expression, context, checker),
      }
    } else if (
      init &&
      ts.isIfStatement(init) &&
      stmts.length === 2 &&
      ts.isReturnStatement(loop) &&
      loop.expression &&
      ts.isCallExpression(loop.expression) &&
      symbol(checker, loop.expression.expression)?.valueDeclaration?.resolve() === fn &&
      ts.isIdentifier(loop.expression.expression) &&
      loop.expression.expression.text === fn.name.text
    ) {
      const call = loop.expression
      const base = init.thenStatement
      const stop = ts.isBlock(base) && base.statements.length === 1 ? base.statements[0] : base
      need(
        t === root &&
          args.length === 1 &&
          num(args[0]) &&
          call.arguments.length === 1 &&
          !init.elseStatement &&
          ts.isReturnStatement(stop) &&
          stop.expression &&
          !asyncFn &&
          !ranks.length &&
          !invariants.length,
        fn,
        'Single-argument tail recurrence required',
      )
      const start = variable('x0', args[0]),
        rank = variable('state', args[0])
      const context = new Map([[fn.parameters[0].name.getText(), rank]])
      const inv = t.tags
        .filter((x) => x.tag === 'requires')
        .map((tag) => expect(expr(tag.expr!, context, tag.checker!), 'Bool', tag.node))
        .reduceRight((b, a) => branch(a, b, flag(false), fn), flag(true))
      iteration = {
        kind: 'tail',
        start,
        rank,
        inv,
        step: expect(expr(call.arguments[0], context, checker), args[0], call),
        guard: branch(expr(init.expression, context, checker), flag(false), flag(true), init),
        exit: expr(stop.expression, context, checker),
      }
    } else need(!invariants.length && !ranks.length, fn, 'Unexpected loop contracts')
    function summary(it: Iteration): Term {
      const tag = t.tags.find((x) => x.tag === 'prove')
      const n = tag?.expr
      need(
        tag &&
          n &&
          ts.isArrowFunction(n) &&
          ts.isBinaryExpression(n.body) &&
          n.body.operatorToken.getText() === '===' &&
          ts.isIdentifier(n.body.left) &&
          n.body.left.text === n.parameters[0]?.name.getText(),
        fn,
        'First loop claim must be result => result === expression',
      )
      return expect(expr(n.body.right, scope, tag.checker!), it.exit.sort, n.body)
    }
    const region = iteration ? undefined : localHeap(fn, scope, checker, t === root ? resources : {}, expr)
    if (t === root && Object.keys(resources).length)
      need(
        region && region.external && !t.tags.some((x) => x.tag === 'pure' || x.tag === 'lemma'),
        fn,
        'Expected explicit resource operations outside pure declarations',
      )
    const page =
      t === root && binding?.rule.kind === 'pageInvariant'
        ? lowerPage(fn, checker, binding.mappings!, binding.rule.captures === 'snapshot', expr)
        : undefined
    if (page) {
      need(!t.tags.length && !region, fn, 'Use a standalone unannotated page for a page rule')
      args.push(...page.inputs.map((x) => x.sort))
      predicates.push(...domain(args[0], 'x0'))
    }
    let body = page?.body ?? (iteration ? summary(iteration) : (region ?? implementation(stmts)))
    if (binding && !page) {
      const signature = checker.getSignatureFromDeclaration(fn)
      const result = signature && checker.getReturnTypeOfSignature(signature)
      const expected = {
        Bool: () => checker.getBooleanType(),
        Number: () => checker.getNumberType(),
        Int: () => checker.getBigIntType(),
      }
      need(
        result &&
          !(result.flags & (TypeFlags.Any | TypeFlags.Unknown)) &&
          (typeof body.sort === 'string'
            ? checker.isTypeAssignableTo(result, expected[body.sort]())
            : !fn.type || same(parseSort(fn.type, checker), body.sort)),
        fn.type ?? fn,
        'Rule return type must match the certified body',
        'INVALID_CONTRACT',
      )
    }
    if (asyncFn) need(typeof body.sort === 'string', fn, 'Only scalar async results are modeled')
    const external = t === root && binding
    if (external)
      need(
        !iteration && !t.tags.some((x) => x.tag === 'initial'),
        fn,
        'Use one transition strategy per rule, without loop summaries',
      )
    const extension = external
      ? buildPolicy(
          external,
          fn,
          visit,
          page?.inputs ?? [...scope.values()],
          variable('result', body.sort),
          page?.snapshot,
        )
      : undefined
    if (page) {
      if (extension?.snapshotValid) body = branch(extension.snapshotValid, body, page.inputs[0], fn)
      if (page.guards.length)
        body = branch({ kind: 'domain', sort: 'Bool', predicates: page.guards }, body, page.inputs[0], fn)
    }
    const initial = t.tags.find((x) => x.tag === 'initial')
    const seed = initial ? expr(initial.expr!, new Map(), initial.checker!) : (page?.seed ?? extension?.seed)
    if (seed)
      need(
        (!!extension || t.tags.filter((x) => x.tag === 'initial').length === 1) &&
          t === root &&
          !iteration &&
          args.length === 2 &&
          same(seed.sort, args[0]) &&
          same(seed.sort, body.sort) &&
          (page || args[1] === 'Bool' || args[1] === 'Int') &&
          !asyncFn,
        fn,
        'Expected a synchronous state transition with bool or bigint events',
      )

    need(!(typeof body.sort === 'object' && 'promise' in body.sort), fn, 'No implicit Promise assimilation')
    // Existing JSDoc remains an independent target. A rule must also
    // establish any original call preconditions throughout its own domain.
    const posts = extension
      ? t.tags.some((x) => x.tag === 'requires')
        ? [{ source: t.source, term: pre }]
        : []
      : t.tags
          .filter((x) => x.tag === 'prove')
          .map((x) => ({ source: at(x.node), term: contract(x, body.sort) }))
    if (extension) {
      pre = extension.pre ?? flag(true)
      if (predicates.length) pre = branch({ kind: 'domain', sort: 'Bool', predicates }, pre, flag(false), fn)
    }
    need(
      extension || posts.length || (t !== root && !t.tags.length),
      fn,
      'Missing @prove',
      'INVALID_CONTRACT',
    )
    const products = t === root ? manifest?.products : undefined
    for (const b of products ?? [])
      need(
        num(args[b.left]) && same(args[b.left], args[b.right]),
        fn,
        'Product indices must refer to matching integer inputs',
        'INVALID_CONTRACT',
      )
    const def = {
      products,
      policy: extension?.policy,
      events: page?.events,
      mappingIndices: page?.mappingIndices,
      id: 'f' + done.size,
      key: label,
      iteration,
      seed,
      source: t.source,
      sha256: sha256(sf.text),
      args,
      pre,
      body,
      posts,
    }
    done.set(key, def)
    visiting.delete(key)
    return def
  }
  const main = visit(root)
  const program = [...done.values()]
  const generated = generateProofs(program, proofs)
  need(generated.declarations.join('').length < 1500000, root.fn, 'Certificate too large', 'EXPANSION_LIMIT')
  return {
    ...generated,
    program,
    core: false,
    dependencies: program.slice(0, -1).map((d) => d.key),
    vars: main.args.map((kind, i) => ({
      name: main.events
        ? ['state', 'event'][i]
        : (root.fn as ts.FunctionDeclaration).parameters[i].name.getText(),
      kind: typeof kind === 'string' ? kind : JSON.stringify(kind),
    })),
    models: [
      ...(main.events
        ? [
            'Trusted hook and component bindings. Serial slot updates, JSX-order event IDs. Unmapped IDs and out-of-domain events stutter. Explicit snapshots range over invariant states. Rendering, scheduling and delivery excluded.',
          ]
        : []),
      ...(binding
        ? [
            'Declarative rules on normalized TS. Logical quantifiers range over Bool or mathematical Int. Explicit exports, extraction and binding are trusted.',
          ]
        : []),
      ...(proofs.size
        ? ['Explicit, trusted Lean tactics supplied by the caller. Tactic execution is not sandboxed.']
        : []),
      'Integers (number inputs and operations restricted to safe integers, exact division, signed zero identified), bigint, boolean and plain immutable data. Dense arrays, stable named bindings and initialized modules. No stack or heap limits.',
      'Lean checks normalized expressions, call preconditions, translation and contracts. TS parsing, symbol resolution and extraction to the typed core are trusted.',
      ...(program.some((d) => d.body.kind === 'region')
        ? [
            'Local scalar-field records, SSA store projection and kernel-checked alias lifetimes. External resources are fresh, releases synchronous and nonthrowing. ' +
              JSON.stringify(resources),
          ]
        : []),
      ...(main.iteration
        ? ['Unbounded ' + main.iteration.kind + ' induction with decreasing natural rank.']
        : []),
      ...(main.seed ? ['Any finite serial event sequence from the checked initializer.'] : []),
      ...(program.some((d) => d.body.kind === 'settle')
        ? [
            'One settled Promise input, fulfillment and rejection. No thenables, scheduling, pending states or reentrancy.',
          ]
        : []),
    ],
  }
}
