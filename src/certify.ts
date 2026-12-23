import * as ts from 'typescript/unstable/ast'
import type { Checker } from 'typescript/unstable/sync'
import { createHash } from 'node:crypto'
import { dirname, relative } from 'node:path'
import { at, Failure, intrinsic, keyOf, requireModel as need } from './project.js'
import { parameters, symbol } from './values.js'
import type { Tag, Target } from './types.js'
import type { Deduction } from './deduction.js'
import type { Source } from './public-types.js'
import { generateProofs } from './certificate-lean.js'

export type Sort = 'Int' | 'Bool'
export type Term = { sort: Sort } & (
  | { kind: 'literal' | 'variable'; text: string }
  | { kind: 'binary'; op: string; a: Term; b: Term }
  | { kind: 'if'; test: Term; yes: Term; no: Term }
  | { kind: 'let'; name: string; arg: Term; body: Term }
  | { kind: 'call'; callee: string; args: Term[] }
)
export interface Definition {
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
  need(t.sort === sort, n, 'Expected ' + sort + ' in certified expression')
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
): Certified {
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
        ['requires', 'prove'].includes(tag.tag) || (['lemma', 'pure'].includes(tag.tag) && !tag.text),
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
    const args = parameters(fn).map((name, i): Sort => {
      const k = fn.parameters[i].type?.kind
      need(
        !scope.has(name) && (k === ts.SyntaxKind.BigIntKeyword || k === ts.SyntaxKind.BooleanKeyword),
        fn.parameters[i],
        'Certificate parameters must be bigint or boolean',
        'UNSUPPORTED_TYPE',
      )
      const sort = k === ts.SyntaxKind.BigIntKeyword ? 'Int' : 'Bool'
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
        return {
          kind: 'binary',
          sort: 'Int',
          op: '-',
          a: { kind: 'literal', sort: 'Int', text: '0' },
          b: expect(a, 'Int', n),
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
          ['===', '!=='].includes(op) ||
            (a.sort === 'Int' && (arithmetic || ['<', '<=', '>', '>='].includes(op))),
          n,
          'Unsupported certificate operator ' + op,
        )
        return { kind: 'binary', op, a, b, sort: arithmetic ? 'Int' : 'Bool' }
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
          if (callee.text === 'iff') expect(a, 'Bool', n)
          return { kind: 'binary', op: '===', a, b: expect(b, a.sort, n), sort: 'Bool' }
        }
        const decl = symbol(
          c,
          ts.isPropertyAccessExpression(callee) ? callee.name : callee,
        )?.valueDeclaration?.resolve()
        const target = decl && targets.get(keyOf(decl))
        need(target, n, 'Call needs a named top-level source implementation', 'CERTIFICATE_DEPENDENCY')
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
          else bind(left.text, { kind: 'binary', sort: 'Int', op: op[0], a: expect(a, 'Int', st), b })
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
    const pre = t.tags
      .filter((x) => x.tag === 'requires')
      .map((x) => contract(x))
      .reduceRight((b, a) => branch(a, b, flag(false), fn), flag(true))
    const body = block(fn.body.statements, scope)
    const posts = t.tags
      .filter((x) => x.tag === 'prove')
      .map((x) => ({ source: at(x.node), term: contract(x, body.sort) }))
    need(posts.length || (t !== root && !t.tags.length), fn, 'Missing @prove', 'INVALID_CONTRACT')
    const def = {
      id: 'f' + done.size,
      key: label,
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
      name: (root.fn as ts.FunctionDeclaration).parameters[i].name.getText(),
      kind,
    })),
    models: [
      ...(proofs.size
        ? ['Explicit, trusted Lean tactics supplied by the caller. Tactic execution is not sandboxed.']
        : []),
      'Pure acyclic functions. Unbounded bigint, boolean, stable named bindings and initialized modules. No stack or heap limits.',
      'Lean checks normalized expressions, call preconditions, translation and contracts. TS parsing, symbol resolution and extraction to the typed core are trusted.',
    ],
  }
}
