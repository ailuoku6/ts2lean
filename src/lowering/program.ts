import { tailCall } from './recurrence.js'
import { classShape, jsxShape, jsxFactory } from './objects.js'
import { treeFold } from './tree.js'
import { ownership } from './resources.js'
import { asyncStep } from './async.js'
import { arrayBound } from '../core/graph.js'
import { builtin, standard } from './builtins.js'
import { validText } from '../core/text.js'
import { sha256 } from '../core/digest.js'
import {
  flag,
  restricted,
  same,
  num,
  type StructuredProgram,
  type Term,
  type Sort,
  type Definition,
  type Iteration,
} from '../core/program.js'
import { localHeap } from '../lowering/heap.js'
import {
  data,
  parseSort,
  taggedInput,
  finiteInput,
  structuralInput,
  withUndefined,
  absent,
  absentTag,
  nullableArms,
  inert,
} from '../lowering/data.js'
import { lowerPage } from '../rule-page.js'
import { buildPolicy, type BoundRule } from '../rule-ir.js'
import * as ts from 'typescript/unstable/ast'
import { TypeFlags, type Checker } from 'typescript/unstable/sync'

import { dirname, relative } from 'node:path'
import { at, Failure, contractParameter, intrinsic, keyOf, requireModel as need } from '../project.js'
import { span, parameters, symbol } from './bind.js'
import type { Tag, Target } from '../types.js'

const variable = (text: string, sort: Sort): Term => ({ kind: 'variable', text, sort })
type Scope = Map<string, Term>
function expect(t: Term, sort: Sort, n: ts.Node) {
  const name =
    typeof sort === 'string'
      ? sort
      : 'list' in sort
        ? 'List ' + (typeof sort.list === 'string' ? sort.list : 'Record')
        : 'promise' in sort
          ? 'Promise'
          : 'Record'
  need(same(t.sort, sort), n, 'Expected ' + name + ' in expression')
  return t
}
function branch(test: Term, yes: Term, no: Term, n: ts.Node): Extract<Term, { kind: 'if' }> {
  expect(test, 'Bool', n)
  if (!same(yes.sort, no.sort)) [yes, no] = nullableArms(yes, no, n)
  expect(no, yes.sort, n)
  return { kind: 'if', sort: yes.sort, test, yes, no, split: ts.isIfStatement(n) || undefined }
}

// Resolve every edge against the checker belonging to that expression. Contract
// nodes belong to a virtual program, so join on the original file and position.
export function lowerProgram(
  root: Target,
  checker: Checker,
  targets: Map<string, Target>,
  config: string,
  safety: boolean,
  resources: Record<string, string> = {},
  binding?: BoundRule,
  unroll?: number,
  trace?: { target?: string },
  compilerOptions?: import('typescript/unstable/sync').CompilerOptions,
): StructuredProgram {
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
  let callerBound: number | undefined
  function visit(t: Target, instance?: Sort[]): Definition {
    const fn = t.fn,
      declaration = keyOf(fn),
      key = instance ? declaration + '@' + JSON.stringify(instance) : declaration
    const found = done.get(key)
    if (found) return found
    need(
      !visiting.has(declaration),
      fn,
      'Recursive call outside the supported recurrence forms',
      'CERTIFICATE_CYCLE',
    )
    need(
      visiting.size < 32 && done.size + visiting.size < 128,
      fn,
      'Certificate graph too large',
      'EXPANSION_LIMIT',
    )
    visiting.add(declaration)
    need(!t.error, fn, t.error ?? 'Unsupported target', 'UNSUPPORTED_TARGET')
    need(
      !t.tags.some((x) => ['pure', 'lemma'].includes(x.tag) && x.text),
      fn,
      'Unexpected argument to marker annotation',
      'INVALID_CONTRACT',
    )
    need(!t.invalid, fn, t.invalid ?? 'Invalid contract', 'INVALID_CONTRACT')
    need(ts.isFunctionDeclaration(fn) && fn.body && fn.name, fn, 'Expected a named implementation')
    for (const tag of t.tags)
      need(
        ['requires', 'prove', 'initial', 'invariant', 'decreases'].includes(tag.tag) ||
          (tag.tag === 'modifies' && t === root && !binding) ||
          (tag.tag === 'assert' && t === root && !binding) ||
          (['lemma', 'pure'].includes(tag.tag) && !tag.text),
        tag.node,
        'Unsupported certificate annotation',
      )
    need(t.tags.filter((x) => x.tag === 'pure').length <= 1, fn, 'Duplicate @pure', 'INVALID_CONTRACT')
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
    // A spelling is only a lexical lookup hint. Accept a read when its
    // declaration agrees with the binding that introduced this SSA value.
    const declarations = new WeakMap<Term, ts.Node>()
    const named = (v: Term, d: ts.Node | undefined) => {
      if (d) declarations.set(v, d)
      return v
    }
    const constants = new Map<string, Term>()
    const initializing = new Set<string>()
    let returned: Definition | undefined
    const resolved = new WeakSet<Term>()
    const timerHandles = new Set<ts.Node>()
    let deferred: Set<Term> | undefined
    const suffixes = new Map<string, Term>()
    const resultBinders = new Set<ts.Node>()
    function read(n: ts.Identifier, env: Scope, c: Checker): Term {
      const d = symbol(c, n)?.valueDeclaration?.resolve()
      need(!d || !timerHandles.has(d), n, 'Use a timer handle only for cleanup')
      need(!d || !resultBinders.has(d), n, 'A returned function must be applied directly')
      const v = env.get(n.text)
      if (v) {
        need(!deferred?.has(v), n, 'Deferred callback may read a mutable binding')
        need(!resolved.has(v), n, 'A promise must be settled before reading its payload')
        const expected = declarations.get(v)
        need(
          d &&
            (d === expected ||
              (c !== checker && contractParameter(n, c) && !intrinsic(n, c)) ||
              (!expected &&
                (ts.isVariableDeclaration(d) || ts.isParameterDeclaration(d) || ts.isBindingElement(d)))),
          n,
          'Identifier does not refer to the active declaration',
        )
        return v
      }
      need(
        d &&
          ts.isVariableDeclaration(d) &&
          ts.isIdentifier(d.name) &&
          d.initializer &&
          d.parent.flags & ts.NodeFlags.Const &&
          ts.isVariableStatement(d.parent.parent) &&
          ts.isSourceFile(d.parent.parent.parent),
        n,
        'Unbound or mutable external value ' + n.text,
      )
      const key = keyOf(d)
      const cached = constants.get(key)
      if (cached) return cached
      const x = d.initializer
      need(
        !initializing.has(key) && initializing.size < 32 && !d.getSourceFile().isDeclarationFile,
        n,
        'Cyclic or external constant',
      )
      initializing.add(key)
      try {
        const constant = expr(x, new Map(), c)
        need(typeof constant.sort === 'string', n, 'Use a stable scalar module constant')
        constants.set(key, constant)
        return constant
      } finally {
        initializing.delete(key)
      }
    }
    const asyncFn = fn.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) ?? false
    need(!asyncFn || !t.tags.some((x) => x.tag === 'pure'), fn, 'Frames require synchronous implementations')
    if (binding)
      need(!asyncFn && !fn.typeParameters?.length, fn, 'Use synchronous named functions in rule graphs')
    const generic = fn.typeParameters?.[0]
    if (generic)
      need(
        (instance && !t.tags.length && instance.length === fn.parameters.length && !asyncFn) ||
          (t === root && !generic.constraint && !generic.defaultType && fn.typeParameters?.length === 1),
        fn,
        'Expected one unconstrained type parameter',
      )
    const names = parameters(fn, asyncFn, !!generic, t === root && !binding && !generic)
    const tree =
      t === root &&
      !safety &&
      !binding &&
      !asyncFn &&
      !generic &&
      t.tags.every((tag) => tag.tag === 'prove' || tag.tag === 'pure')
        ? treeFold(fn, checker)
        : undefined
    let projectTree: ((x: ts.Expression) => Term | undefined) | undefined
    const allowed: (string[] | null)[] = []
    const fieldDomains: NonNullable<Definition['fieldDomains']> = []
    const args = names.map((name, i): Sort => {
      const p = fn.parameters[i]
      need(p.type && !scope.has(name), p, 'Expected explicit parameter type')
      const finite =
        t === root && !binding && !t.tags.some((a) => a.tag === 'invariant')
          ? finiteInput(p.type, checker)
          : undefined
      allowed.push(finite?.values ?? null)
      const base =
        instance?.[i] ??
        (tree
          ? 'Tree'
          : (finite?.sort ??
            (t === root && !binding ? taggedInput(p.type, checker) : undefined) ??
            (t === root ? structuralInput(p.type, checker, generic) : undefined) ??
            parseSort(
              p.type,
              checker,
              0,
              t === root && !binding
                ? (path, values) => fieldDomains.push({ root: i, path, values })
                : undefined,
            )))
      const sort = p.questionToken ? withUndefined(base, p) : base
      scope.set(name, named(variable('x' + i, sort), p))
      return sort
    })
    const writes = t.tags.filter((x) => x.tag === 'modifies')
    // Without an explicit frame the only writable caller object we model
    // is a single flat record. Local allocations have distinct addresses.
    // Keep straight-line local allocations in the independently replayable
    // region model. Input writes and branching updates require a path store.
    function containsCall(n: ts.Node): boolean {
      return ts.isCallExpression(n) || !!n.forEachChild((child) => containsCall(child) || undefined)
    }
    const straightLocal =
      (!containsCall(fn.body) || !!Object.keys(resources).length) &&
      fn.body.statements.every(
        (st) =>
          ts.isReturnStatement(st) ||
          (ts.isVariableStatement(st) && !!(st.declarationList.flags & ts.NodeFlags.Const)) ||
          (ts.isExpressionStatement(st) &&
            ts.isBinaryExpression(st.expression) &&
            ts.isPropertyAccessExpression(st.expression.left) &&
            freshTarget(st.expression.left.expression)),
      )
    function freshTarget(x: ts.Expression, depth = 0): boolean {
      if (depth > 32 || !ts.isIdentifier(x)) return false
      const d = symbol(checker, x)?.valueDeclaration?.resolve()
      return !!(
        d &&
        ts.isVariableDeclaration(d) &&
        d.initializer &&
        d.parent.flags & ts.NodeFlags.Const &&
        ts.isFunctionDeclaration(fn) &&
        d.parent.parent.parent === fn.body &&
        (ts.isObjectLiteralExpression(d.initializer) || freshTarget(d.initializer, depth + 1))
      )
    }
    function hasFieldWrite(n: ts.Node): boolean {
      if (ts.isExpressionStatement(n)) {
        const e = n.expression
        if (
          !straightLocal &&
          ts.isBinaryExpression(e) &&
          ts.isPropertyAccessExpression(e.left) &&
          ['=', '+=', '-='].includes(e.operatorToken.getText())
        )
          return true
        if (
          (ts.isPrefixUnaryExpression(e) || ts.isPostfixUnaryExpression(e)) &&
          ts.isPropertyAccessExpression(e.operand)
        )
          return true
      }
      return !!n.forEachChild((child) => hasFieldWrite(child) || undefined)
    }
    const explicit = !!(writes.length || t.tags.some((x) => x.tag === 'pure'))
    const implicit =
      t === root &&
      !explicit &&
      !safety &&
      !binding &&
      args.filter((a) => typeof a === 'object').length <= 1 &&
      hasFieldWrite(fn.body)
    const framed = t === root && (explicit || implicit)
    if (framed) {
      need(
        !asyncFn &&
          !tree &&
          !generic &&
          !t.tags.some((x) => ['invariant', 'initial', 'lemma', 'decreases'].includes(x.tag)),
        fn,
        'Expected synchronous flat frame',
      )
      need(
        !writes.length || !t.tags.some((x) => x.tag === 'pure'),
        fn,
        'Choose one frame',
        'INVALID_CONTRACT',
      )
      const shapes = args.filter(
        (s): s is Extract<Sort, { fields: unknown }> => typeof s === 'object' && 'fields' in s,
      )
      need(
        !args.some((s) => typeof s === 'object' && 'list' in s),
        fn,
        'Frames do not support array arguments',
      )
      need(
        shapes.every((s) => !s.nullable && s.fields.every(([, field]) => typeof field === 'string')),
        fn,
        'Expected flat records',
      )
      need(
        shapes.every((s) => s.fields.length === shapes[0].fields.length),
        fn,
        'All inputs need the same field layout',
      )
      need(
        shapes.every((s) => same(s, shapes[0])),
        fn,
        'Expected matching field types and names',
      )
      need(shapes.length <= 6, fn, 'Too many alias parameters', 'EXPANSION_LIMIT')
      need(
        args.every(
          (s) =>
            (typeof s === 'string' && ['Int', 'Number', 'Bool', 'Text'].includes(s)) ||
            (typeof s === 'object' &&
              'fields' in s &&
              !s.variants &&
              !s.optional &&
              !s.tuple &&
              !s.nullable &&
              s.fields.every(
                ([, v]) => typeof v === 'string' && ['Int', 'Number', 'Bool', 'Text'].includes(v),
              )),
        ),
        fn,
        'Expected matching flat records',
      )
    }
    const frame = implicit
      ? args.flatMap((s, root) =>
          typeof s === 'object' && 'fields' in s ? s.fields.map(([field]) => ({ root, field })) : [],
        )
      : framed
        ? writes.map((tag) => {
            const [name, field, ...more] = tag.text.split('.')
            const root = names.indexOf(name),
              type = args[root]
            need(
              !more.length &&
                typeof type === 'object' &&
                'fields' in type &&
                type.fields.some(([k]) => k === field),
              tag.node,
              'Expected @modifies parameter.field',
              'INVALID_CONTRACT',
            )
            return { root, field }
          })
        : undefined
    const sf = fn.getSourceFile()
    const label =
      relative(dirname(config), sf.fileName).replaceAll('\\', '/') +
      '#' +
      fn.name.text +
      (instance ? '@instance' + done.size : '')
    let serial = 0
    const expansions = new Map<string, number>()
    const fresh = () => 'v' + serial++
    function strict(arg: Term, body: (ref: Term) => Term): Term {
      const name = fresh()
      const result = body(variable(name, arg.sort))
      return { kind: 'let', name, arg, body: result, sort: result.sort }
    }
    // Conditions coerce the already-evaluated operand. Value positions
    // preserve the original operand on a short-circuit edge.
    function truth(value: Term, n: ts.Node): Term {
      const s = value.sort
      if (s === 'Bool') return value
      if (num(s) || s === 'Text')
        return {
          kind: 'binary',
          op: '!==',
          sort: 'Bool',
          a: value,
          b: { kind: 'literal', sort: s, text: s === 'Text' ? '' : '0' },
        }
      need(typeof s === 'object', n, 'Unsupported truth test')
      if ('fields' in s && s.nullable)
        return strict(value, (ref) => {
          const present: Term = {
            kind: 'binary',
            op: '===',
            sort: 'Bool',
            a: { kind: 'field', a: ref, i: 0, sort: 'Int' },
            b: { kind: 'literal', sort: 'Int', text: '0' },
          }
          return branch(
            present,
            truth({ kind: 'field', a: ref, i: 1, sort: s.fields[1][1] }, n),
            flag(false),
            n,
          )
        })
      return strict(value, () => flag(true))
    }
    function expr(n: ts.Expression, env: Scope, c: Checker): Term {
      need(--budget >= 0, n, 'Core expression budget exceeded', 'EXPANSION_LIMIT')
      const term = projectTree?.(n) ?? translate(n, env, c)
      // Virtual contract coordinates belong to the overlay, never to the original file.
      return c === checker ? { ...term, site: span(n) } : term
    }
    const instances = new Map<ts.Node, Map<string, ts.MethodDeclaration>>()
    const activeMethods = new Set<ts.MethodDeclaration>()
    function construct(n: ts.NewExpression, env: Scope, c: Checker) {
      const shape = classShape(n, c)
      need(
        !frame && shape.fields.size && shape.fields.size <= 32,
        n,
        'Expected immutable parameter properties',
      )
      const values = [...shape.fields.values()].map((x) => expr(x, env, c))
      need(
        values.every((v) => typeof v.sort === 'string' && ['Bool', 'Int', 'Number', 'Text'].includes(v.sort)),
        n,
        'Expected scalar constructor fields',
      )
      const fields: [string, Sort][] = [...shape.fields.keys()].map((k, i) => [k, values[i].sort])
      const receiver: Term = { kind: 'record', sort: { fields }, values, site: span(n) }
      return { receiver, methods: shape.methods }
    }
    function operand(value: Term, n: ts.Node): Term {
      const s = value.sort
      if (typeof s !== 'object' || !('fields' in s) || !s.nullable) return value
      const sort = s.fields[1][1]
      return strict(value, (ref) => ({
        kind: 'assert',
        code: 'NULLISH_OPERAND',
        site: span(n),
        sort,
        condition: {
          kind: 'binary',
          op: '===',
          sort: 'Bool',
          a: { kind: 'field', a: ref, i: 0, sort: 'Int' },
          b: { kind: 'literal', text: '0', sort: 'Int' },
        },
        body: { kind: 'field', a: ref, i: 1, sort },
      }))
    }
    function translate(n: ts.Expression, env: Scope, c: Checker): Term {
      const go = (e: ts.Expression) => expr(e, env, c)
      if (
        ts.isParenthesizedExpression(n) ||
        ts.isNonNullExpression(n) ||
        ts.isSatisfiesExpression(n) ||
        ts.isAsExpression(n) ||
        ts.isTypeAssertion(n)
      )
        return go(n.expression)
      if (n.kind === ts.SyntaxKind.NullKeyword) return absent(1, 'Int', n)
      if (ts.isIdentifier(n)) {
        if (n.text === 'undefined' && !symbol(c, n)?.valueDeclaration) return absent(2, 'Int', n)
        return read(n, env, c)
      }
      if (n.kind === ts.SyntaxKind.ThisKeyword && env.has('this')) return env.get('this')!
      if (ts.isJsxSelfClosingElement(n) || ts.isJsxElement(n)) {
        need(c === checker, n, 'Expected JSX in a source implementation')
        const factory = jsxFactory(n, c, compilerOptions)
        const target = targets.get(keyOf(factory))
        need(target, n, 'Missing JSX factory implementation')
        const child = visit(target)
        const { tag, fields, children } = jsxShape(n)
        need(validText(tag) && fields.size <= 32, n, 'Expected a data props object')
        const values = [...fields.values()].map((x) => (x ? go(x) : flag(true)))
        let props: Term = {
          kind: 'record',
          sort: { fields: [...fields.keys()].map((key, i) => [key, values[i].sort]) },
          values,
        }
        const s = child.args[1]
        if (typeof s === 'object' && 'fields' in s && s.nullable?.includes(1)) {
          const payload = s.fields[1][1]
          props = {
            kind: 'record',
            sort: s,
            values: [
              { kind: 'literal', sort: 'Int', text: fields.size ? '0' : '1' },
              fields.size ? expect(props, payload, n) : inert(payload, n),
            ],
          }
        } else need(fields.size, n, 'A factory without attributes must accept null props')
        const args: Term[] = [{ kind: 'literal', sort: 'Text', text: tag }, props, ...children.map(go)]
        need(child.args.length === args.length, n, 'Factory arity mismatch')
        args.forEach((v, i) => expect(v, child.args[i], n))
        return { kind: 'call', callee: child.id, args, sort: child.body.sort }
      }
      if (
        ts.isNewExpression(n) &&
        ts.isIdentifier(n.expression) &&
        standard(c, n.expression) &&
        ['Map', 'Set'].includes(n.expression.text)
      ) {
        need(c === checker && n.arguments?.length === 1, n, 'Expected a collection copy')
        const base = go(n.arguments[0])
        need(base.sort === n.expression.text, n, 'Wrong collection')
        return { kind: 'collection', op: 'Collection.copy', sort: base.sort, args: [base] }
      }
      if (
        ts.isObjectLiteralExpression(n) &&
        n.properties.length === 2 &&
        ts.isSpreadAssignment(n.properties[0])
      ) {
        const field = n.properties[1]
        if (ts.isPropertyAssignment(field) && ts.isComputedPropertyName(field.name)) {
          const base = expect(go(n.properties[0].expression), 'Table', n)
          return {
            kind: 'collection',
            op: 'Collection.set',
            sort: 'Table',
            args: [
              base,
              expect(go(field.name.expression), 'Text', n),
              expect(go(field.initializer), 'Int', n),
            ],
          }
        }
      }
      if (
        ts.isElementAccessExpression(n) &&
        ts.isIdentifier(n.expression) &&
        env.get(n.expression.text)?.sort === 'Table'
      ) {
        need(!(n.flags & ts.NodeFlags.OptionalChain), n, 'Expected plain lookup')
        return {
          kind: 'collection',
          op: 'Collection.get',
          sort: 'Optional',
          args: [go(n.expression), expect(go(n.argumentExpression), 'Text', n)],
        }
      }
      if (ts.isNewExpression(n)) return construct(n, env, c).receiver
      if (ts.isObjectLiteralExpression(n) && n.properties.some(ts.isSpreadAssignment)) {
        // Evaluate every initializer once, including overwritten fields.
        // Preserve insertion order while replacing the last stored value.
        need(n.properties.length <= 64, n, 'Too many object initializers', 'EXPANSION_LIMIT')
        const properties = n.properties,
          fields = new Map<string, Term>()
        function init(index: number): Term {
          const p = properties[index]
          if (!p) {
            need(fields.size > 0 && fields.size <= 32, n, 'Expected 1..32 fields')
            return {
              kind: 'record',
              sort: { fields: [...fields].map(([key, v]) => [key, v.sort]) },
              values: [...fields.values()],
            }
          }
          if (ts.isSpreadAssignment(p)) {
            const source = go(p.expression),
              sort = source.sort
            need(sort !== 'Table', p, 'Expected computed update on Record')
            need(
              typeof sort === 'object' &&
                'fields' in sort &&
                !sort.variants &&
                !sort.optional &&
                !sort.tuple &&
                !sort.nullable &&
                !sort.settlement,
              p,
              'Expected a plain required record',
            )
            return strict(source, (ref) => {
              for (const [i, [key, kind]] of sort.fields.entries()) {
                need(key !== '__proto__' && typeof kind === 'string', p, 'Expected scalar data fields')
                fields.set(key, { kind: 'field', a: ref, i, sort: kind })
              }
              return init(index + 1)
            })
          }
          need(
            (ts.isPropertyAssignment(p) || ts.isShorthandPropertyAssignment(p)) &&
              ts.isIdentifier(p.name) &&
              p.name.text !== '__proto__',
            p,
            'Expected plain data field',
          )
          const name = p.name.text
          return strict(go(ts.isPropertyAssignment(p) ? p.initializer : p.name), (ref) => {
            fields.set(name, ref)
            return init(index + 1)
          })
        }
        return init(0)
      }
      if (
        ts.isPropertyAccessExpression(n) &&
        ts.isArrayLiteralExpression(n.expression) &&
        !n.expression.elements.length &&
        n.name.text === 'length'
      )
        return { kind: 'literal', sort: 'Number', text: '0' }
      const structured = data(n, go, () => 'v' + serial++)
      if (structured) return structured
      if (ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n)) {
        need(validText(n.text), n, 'Expected an unambiguous UTF-16 literal of at most 256 units')
        return { kind: 'literal', sort: 'Text', text: n.text }
      }
      if (ts.isNumericLiteral(n)) {
        const value = Number(n.text.replaceAll('_', ''))
        let scale = 0
        while (scale < 52 && !Number.isInteger(value * 2 ** scale)) scale++
        const numerator = value * 2 ** scale
        need(Number.isSafeInteger(numerator), n, 'Number literal outside exact model')
        return { kind: 'literal', sort: 'Number', text: String(numerator), scale: scale || undefined }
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
        const raw = go(n.operand)
        if (n.operator === ts.SyntaxKind.ExclamationToken)
          return branch(truth(raw, n), flag(false), flag(true), n)
        const a = operand(raw, n.operand)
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
      if (ts.isConditionalExpression(n)) {
        const test = truth(go(n.condition), n.condition)
        // Only refine a tag that the branch itself rules out. A TypeScript
        // assertion or contextual type cannot supply this fact.
        if (
          test.kind === 'binary' &&
          test.a.kind === 'field' &&
          test.a.i === 0 &&
          test.a.a.kind === 'variable' &&
          test.b.kind === 'literal'
        ) {
          const ref = test.a.a
          const s = ref.sort
          if (
            typeof s === 'object' &&
            'fields' in s &&
            s.nullable &&
            ['===', '!=='].includes(test.op) &&
            (test.b.text === '0' || (s.nullable.length === 2 && s.nullable.includes(Number(test.b.text))))
          ) {
            const narrowed = new Map(env)
            for (const [key, value] of env)
              if (value.kind === 'variable' && value.text === ref.text)
                narrowed.set(
                  key,
                  named({ kind: 'field', a: ref, i: 1, sort: s.fields[1][1] }, declarations.get(value)),
                )
            const onTrue = (test.op === '===') === (test.b.text === '0')
            return branch(
              test,
              expr(n.whenTrue, onTrue ? narrowed : env, c),
              expr(n.whenFalse, onTrue ? env : narrowed, c),
              n,
            )
          }
        }
        return branch(test, go(n.whenTrue), go(n.whenFalse), n)
      }
      if (ts.isBinaryExpression(n)) {
        const op = n.operatorToken.getText()
        const numeric = ['+', '-', '*', '/', '%', '<', '<=', '>', '>='].includes(op)
        const a = numeric ? operand(go(n.left), n.left) : go(n.left)
        if (
          a.kind === 'literal' &&
          a.sort === 'Bool' &&
          ((op === '||' && a.text === 'true') || (op === '&&' && a.text === 'false'))
        )
          return a
        const missing = (v: ts.Expression) =>
          v.kind === ts.SyntaxKind.NullKeyword
            ? 1
            : ts.isIdentifier(v) && v.text === 'undefined' && !symbol(c, v)?.valueDeclaration
              ? 2
              : undefined
        if (['==', '!=', '===', '!=='].includes(op) && (missing(n.left) || missing(n.right))) {
          const tag = missing(n.right) ?? missing(n.left)!
          const value = missing(n.right) ? a : go(n.right)
          const s = value.sort
          if (typeof s === 'object' && 'fields' in s && s.nullable)
            return {
              kind: 'binary',
              sort: 'Bool',
              a: { kind: 'field', a: value, i: 0, sort: 'Int' },
              op: op.length === 2 ? (op === '==' ? '!==' : '===') : op,
              b: { kind: 'literal', text: op.length === 2 ? '0' : String(tag), sort: 'Int' },
            }
          need(!['Optional', 'A'].includes(String(s)), n, 'Expected concrete scalar or data type')
          return strict(value, () => flag(op.startsWith('!')))
        }
        if (op === '??') {
          if (absentTag(a)) return go(n.right)
          if (typeof a.sort !== 'object' || !('fields' in a.sort) || !a.sort.nullable) {
            need(!['Optional', 'A'].includes(String(a.sort)), n, 'Expected concrete scalar or data type')
            return a
          }
        }
        if (typeof a.sort === 'object' && 'fields' in a.sort && a.sort.nullable) {
          if (op === '??') {
            // A strict binding prevents repeating the left operand.
            const name = 'v' + serial++
            const ref = variable(name, a.sort)
            const value: Term = { kind: 'field', a: ref, i: 1, sort: a.sort.fields[1][1] }
            const test: Term = {
              kind: 'binary',
              op: '!==',
              sort: 'Bool',
              a: { kind: 'field', a: ref, i: 0, sort: 'Int' },
              b: { kind: 'literal', sort: 'Int', text: '0' },
            }
            const body = branch(test, go(n.right), value, n)
            return { kind: 'let', name, arg: a, body, sort: body.sort }
          }
        }
        const b = numeric ? operand(go(n.right), n.right) : go(n.right)
        if (
          frame &&
          typeof a.sort === 'object' &&
          'fields' in a.sort &&
          same(a.sort, b.sort) &&
          ['===', '!=='].includes(op)
        ) {
          need(
            ts.isIdentifier(n.left) &&
              ts.isIdentifier(n.right) &&
              scope.has(n.left.text) &&
              scope.has(n.right.text),
            n,
            'Expected input identity',
          )
          return {
            kind: 'binary',
            op,
            a: { kind: 'address', a, sort: 'Int' },
            b: { kind: 'address', a: b, sort: 'Int' },
            sort: 'Bool',
          }
        }
        if (
          (op === '===' || op === '!==') &&
          ((typeof a.sort === 'object' && 'fields' in a.sort && a.sort.nullable) ||
            (typeof b.sort === 'object' && 'fields' in b.sort && b.sort.nullable))
        ) {
          const unpack = (ref: Term) => {
            const s = ref.sort
            if (typeof s === 'object' && 'fields' in s && s.nullable)
              return {
                tag: { kind: 'field', a: ref, i: 0, sort: 'Int' } as Term,
                payload: { kind: 'field', a: ref, i: 1, sort: s.fields[1][1] } as Term,
              }
            return { tag: { kind: 'literal', sort: 'Int', text: '0' } as Term, payload: ref }
          }
          return strict(a, (left) =>
            strict(b, (right) => {
              const x = unpack(left),
                y = unpack(right)
              need(
                typeof x.payload.sort === 'string' &&
                  ['Bool', 'Int', 'Number', 'Text'].includes(x.payload.sort) &&
                  same(x.payload.sort, y.payload.sort),
                n,
                'Expected compatible scalar values',
              )
              const equal = (a: Term, b: Term): Term => ({ kind: 'binary', op: '===', sort: 'Bool', a, b })
              const payload = branch(
                equal(x.tag, { kind: 'literal', sort: 'Int', text: '0' }),
                equal(x.payload, y.payload),
                flag(true),
                n,
              )
              const test = branch(equal(x.tag, y.tag), payload, flag(false), n)
              return op === '===' ? test : branch(test, flag(false), flag(true), n)
            }),
          )
        }
        if (a.sort === 'Optional' || b.sort === 'Optional') {
          const [value, key] = a.sort === 'Optional' ? [a, b] : [b, a]
          need(key.sort === 'Int' && (op === '===' || op === '!=='), n, 'Expected lookup comparison')
          const test: Term = {
            kind: 'collection',
            op: 'Collection.matches',
            sort: 'Bool',
            args: [value, key],
          }
          return op === '===' ? test : branch(test, flag(false), flag(true), n)
        }
        if (op === '+' && a.sort === 'Text' && b.sort === 'Text') {
          const suffix = b.kind === 'variable' ? suffixes.get(b.text) : b
          need(suffix?.kind === 'literal', n, 'Expected a fixed literal suffix')
          return { kind: 'binary', sort: 'Text', op: 'concat', a, b: suffix }
        }
        if ((op === '&&' || op === '||') && a.sort !== 'Bool') {
          return strict(a, (ref) =>
            op === '&&' ? branch(truth(ref, n), b, ref, n) : branch(truth(ref, n), ref, b, n),
          )
        }
        if (op === '&&') return { ...branch(a, b, flag(false), n), conjunction: true }
        if (op === '||') return branch(a, flag(true), b, n)
        expect(b, a.sort, n)
        need(a.sort !== 'A', n, 'Scalar comparison cannot inspect opaque type parameters')
        const arithmetic = ['+', '-', '*', '/', '%'].includes(op)
        need(
          (typeof a.sort === 'string' &&
            ['Bool', 'Int', 'Text', 'Number'].includes(a.sort) &&
            ['===', '!=='].includes(op)) ||
            (num(a.sort) && (arithmetic || ['<', '<=', '>', '>='].includes(op))),
          n,
          'Unsupported certificate operator ' + op,
        )
        return { kind: 'binary', op, a, b, sort: arithmetic ? a.sort : 'Bool' }
      }
      if (ts.isCallExpression(n)) {
        let calleeExpr = n.expression
        while (ts.isParenthesizedExpression(calleeExpr)) calleeExpr = calleeExpr.expression
        const localDecl = ts.isIdentifier(calleeExpr)
          ? symbol(c, calleeExpr)?.valueDeclaration?.resolve()
          : undefined
        if (returned && localDecl && resultBinders.has(localDecl)) {
          need(
            ts.isIdentifier(calleeExpr) &&
              !n.questionDotToken &&
              !n.typeArguments &&
              !(n.flags & ts.NodeFlags.OptionalChain),
            n,
            'Expected a direct call of the returned function',
          )
          const captures = env.get(calleeExpr.text)
          need(captures && declarations.get(captures) === localDecl, n, 'Expected original result binding')
          const fields =
            typeof captures.sort === 'object' && 'fields' in captures.sort ? captures.sort.fields : []
          need(
            n.arguments.length + fields.length === returned.args.length,
            n,
            'Returned function arity mismatch',
          )
          const values = fields.map(([, sort], i): Term => ({ kind: 'field', a: captures, i, sort }))
          const actual = n.arguments.map((x, i) => expect(go(x), returned!.args[fields.length + i], x))
          return { kind: 'call', callee: returned.id, args: [...values, ...actual], sort: returned.body.sort }
        }
        const moduleArrow =
          localDecl &&
          ts.isVariableDeclaration(localDecl) &&
          ts.isIdentifier(localDecl.name) &&
          localDecl.initializer &&
          ts.isArrowFunction(localDecl.initializer) &&
          localDecl.parent.flags & ts.NodeFlags.Const &&
          ts.isVariableStatement(localDecl.parent.parent) &&
          ts.isSourceFile(localDecl.parent.parent.parent) &&
          !localDecl.getSourceFile().isDeclarationFile
            ? localDecl.initializer
            : undefined
        const localArrow = ts.isArrowFunction(calleeExpr)
          ? calleeExpr
          : (moduleArrow ?? (localDecl && closures.get(localDecl)))
        if (localArrow) {
          const arrow = localArrow
          const body = arrow.body
          const names = parameters(arrow)
          need(
            !n.questionDotToken &&
              !n.typeArguments &&
              !(n.flags & ts.NodeFlags.OptionalChain) &&
              body &&
              (!ts.isBlock(body) || c === checker) &&
              names.length === n.arguments.length &&
              !activeArrows.has(arrow) &&
              activeArrows.size < 32,
            n,
            'Expected a direct nonrecursive expression closure',
          )
          const args = n.arguments.map(go)
          const scope: Scope = moduleArrow ? new Map() : new Map(env)
          function apply(i: number): Term {
            if (i === args.length) {
              activeArrows.add(arrow)
              expressionCalls++
              try {
                return ts.isBlock(body!) ? block(body!.statements, scope) : expr(body!, scope, c)
              } finally {
                expressionCalls--
                activeArrows.delete(arrow)
              }
            }
            return strict(args[i], (v) => {
              scope.set(names[i], named(v, arrow.parameters[i]))
              return apply(i + 1)
            })
          }
          return apply(0)
        }
        if (ts.isPropertyAccessExpression(calleeExpr) && c === checker) {
          const base = calleeExpr.expression
          const decl = ts.isIdentifier(base) ? symbol(c, base)?.valueDeclaration?.resolve() : undefined
          const methods = decl && instances.get(decl)
          const target =
            ts.isNewExpression(base) && !(ts.isIdentifier(base.expression) && standard(c, base.expression))
              ? construct(base, env, c)
              : methods
                ? { methods, receiver: go(base) }
                : undefined
          if (target) {
            const method = target.methods.get(calleeExpr.name.text)
            need(
              method &&
                method.body &&
                symbol(c, calleeExpr.name)?.valueDeclaration?.resolve() === method &&
                !(n.flags & ts.NodeFlags.OptionalChain) &&
                !n.typeArguments &&
                !activeMethods.has(method) &&
                activeMethods.size < 16,
              n,
              'Expected a directly resolved method',
            )
            const names = parameters(method),
              args = n.arguments.map(go)
            need(args.length === names.length, method, 'Method arity mismatch')
            const statements = method.body.statements
            const local: Scope = new Map()
            function apply(i: number): Term {
              if (i < args.length)
                return strict(args[i], (v) => {
                  local.set(names[i], named(v, method!.parameters[i]))
                  return apply(i + 1)
                })
              return block(statements, local)
            }
            activeMethods.add(method)
            try {
              return strict(target.receiver, (self) => {
                local.set('this', self)
                return apply(0)
              })
            } finally {
              activeMethods.delete(method)
            }
          }
        }
        const modeled = builtin(n, c, go)
        if (modeled) return modeled
        const method = n.expression
        if (
          ts.isPropertyAccessExpression(method) &&
          ['has', 'get'].includes(method.name.text) &&
          standard(c, method.name)
        ) {
          const base = go(method.expression)
          const get = method.name.text === 'get'
          need(
            !(n.flags & ts.NodeFlags.OptionalChain) &&
              n.arguments.length === 1 &&
              (base.sort === 'Map' || (base.sort === 'Set' && !get)),
            n,
            'Expected a collection lookup',
          )
          return {
            kind: 'collection',
            op: get ? 'Collection.get' : 'Collection.has',
            args: [base, expect(go(n.arguments[0]), 'Int', n)],
            sort: get ? 'Optional' : 'Bool',
          }
        }
        const quantifier =
          ts.isIdentifier(method) && intrinsic(method, c) && ['forall', 'exists'].includes(method.text)
        const operation = quantifier
          ? method.getText() === 'forall'
            ? 'every'
            : 'some'
          : ts.isPropertyAccessExpression(method) && standard(c, method.name)
            ? method.name.text
            : ''
        if (['map', 'filter', 'reduce', 'some', 'every'].includes(operation)) {
          const callback = n.arguments[quantifier ? 1 : 0],
            reduce = operation === 'reduce'
          const decl =
            callback && ts.isIdentifier(callback) && symbol(c, callback)?.valueDeclaration?.resolve()
          const cb = callback && ts.isArrowFunction(callback) ? callback : decl && closures.get(decl)
          need(
            !(n.flags & ts.NodeFlags.OptionalChain) &&
              !n.typeArguments &&
              n.arguments.length === (reduce || quantifier ? 2 : 1) &&
              cb &&
              cb.body &&
              !activeArrows.has(cb) &&
              activeArrows.size < 32,
            n,
            'Expected a synchronous array callback',
          )
          const names = parameters(cb)
          const arity = reduce ? 2 : 1
          const extended = names.length !== arity || ts.isBlock(cb.body) || cb !== callback
          need(
            names.length <= arity + 2 && new Set(names).size === names.length,
            cb,
            'Unexpected callback parameters',
          )
          let base = go(quantifier ? n.arguments[0] : (method as ts.PropertyAccessExpression).expression)
          const shape = base.sort
          if (typeof shape === 'object' && 'fields' in shape && shape.tuple) {
            const list = shape.fields[0][1]
            need(
              typeof list === 'string' && shape.fields.every(([, s]) => s === list),
              method,
              'Expected homogeneous tuple',
            )
            base = strict(base, (ref) => ({
              kind: 'array',
              sort: { list },
              values: shape.fields.map((_, i) => ({ kind: 'field', a: ref, i, sort: list })),
            }))
          }
          need(
            (quantifier && base.sort === 'Set') || (typeof base.sort === 'object' && 'list' in base.sort),
            method,
            'Expected a dense array',
          )
          if (extended) {
            need(
              c === checker &&
                !quantifier &&
                (base.kind === 'array' ||
                  (typeof shape === 'object' && 'fields' in shape && shape.tuple) ||
                  (base.kind === 'variable' &&
                    /^x\d+$/.test(base.text) &&
                    arrayBound({ requires }, Number(base.text.slice(1))))),
              cb,
              'Extended callback requires a bounded receiver',
            )
          }
          const item = base.sort === 'Set' ? 'Int' : base.sort.list
          const initial = reduce ? go(n.arguments[1]) : undefined
          const args: Sort[] = initial ? [initial.sort, item] : [item]
          const indexed = names.length > arity ? true : undefined
          if (indexed) args.push('Number', base.sort)
          const paramNames = [...names]
          while (paramNames.length < args.length) paramNames.push('@unused' + paramNames.length)
          const captures: Term[] = []
          const local: Scope = new Map(
            names.map((name, i) => [name, named(variable('x' + i, args[i]), cb.parameters[i])]),
          )
          for (const [name, value] of env)
            if (!local.has(name)) {
              need(value.kind === 'variable' || value.kind === 'field', cb, 'Capture must be a stable read')
              paramNames.push(name)
              captures.push(value)
              local.set(name, named(variable('x' + args.length, value.sort), declarations.get(value)))
              args.push(value.sort)
            }
          let result: Term
          activeArrows.add(cb)
          expressionCalls++
          try {
            result = ts.isBlock(cb.body) ? block(cb.body.statements, local) : expr(cb.body, local, c)
          } finally {
            expressionCalls--
            activeArrows.delete(cb)
          }
          const map = operation === 'map',
            filter = operation === 'filter'
          need(
            initial
              ? same(initial.sort, result.sort)
              : map
                ? typeof result.sort === 'string'
                : result.sort === 'Bool',
            cb,
            'Invalid callback result',
          )
          need(done.size < 128, cb, 'Too many callbacks', 'EXPANSION_LIMIT')
          const id = 'f' + done.size,
            key = label + '@callback' + done.size
          done.set(key, {
            id,
            key,
            source: c === checker ? span(cb) : span(fn),
            sha256: sha256(sf.text),
            args,
            names: paramNames,
            requires: [],
            posts: [],
            body: result,
            pure: true,
          })
          const op = ('Array.' + operation) as Extract<Term, { kind: 'iterate' }>['op']
          const sort =
            initial?.sort ?? (filter ? base.sort : map ? { list: result.sort as typeof item } : 'Bool')
          return { kind: 'iterate', op, base, initial, captures, callback: id, indexed, sort }
        }
        const callee = n.expression
        const namespace =
          ts.isPropertyAccessExpression(callee) &&
          ts.isIdentifier(callee.expression) &&
          c.getSymbolAtLocation(callee.expression)?.declarations?.some((ref) => {
            const d = ref.resolve()
            return d && ts.isNamespaceImport(d)
          })
        need(
          !(n.flags & ts.NodeFlags.OptionalChain) && (ts.isIdentifier(callee) || namespace),
          n,
          'Use a direct named function or imported alias',
        )
        if (ts.isIdentifier(callee) && intrinsic(callee, c))
          need(!n.typeArguments, n, 'No type arguments on intrinsic calls')
        if (ts.isIdentifier(callee) && intrinsic(callee, c) && callee.text === 'old') {
          const arg = n.arguments[0]
          need(n.arguments.length === 1 && c !== checker, n, 'Expected old(input)')
          const name = ts.isPropertyAccessExpression(arg) ? arg.expression : arg
          need(
            ts.isIdentifier(name) && scope.has(name.text) && contractParameter(name, c),
            n,
            'Expected old(input)',
          )
          const value = scope.get(name.text)!
          if (typeof value.sort === 'string' && ts.isIdentifier(arg)) return value
          need(frame && typeof value.sort === 'object' && 'fields' in value.sort, n, 'Expected input record')
          const entry: Term = { kind: 'entry', a: value, sort: value.sort }
          if (ts.isIdentifier(arg)) return entry
          need(ts.isPropertyAccessExpression(arg), n, 'Expected old(input.field)')
          const i = value.sort.fields.findIndex(([k]) => k === arg.name.text)
          need(i >= 0, n, 'Unknown field')
          return { kind: 'field', a: entry, i, sort: value.sort.fields[i][1] }
        }
        const actual = n.arguments.map(go)
        if (ts.isIdentifier(callee) && intrinsic(callee, c)) {
          need(
            actual.length === 2 && ['implies', 'iff', 'equal', 'subset'].includes(callee.text),
            n,
            'Unsupported logical operator',
          )
          const [a, b] = actual
          if (callee.text === 'implies') return branch(a, b, flag(true), n)
          if (
            (callee.text === 'equal' || callee.text === 'subset') &&
            ((typeof a.sort === 'object' && 'list' in a.sort) ||
              a.sort === 'Set' ||
              (callee.text === 'equal' && ['A', 'Table', 'Map'].includes(String(a.sort))))
          ) {
            return { kind: 'collection', op: callee.text, args: [a, expect(b, a.sort, n)], sort: 'Bool' }
          }
          need(
            typeof a.sort === 'string' &&
              callee.text !== 'subset' &&
              ['Bool', 'Int', 'Text', 'Number'].includes(a.sort),
            n,
            'Only scalar equality',
          )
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
        // Specialize contract-free helpers by their actual Core argument
        // types. A call still evaluates every argument in source order.
        if (ts.isFunctionDeclaration(target.fn) && target.fn.typeParameters?.length && !target.tags.length) {
          const child = visit(
            target,
            actual.map((v) => v.sort),
          )
          return { kind: 'call', callee: child.id, args: actual, sort: child.body.sort }
        }
        need(!n.typeArguments, n, 'Expected a generic source implementation')
        if (
          unroll !== undefined &&
          ts.isFunctionDeclaration(target.fn) &&
          target.fn.body &&
          target.fn.type &&
          target.fn.body.statements.length === 1
        ) {
          const child = target.fn
          const ret = child.body!.statements[0]
          const key = keyOf(child)
          const depth = expansions.get(key) ?? (target === t ? 1 : 0)
          need(!(target === root && c !== checker), n, 'Contract cannot assume its own result')
          need(target === t || !target.tags.length, n, 'Bounded helper must be contract free')
          need(
            ts.isReturnStatement(ret) && ret.expression && parameters(child).length === actual.length,
            child,
            'Expected one return',
          )
          const result = parseSort(child.type!, checker)
          need(typeof result === 'string', child, 'Expected scalar recurrence')
          const local: Scope = new Map()
          function inline(i: number): Term {
            if (i < actual.length) {
              const p = child.parameters[i]
              need(p.type && ts.isIdentifier(p.name), p, 'Expected a typed parameter')
              const name = p.name.text
              return strict(expect(actual[i], parseSort(p.type, checker), n), (ref) => {
                local.set(name, named(ref, p))
                return inline(i + 1)
              })
            }
            if (depth > unroll!) {
              const body: Term = {
                kind: 'literal',
                sort: result,
                text: result === 'Text' ? '' : result === 'Bool' ? 'false' : '0',
              }
              return {
                kind: 'assert',
                condition: flag(false),
                code: 'UNROLL_LIMIT',
                sort: result,
                body,
                site: span(child),
              }
            }
            expansions.set(key, depth + 1)
            try {
              return expect(expr((ret as ts.ReturnStatement).expression!, local, checker), result, child)
            } finally {
              expansions.set(key, depth)
            }
          }
          return inline(0)
        }
        const child = visit(target)
        need(child.args.length === actual.length, n, 'Arity mismatch')
        actual.forEach((a, i) => expect(a, child.args[i], n))
        return { kind: 'call', callee: child.id, args: actual, sort: child.body.sort }
      }
      throw new Failure(n, 'UNSUPPORTED_EXPRESSION', 'Unsupported certified expression')
    }
    // A local declaration shadows its outer name for the entire block (TDZ).
    // Reject shadowing. Each assignment introduces a fresh, strict local binding.
    type Closure = ts.ArrowFunction | ts.FunctionDeclaration
    const closures = new Map<ts.Node, Closure>()
    const activeArrows = new Set<Closure>()
    let expressionCalls = 0
    type Continuation = (state: Scope) => Term
    type LoopExit = { stop: Continuation; next?: Continuation }
    type Completion = (state: Scope, value: Term, site: ts.Node) => Term
    type Handlers = {
      returned?: Completion
      raised?: Completion
      rejected?: (state: Scope, failure: Term, awaited: boolean) => Term
    }
    // A thrown value has already been evaluated. Its path must be ruled out
    // before the dummy result of this non-returning edge can be observed.
    function uncaught(site: ts.Node): Term {
      need(
        !activeArrows.size && !activeMethods.size && !expressionCalls,
        site,
        'Unhandled throw in a local call',
      )
      const signature = checker.getSignatureFromDeclaration(fn)
      const type = signature && checker.getReturnTypeOfSignature(signature)
      const sort =
        type && checker.isTypeAssignableTo(type, checker.getBooleanType())
          ? 'Bool'
          : type && checker.isTypeAssignableTo(type, checker.getStringType())
            ? 'Text'
            : type && checker.isTypeAssignableTo(type, checker.getNumberType())
              ? 'Number'
              : 'Int'
      return {
        kind: 'assert',
        condition: flag(false),
        code: 'NO_NORMAL_RETURN',
        body: inert(sort, site),
        sort,
        site: span(site),
      }
    }
    function project(scope: Scope, inner: Scope): Scope {
      return new Map([...scope].map(([name, value]) => [name, inner.get(name) ?? value]))
    }
    function block(
      stmts: readonly ts.Statement[],
      outer: Scope,
      depth = 0,
      mutable = new Set<string>(),
      after?: Continuation,
      loopExit?: LoopExit,
      handlers: Handlers = {},
    ): Term {
      need(
        depth < 128 && stmts.length <= 256 && --budget >= 0,
        fn,
        'Certificate block too large',
        'EXPANSION_LIMIT',
      )
      const env = new Map(outer)
      const locals = new Set<string>()
      const copies = new Set<string>()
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
      const binds: (
        | { name: string; arg: Term }
        | { condition: Term; site: ReturnType<typeof span> }
        | { base: Term; key: string; value: Term; site: ReturnType<typeof span> }
      )[] = []
      function bind(name: string, arg: Term, decl?: ts.Node) {
        const id = 'v' + serial++
        env.set(
          name,
          named(
            variable(id, arg.sort),
            decl ?? (env.has(name) ? declarations.get(env.get(name)!) : undefined),
          ),
        )
        if (arg.sort === 'Text' && arg.kind === 'literal') suffixes.set(id, arg)
        binds.push({ name: id, arg })
      }
      const finish = (body: Term) =>
        binds.reduceRight<Term>(
          (body, b) =>
            'base' in b
              ? { kind: 'store', ...b, sort: body.sort, body }
              : 'condition' in b
                ? { kind: 'assert', ...b, code: 'ASSERT_FAILED', sort: body.sort, body }
                : { kind: 'let', sort: body.sort, ...b, body },
          body,
        )
      for (const [i, st] of stmts.entries()) {
        const last = i === stmts.length - 1
        if (!safety)
          for (const tag of t.tags.filter((x) => x.tag === 'assert' && x.node.parent.parent === st)) {
            const condition = expr(tag.expr!, env, tag.checker!)
            need(condition.sort === 'Bool', tag.node, 'Expected boolean assertion', 'INVALID_CONTRACT')
            binds.push({ condition, site: span(tag.node) })
          }
        const rest = (state: Scope): Term =>
          block(stmts.slice(i + 1), state, depth + 1, new Set(mutable), after, loopExit, handlers)
        const arm = (
          part: ts.Statement,
          state: Scope,
          resume: Continuation,
          exit = loopExit,
          write = mutable,
        ): Term =>
          block(
            ts.isBlock(part) ? part.statements : [part],
            state,
            depth + 1,
            new Set(write),
            (inner) => resume(project(state, inner)),
            exit,
            handlers,
          )
        if (ts.isBreakStatement(st) || ts.isContinueStatement(st)) {
          need(loopExit && !st.label, st, 'Unexpected loop jump')
          const jump = ts.isBreakStatement(st) ? loopExit.stop : loopExit.next
          need(jump, st, 'Unexpected continue')
          return finish(jump(env))
        }
        if (asyncFn && !binding && !activeArrows.size && !activeMethods.size && !expressionCalls) {
          const step = asyncStep(st, {
            scope: env,
            checker,
            expr,
            named,
            strict,
            fresh,
            resolved,
            deferred: (body) => {
              const previous = deferred
              deferred = new Set([...mutable].map((name) => env.get(name)!))
              try {
                return body()
              } finally {
                deferred = previous
              }
            },
            resume: rest,
            complete: (v) => (handlers.returned ? strict(v, (ref) => handlers.returned!(env, ref, st)) : v),
            reject: (failure, awaited) => handlers.rejected?.(env, failure, awaited) ?? failure,
            block: (stmts, scope) => {
              expressionCalls++
              try {
                return block(stmts, scope)
              } finally {
                expressionCalls--
              }
            },
          })
          if (step) return finish(step)
        }
        if (safety && !trace && t === root && !activeArrows.size && !activeMethods.size && !expressionCalls) {
          const list = ts.isVariableStatement(st) ? st.declarationList : undefined
          const d =
            list &&
            list.flags & ts.NodeFlags.Const &&
            !(list.flags & ts.NodeFlags.Using) &&
            list.declarations.length === 1
              ? list.declarations[0]
              : undefined
          const x = d ? d.initializer : ts.isExpressionStatement(st) ? st.expression : undefined
          const handle = (id: ts.Expression) =>
            ts.isIdentifier(id) && timerHandles.has(symbol(checker, id)?.valueDeclaration?.resolve()!)
          if (d && x && handle(x)) {
            timerHandles.add(d)
            continue
          }
          if (
            x &&
            ts.isCallExpression(x) &&
            ts.isIdentifier(x.expression) &&
            standard(checker, x.expression) &&
            !(x.flags & ts.NodeFlags.OptionalChain)
          ) {
            const name = x.expression.text
            if (name === 'setTimeout' || name === 'setInterval') {
              const [cb, delay] = x.arguments
              need(
                x.arguments.length === 2 &&
                  ts.isArrowFunction(cb) &&
                  !cb.modifiers?.length &&
                  !cb.parameters.length &&
                  ts.isBlock(cb.body) &&
                  !cb.body.statements.length,
                x,
                'Timer null safety needs an empty callback',
                'UNSUPPORTED_CALLBACK',
              )
              binds.push({ name: fresh(), arg: expect(expr(delay, env, checker), 'Number', delay) })
              if (d) timerHandles.add(d)
              continue
            }
            if (!d && (name === 'clearTimeout' || name === 'clearInterval')) {
              need(x.arguments.length === 1 && handle(x.arguments[0]), x, 'Expected timer handle')
              continue
            }
          }
        }
        if (ts.isEmptyStatement(st)) continue
        if (ts.isThrowStatement(st)) {
          return finish(
            strict(
              expr(st.expression, env, checker),
              (ref) => handlers.raised?.(env, ref, st) ?? uncaught(st),
            ),
          )
        }
        if (ts.isTryStatement(st)) {
          // Run cleanup on every completion. A normal cleanup resumes the
          // saved completion. A return/throw/jump in cleanup replaces it.
          const cleanup = (state: Scope, resume: Continuation): Term => {
            const outer = project(env, state)
            return st.finallyBlock ? arm(st.finallyBlock, outer, resume) : resume(outer)
          }
          const finishTry: Continuation = (state) => cleanup(state, rest)
          const unwind: Handlers = {
            returned: (state, value, site) =>
              cleanup(state, (out) => handlers.returned?.(out, value, site) ?? value),
            raised: (state, value, site) =>
              cleanup(state, (out) => handlers.raised?.(out, value, site) ?? uncaught(site)),
            rejected: (state, failure, awaited) =>
              cleanup(state, (out) => handlers.rejected?.(out, failure, awaited) ?? failure),
          }
          const jump =
            (target: Continuation): Continuation =>
            (state) =>
              cleanup(state, target)
          const jumps = loopExit && { stop: jump(loopExit.stop), next: loopExit.next && jump(loopExit.next) }
          const handler = st.catchClause
          const caught: Completion = (state, value, site) => {
            if (!handler) return unwind.raised!(state, value, site)
            const local = project(env, state)
            const d = handler.variableDeclaration
            if (d) {
              need(ts.isIdentifier(d.name) && !local.has(d.name.text), d, 'Expected fresh catch variable')
              local.set(d.name.text, named(value, d))
            }
            return block(
              handler.block.statements,
              local,
              depth + 1,
              new Set(mutable),
              finishTry,
              jumps,
              unwind,
            )
          }
          // Promise adoption happens after the return has left the try.
          // Only an await turns rejection into a catchable completion.
          const rejected: Handlers['rejected'] = (state, failure, awaited) => {
            if (!awaited || !handler) return unwind.rejected!(state, failure, awaited)
            need(!handler.variableDeclaration, handler, 'Cannot inspect an unknown rejection reason')
            return block(
              handler.block.statements,
              project(env, state),
              depth + 1,
              new Set(mutable),
              finishTry,
              jumps,
              unwind,
            )
          }
          return finish(
            block(st.tryBlock.statements, env, depth + 1, new Set(mutable), finishTry, jumps, {
              ...unwind,
              raised: caught,
              rejected,
            }),
          )
        }
        if (ts.isFunctionDeclaration(st)) {
          need(st.name && st.body && !env.has(st.name.text), st, 'Expected a fresh local function')
          parameters(st)
          closures.set(st, st)
          continue
        }
        if (ts.isBlock(st)) return finish(arm(st, env, rest))
        if (ts.isForOfStatement(st) || ts.isForStatement(st) || ts.isWhileStatement(st)) {
          const writes = new Set(mutable)
          const at = span(st)
          const stop = (state: Scope) => rest(project(env, state))
          const body = st.statement
          function unfold(
            state: Scope,
            limit: number,
            guard: (s: Scope, i: number) => Term,
            enter: (s: Scope, i: number) => Scope,
            update: (s: Scope, more: Continuation) => Term,
          ): Term {
            const go = (state: Scope, i: number): Term => {
              need(--budget >= 0, st, 'Too many loop paths', 'EXPANSION_LIMIT')
              const test = guard(state, i)
              const done = stop(state)
              if (i === limit)
                return {
                  kind: 'assert',
                  condition: branch(test, flag(false), flag(true), st),
                  body: done,
                  sort: done.sort,
                  site: at,
                  code: 'UNROLL_LIMIT',
                }
              const next = (inner: Scope) => update(project(state, inner), (s) => go(s, i + 1))
              const step = arm(body, enter(state, i), next, { next, stop }, writes)
              return { ...branch(test, step, done, st), split: true, site: at }
            }
            return go(state, 0)
          }
          if (ts.isForOfStatement(st)) {
            const list = st.initializer
            need(
              !st.awaitModifier &&
                ts.isVariableDeclarationList(list) &&
                list.flags & ts.NodeFlags.Const &&
                list.declarations.length === 1,
              st,
              'Expected for of with a const binding',
            )
            const decl = list.declarations[0]
            need(ts.isIdentifier(decl.name) && !env.has(decl.name.text), decl, 'Expected fresh binding')
            const key = decl.name.text
            const base = expr(st.expression, env, checker)
            need(typeof base.sort === 'object' && 'list' in base.sort, st, 'Expected dense array')
            const item = base.sort.list
            const bound =
              base.kind === 'array'
                ? base.values.length
                : base.kind === 'variable' && /^x\d+$/.test(base.text)
                  ? (arrayBound({ requires }, Number(base.text.slice(1)))?.max ??
                    (t !== root ? callerBound : undefined))
                  : undefined
            need(bound !== undefined || unroll !== undefined, st, 'Expected array bound')
            const index = (i: number): Term => ({ kind: 'literal', sort: 'Number', text: String(i) })
            return finish(
              strict(base, (a) =>
                unfold(
                  env,
                  bound ?? unroll!,
                  (_, i) => ({
                    kind: 'binary',
                    op: '<',
                    sort: 'Bool',
                    a: index(i),
                    b: { kind: 'length', a, sort: 'Number' },
                  }),
                  (s, i) => new Map(s).set(key, { kind: 'read', a, index: index(i), sort: item, site: at }),
                  (s, next) => next(s),
                ),
              ),
            )
          }
          need(unroll !== undefined, st, 'Use an explicit unrolling budget')
          const test = ts.isWhileStatement(st) ? st.expression : st.condition
          const update = ts.isForStatement(st) ? st.incrementor : undefined
          const run = (state: Scope) =>
            unfold(
              state,
              unroll!,
              (s) => (test ? truth(expr(test, s, checker), test) : flag(true)),
              (s) => s,
              (s, next) => {
                if (!update) return next(s)
                const binary = ts.isBinaryExpression(update)
                need(
                  binary || ts.isPrefixUnaryExpression(update) || ts.isPostfixUnaryExpression(update),
                  update,
                  'Expected numeric update',
                )
                const left = binary ? update.left : update.operand
                const op = binary ? update.operatorToken.getText() : ts.tokenToString(update.operator)
                need(
                  ts.isIdentifier(left) &&
                    writes.has(left.text) &&
                    op &&
                    ['+=', '-=', '=', '++', '--'].includes(op),
                  update,
                  'Expected register assignment',
                )
                const old = s.get(left.text)!
                need(old && num(old.sort), left, 'Expected numeric local')
                const rhs: Term = binary
                  ? expect(expr(update.right, s, checker), old.sort, update)
                  : { kind: 'literal', text: '1', sort: old.sort }
                return strict(
                  op === '='
                    ? rhs
                    : { kind: 'binary', a: old, b: rhs, sort: old.sort, op: op[0], site: span(update) },
                  (ref) => next(new Map(s).set(left.text, ref)),
                )
              },
            )
          if (ts.isForStatement(st) && st.initializer) {
            const list = st.initializer
            need(
              ts.isVariableDeclarationList(list) &&
                list.flags & ts.NodeFlags.Let &&
                list.declarations.length === 1,
              list,
              'Expected single let initializer',
            )
            const d = list.declarations[0]
            need(
              ts.isIdentifier(d.name) && !env.has(d.name.text) && d.initializer,
              d,
              'Expected fresh register',
            )
            const name = d.name.text
            writes.add(name)
            return finish(
              strict(expr(d.initializer, env, checker), (ref) => run(new Map(env).set(name, named(ref, d)))),
            )
          }
          return finish(run(env))
        }
        if (ts.isVariableStatement(st)) {
          const list = st.declarationList
          need(
            list.flags & (ts.NodeFlags.Const | ts.NodeFlags.Let) && !(list.flags & ts.NodeFlags.Using),
            st,
            'Use const or let in a certified function',
          )
          for (const d of list.declarations) {
            need(ts.isIdentifier(d.name) && d.initializer, d, 'Expected a const initializer')
            if (ts.isArrowFunction(d.initializer)) {
              need(list.flags & ts.NodeFlags.Const, d, 'Use a stable function binding')
              parameters(d.initializer)
              closures.set(d, d.initializer)
              continue
            }
            if (
              ts.isNewExpression(d.initializer) &&
              list.flags & ts.NodeFlags.Const &&
              !(ts.isIdentifier(d.initializer.expression) && standard(checker, d.initializer.expression))
            ) {
              const { receiver, methods } = construct(d.initializer, env, checker)
              instances.set(d, methods)
              bind(d.name.text, receiver, d)
              continue
            }
            const arg = expr(d.initializer, env, checker)
            if (frame && typeof arg.sort === 'object')
              need(
                (ts.isIdentifier(d.initializer) ||
                  (ts.isObjectLiteralExpression(d.initializer) &&
                    'fields' in arg.sort &&
                    arg.sort.fields.every(([, field]) => typeof field === 'string'))) &&
                  list.flags & ts.NodeFlags.Const,
                d,
                'Expected stable input alias',
              )
            if (arg.sort === 'Set' || arg.sort === 'Map') {
              need(
                arg.kind === 'collection' && arg.op === 'Collection.copy' && list.flags & ts.NodeFlags.Const,
                d,
                'Use a fresh copy',
              )
              copies.add(d.name.text)
            }
            bind(d.name.text, arg, d)
            if (list.flags & ts.NodeFlags.Let) mutable.add(d.name.text)
          }
        } else if (
          ts.isExpressionStatement(st) &&
          ts.isCallExpression(st.expression) &&
          ts.isIdentifier(st.expression.expression)
        ) {
          const call = st.expression
          const d = symbol(checker, call.expression)?.valueDeclaration?.resolve()
          const cb = d && closures.get(d)
          if (!cb || !cb.body || !ts.isBlock(cb.body)) {
            binds.push({ name: fresh(), arg: expr(call, env, checker) })
            continue
          }
          need(
            cb &&
              cb.body &&
              ts.isBlock(cb.body) &&
              !activeArrows.has(cb) &&
              activeArrows.size < 32 &&
              call.arguments.length === cb.parameters.length &&
              !call.questionDotToken,
            call,
            'Expected local update closure',
          )
          const statements = cb.body.statements
          const args = call.arguments.map((x) => expr(x, env, checker))
          const names = parameters(cb)
          const writes = new Set([...mutable].filter((k) => !names.includes(k)))
          // A discarded call still evaluates its return expression. Return
          // resumes the caller, restoring shadowed caller bindings.
          function resume(state: Scope): Term {
            const out = project(env, state)
            for (const k of names) if (env.has(k)) out.set(k, env.get(k)!)
            return rest(out)
          }
          function updates(state: Scope): Term {
            // Release the recursion guard only while compiling the caller.
            const leave = (inner: Scope) => {
              activeArrows.delete(cb!)
              try {
                return resume(inner)
              } finally {
                activeArrows.add(cb!)
              }
            }
            activeArrows.add(cb!)
            try {
              return block(statements, state, depth + 1, writes, leave, undefined, { returned: leave })
            } finally {
              activeArrows.delete(cb!)
            }
          }
          const invoke = (i: number, inner: Scope): Term => {
            if (i === args.length) return updates(inner)
            if (typeof args[i].sort === 'object')
              need(ts.isIdentifier(call.arguments[i]), call, 'Expected a stable reference')
            return strict(args[i], (value) =>
              invoke(i + 1, new Map(inner).set(names[i], named(value, cb.parameters[i]))),
            )
          }
          return finish(invoke(0, env))
        } else if (
          frame &&
          ts.isExpressionStatement(st) &&
          ((ts.isBinaryExpression(st.expression) && ts.isPropertyAccessExpression(st.expression.left)) ||
            ((ts.isPostfixUnaryExpression(st.expression) || ts.isPrefixUnaryExpression(st.expression)) &&
              ts.isPropertyAccessExpression(st.expression.operand)))
        ) {
          need(!activeMethods.size && !expressionCalls, st, 'No expression call writes')
          const e = st.expression
          const lhs = ts.isBinaryExpression(e) ? e.left : e.operand
          need(
            ts.isPropertyAccessExpression(lhs) && ts.isIdentifier(lhs.expression),
            st,
            'Expected a flat input field',
          )
          const base = read(lhs.expression, env, checker),
            key = lhs.name.text
          const old = expr(lhs, env, checker)
          const op = ts.isBinaryExpression(e) ? e.operatorToken.getText() : ts.tokenToString(e.operator)
          need(
            op && ['=', '+=', '-=', '++', '--'].includes(op) && (op === '=' || num(old.sort)),
            st,
            'Unsupported field update',
          )
          const rhs: Term = ts.isBinaryExpression(e)
            ? expect(expr(e.right, env, checker), old.sort, e.right)
            : { kind: 'literal', sort: old.sort, text: '1' }
          const value: Term =
            op === '=' ? rhs : { kind: 'binary', op: op[0], a: old, b: rhs, sort: old.sort, site: span(st) }
          binds.push({ base, key, value, site: span(st) })
        } else if (
          ts.isExpressionStatement(st) &&
          ts.isCallExpression(st.expression) &&
          ts.isPropertyAccessExpression(st.expression.expression)
        ) {
          const call = st.expression,
            m = st.expression.expression
          need(
            ts.isIdentifier(m.expression) &&
              copies.has(m.expression.text) &&
              standard(checker, m.name) &&
              !(call.flags & ts.NodeFlags.OptionalChain),
            m,
            'Expected fresh collection',
          )
          const name = m.expression.text
          const base = read(m.expression, env, checker)
          const op = m.name.text
          need(
            (op === 'delete' || op === (base.sort === 'Set' ? 'add' : 'set')) &&
              call.arguments.length === (op === 'set' ? 2 : 1),
            m,
            'Expected functional update',
          )
          bind(name, {
            kind: 'collection',
            op: op === 'set' ? 'Collection.set' : op === 'add' ? 'Collection.add' : 'Collection.delete',
            args: [base, ...call.arguments.map((x) => expect(expr(x, env, checker), 'Int', x))],
            sort: base.sort,
            site: span(call),
          })
        } else if (
          ts.isExpressionStatement(st) &&
          (ts.isPostfixUnaryExpression(st.expression) || ts.isPrefixUnaryExpression(st.expression))
        ) {
          const { operand, operator } = st.expression
          need(
            ts.isIdentifier(operand) &&
              mutable.has(operand.text) &&
              (operator === ts.SyntaxKind.PlusPlusToken || operator === ts.SyntaxKind.MinusMinusToken),
            st,
            'Expected standalone local increment',
          )
          const a = env.get(operand.text)!
          need(num(a.sort), st, 'Expected a numeric register')
          bind(operand.text, {
            kind: 'binary',
            op: operator === ts.SyntaxKind.PlusPlusToken ? '+' : '-',
            a,
            b: { kind: 'literal', sort: a.sort, text: '1' },
            sort: a.sort,
            site: span(st),
          })
        } else if (ts.isExpressionStatement(st) && ts.isBinaryExpression(st.expression)) {
          const { left, right, operatorToken } = st.expression,
            op = operatorToken.getText()
          if (!['=', '+=', '-=', '*='].includes(op)) {
            binds.push({ name: fresh(), arg: expr(st.expression, env, checker) })
            continue
          }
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
        } else if (ts.isExpressionStatement(st)) {
          binds.push({ name: fresh(), arg: expr(st.expression, env, checker) })
        } else if (ts.isReturnStatement(st)) {
          const result = st.expression ? expr(st.expression, env, checker) : absent(2, 'Int', st)
          return finish(
            handlers.returned ? strict(result, (ref) => handlers.returned!(env, ref, st)) : result,
          )
        } else if (ts.isSwitchStatement(st)) {
          const value = expr(st.expression, env, checker)
          need(typeof value.sort === 'string', st, 'Scalar discriminant required')
          const name = 'v' + serial++
          const ref = variable(name, value.sort)
          const cases = st.caseBlock.clauses
          need(
            cases.length <= 32 && !cases.some((c) => c.statements.some((s) => ts.isVariableStatement(s))),
            st,
            'Unsupported case scope',
          )
          function path(start: number) {
            const body = cases.slice(start).flatMap((clause) => [...clause.statements])
            const stop = (state: Scope) => rest(project(env, state))
            return block(
              body,
              env,
              depth + 1,
              new Set(mutable),
              stop,
              { stop, next: loopExit?.next },
              handlers,
            )
          }
          const fallback = cases.findIndex((c) => ts.isDefaultClause(c))
          let body: Term
          if (
            fallback < 0 &&
            last &&
            !after &&
            cases.length &&
            value.kind === 'field' &&
            value.i === 0 &&
            typeof value.a.sort === 'object' &&
            'fields' in value.a.sort &&
            value.a.sort.variants
          ) {
            const labels = cases.flatMap((c) =>
              ts.isCaseClause(c) && ts.isStringLiteral(c.expression) ? [c.expression.text] : [],
            )
            need(
              value.a.sort.variants.every((v) => labels.includes(v.label)),
              st,
              'Expected exhaustive discriminant cases',
            )
            // Even a statically exhaustive switch retains the unmatched
            // edge until Lean proves it unreachable in the input domain.
            const sort = path(0).sort
            need(
              typeof sort === 'string' && ['Int', 'Number', 'Text', 'Bool'].includes(sort),
              st,
              'Expected scalar switch result',
            )
            const unreachable: Term = {
              kind: 'literal',
              sort,
              text: sort === 'Text' ? '' : sort === 'Bool' ? 'false' : '0',
            }
            body = {
              kind: 'assert',
              condition: flag(false),
              code: 'MODEL_PRECONDITION',
              site: span(st),
              body: unreachable,
              sort,
            }
          } else body = path(fallback < 0 ? cases.length : fallback)
          for (let j = cases.length - 1; j >= 0; j--) {
            const c = cases[j]
            if (!ts.isCaseClause(c)) continue
            const b = expect(expr(c.expression, env, checker), value.sort, c)
            const test: Term = {
              kind: 'binary',
              op: '===',
              a: ref,
              b,
              sort: 'Bool',
              site: span(c.expression),
            }
            body = { ...branch(test, path(j), body, c), split: true }
          }
          return finish({ kind: 'let', name, arg: value, body, sort: body.sort })
        } else if (ts.isIfStatement(st)) {
          // One strict join binding for a conditional local update. The
          // non-taken edge passes the old value, including zero and false.
          const single = (s: ts.Statement) =>
            ts.isBlock(s) && s.statements.length === 1 ? s.statements[0] : s
          const matchingAssignment = (s: ts.Statement, left: ts.Expression) =>
            ts.isExpressionStatement(s) &&
            ts.isBinaryExpression(s.expression) &&
            s.expression.left.getText() === left.getText()
          const update = single(st.thenStatement)
          if (
            !frame &&
            !t.tags.some((tag) => tag.tag === 'assert') &&
            !last &&
            ts.isExpressionStatement(update) &&
            ts.isBinaryExpression(update.expression) &&
            ['=', '+=', '-=', '*='].includes(update.expression.operatorToken.getText()) &&
            (!st.elseStatement || matchingAssignment(single(st.elseStatement), update.expression.left))
          ) {
            const left = update.expression.left
            need(ts.isIdentifier(left) && mutable.has(left.text), update, 'Expected local assignment')
            const old = env.get(left.text)!
            function assigned(s: ts.Statement): Term {
              need(
                ts.isExpressionStatement(s) && ts.isBinaryExpression(s.expression),
                s,
                'Expected assignment',
              )
              const e = s.expression,
                op = e.operatorToken.getText()
              need(
                ts.isIdentifier(e.left) &&
                  e.left.text === left.getText() &&
                  ['=', '+=', '-=', '*='].includes(op),
                s,
                'Expected the same register on both branches',
              )
              const b = expect(expr(e.right, env, checker), old.sort, s)
              if (op === '=') return b
              need(num(old.sort), s, 'Expected numeric assignment')
              return { kind: 'binary', sort: old.sort, op: op[0], a: old, b, site: span(s) }
            }
            bind(
              left.text,
              branch(
                truth(expr(st.expression, env, checker), st.expression),
                assigned(update),
                st.elseStatement ? assigned(single(st.elseStatement)) : old,
                st,
              ),
            )
            continue
          }
          if (after || !last)
            return finish(
              branch(
                truth(expr(st.expression, env, checker), st.expression),
                arm(st.thenStatement, env, rest),
                st.elseStatement ? arm(st.elseStatement, env, rest) : rest(env),
                st,
              ),
            )
          const returning = (s: ts.Statement) =>
            block(
              ts.isBlock(s) ? s.statements : [s],
              env,
              depth + 1,
              new Set(mutable),
              undefined,
              loopExit,
              handlers,
            )
          need(
            st.elseStatement ? last : !last,
            st,
            'Both branches must return, or follow an early return with its fallback',
          )
          return finish(
            branch(
              truth(expr(st.expression, env, checker), st.expression),
              returning(st.thenStatement),
              st.elseStatement
                ? returning(st.elseStatement)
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
      if (after) return finish(after(env))
      throw new Failure(fn, 'UNSUPPORTED_CONTROL_FLOW', 'Missing terminal return')
    }
    function contract(tag: Tag, result?: Sort): Term {
      const n = tag.expr!
      try {
        if (!result) {
          const inputs = t.tags.some((t) => t.tag === 'initial') ? new Map([...scope].slice(0, 1)) : scope
          return expect(expr(n, inputs, tag.checker!), 'Bool', tag.node)
        }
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
        if (returned) resultBinders.add(n.parameters[0])
        need(
          !n.type && !n.parameters[0].type && !scope.has(name),
          tag.node,
          'Expected a fresh untyped result binder',
          'INVALID_CONTRACT',
        )
        return expect(
          expr(
            n.body,
            new Map(scope).set(name, named(variable('result', result), n.parameters[0])),
            tag.checker!,
          ),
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
    let requires = t.tags
      .filter((x) => x.tag === 'requires')
      .map((x) => ({ source: span(x.node), term: contract(x) }))
    // A caller bound is an expansion budget only. The actual array length
    // must still satisfy the cutoff at every call site, even in contracts.
    if (t === root)
      for (const [i] of args.entries()) {
        const bound = arrayBound({ requires }, i)
        if (bound) callerBound = Math.max(bound.max, callerBound ?? 0)
      }
    function implementation(stmts: readonly ts.Statement[]): Term {
      // Lift the closure into a separate definition. The strict prefix
      // computes a snapshot of its environment at the point of return.
      const last = stmts.at(-1)
      const value = last && ts.isReturnStatement(last) && last.expression
      const decl = value && ts.isIdentifier(value) && symbol(checker, value)?.valueDeclaration?.resolve()
      const arrow =
        value && ts.isArrowFunction(value)
          ? value
          : decl &&
              ts.isVariableDeclaration(decl) &&
              decl.initializer &&
              ts.isArrowFunction(decl.initializer) &&
              ts.isVariableStatement(decl.parent.parent) &&
              decl.parent.parent.parent === last?.parent
            ? decl.initializer
            : undefined
      if (arrow) {
        const formal = parameters(arrow)
        const prefix = stmts.slice(0, -1)
        need(
          t === root &&
            !binding &&
            !safety &&
            !asyncFn &&
            !frame &&
            prefix.every((st) => ts.isVariableStatement(st) || ts.isExpressionStatement(st)) &&
            !t.tags.some((tag) => tag.tag !== 'requires' && tag.tag !== 'prove'),
          arrow,
          'Expected a scalar closure with a straight-line prefix',
        )
        return block(prefix, scope, 0, new Set(), (env) => {
          const entries = [...env].filter(([name]) => !formal.includes(name))
          need(
            entries.length <= 32 &&
              entries.every(
                ([, v]) =>
                  v.kind === 'variable' && ['Int', 'Number', 'Bool', 'Text'].includes(String(v.sort)),
              ),
            arrow,
            'Expected scalar captures',
          )
          const inputs = entries.map(([, v]) => v.sort)
          const local: Scope = new Map(
            entries.map(([name, v], i) => [name, named(variable('x' + i, v.sort), declarations.get(v))]),
          )
          for (const [i, p] of arrow.parameters.entries()) {
            need(p.type, p, 'Expected typed closure parameter')
            const sort = parseSort(p.type, checker)
            need(typeof sort === 'string', p, 'Expected scalar closure parameter')
            local.set(formal[i], named(variable('x' + inputs.length, sort), p))
            inputs.push(sort)
          }
          const body = ts.isBlock(arrow.body)
            ? block(arrow.body.statements, local)
            : expr(arrow.body, local, checker)
          need(typeof body.sort === 'string' && done.size < 128, arrow, 'Expected scalar closure result')
          returned = {
            id: 'f' + done.size,
            key: label + '@returned',
            source: span(arrow),
            sha256: sha256(sf.text),
            args: inputs,
            names: [...entries.map(([name]) => name), ...formal],
            requires: [],
            posts: [],
            body,
            pure: true,
          }
          done.set(returned.key, returned)
          if (!entries.length) return flag(false)
          return {
            kind: 'record',
            sort: { fields: entries.map(([, v], i) => ['capture' + i, v.sort]) },
            values: entries.map(([, v]) => v),
            site: span(arrow),
          }
        })
      }
      // A null-safety target may complete without a value. Preserve all
      // strict computations and merge only the observation of its exit.
      if (safety && t === root && !trace) {
        const exit = () => flag(true)
        return block(stmts, scope, 0, new Set(), exit, undefined, {
          returned: exit,
          raised: exit,
          rejected: exit,
        })
      }
      return block(stmts, scope)
    }
    const stmts = fn.body.statements
    const [init, loop] = stmts
    let iteration: Iteration | undefined
    let exit: Term | undefined
    const invariants = t.tags.filter((x) => x.tag === 'invariant')
    const ranks = t.tags.filter((x) => x.tag === 'decreases')
    const annotatedLoop = stmts.find(ts.isWhileStatement)
    const infer =
      !binding &&
      !safety &&
      unroll === undefined &&
      !invariants.length &&
      !ranks.length &&
      !asyncFn &&
      !frame &&
      !tree &&
      t.tags.every((tag) => tag.tag === 'requires' || tag.tag === 'prove')
    // Retain the same explicit single-register lowering with and without TsCert.
    const singleTail =
      t === root &&
      args.length === 1 &&
      init &&
      ts.isIfStatement(init) &&
      loop &&
      ts.isReturnStatement(loop) &&
      loop.expression &&
      ts.isCallExpression(loop.expression)
    const tail = infer && !annotatedLoop && !singleTail ? tailCall(fn, checker, args, names, expr) : undefined
    // The register order is the declaration order. Keep the one-cell ABI for TsCert.
    // The body of an iteration is its exit expression in the state scope.
    if (tree) {
      const arms = tree.cases.map(({ label: tag, fields, expression, projection }) => {
        projectTree = projection
        const body = expect(expr(expression, new Map(), checker), 'Int', expression)
        projectTree = undefined
        const id = 'f' + done.size,
          key = label + '@arm' + done.size
        done.set(key, {
          id,
          key,
          source: span(expression),
          sha256: sha256(sf.text),
          args: fields.map(() => 'Int'),
          names: fields.map((f) => f.name),
          requires: [],
          posts: [],
          body,
          pure: true,
        })
        return { label: tag, fields, fn: id }
      })
      exit = { kind: 'fold', tag: tree.tag, arms, sort: 'Int', site: span(fn) }
    } else if (tail) {
      iteration = tail.iteration
      exit = tail.exit
    } else if (annotatedLoop && (unroll === undefined || invariants.length || ranks.length)) {
      const loop = annotatedLoop,
        ret = stmts.at(-1)!
      need(
        (t === root || infer) &&
          stmts.at(-2) === loop &&
          ts.isReturnStatement(ret) &&
          ret.expression &&
          (infer || (invariants.length && ranks.length === 1)),
        loop,
        'Expected let, annotated while and return',
      )
      const regs = new Map<string, ts.VariableDeclaration>()
      for (const st of stmts.slice(0, -2)) {
        need(
          ts.isVariableStatement(st) && st.declarationList.flags & ts.NodeFlags.Let,
          st,
          'Expected initialized registers',
        )
        for (const d of st.declarationList.declarations) {
          need(
            ts.isIdentifier(d.name) && d.initializer && !scope.has(d.name.text) && !regs.has(d.name.text),
            d,
            'Expected fresh register',
          )
          regs.set(d.name.text, d)
        }
      }
      need(regs.size && regs.size <= 12, loop, 'Expected one to twelve registers')
      const keys = [...regs.keys()]
      const single = keys.length === 1 ? expr(regs.get(keys[0])!.initializer!, scope, checker) : undefined
      const sort: Sort = single ? single.sort : { fields: keys.map((k) => [k, 'Int']) }
      need(keys.length !== 1 || num(sort), loop, 'Expected numeric register')
      const pack = (env: Scope): Term => {
        if (keys.length === 1) return expect(env.get(keys[0])!, sort, loop)
        return { kind: 'record', sort, values: keys.map((k) => expect(env.get(k)!, 'Int', regs.get(k)!)) }
      }
      const start = single ?? block(stmts.slice(0, -2), scope, 0, new Set(), pack)
      const cell = variable('state', sort)
      const context = new Map(scope)
      keys.forEach((k, i) =>
        context.set(
          k,
          named(
            keys.length === 1 ? cell : { kind: 'field', a: cell, i, sort: 'Int', site: span(regs.get(k)!) },
            regs.get(k),
          ),
        ),
      )
      const body = loop.statement
      const updates = ts.isBlock(body) ? body.statements : [body]
      need(updates.length, body, 'Expected loop update')
      function checkUpdate(st: ts.Statement) {
        if (ts.isBlock(st)) st.statements.forEach(checkUpdate)
        else if (ts.isIfStatement(st)) {
          checkUpdate(st.thenStatement)
          if (st.elseStatement) checkUpdate(st.elseStatement)
        } else
          need(
            ts.isExpressionStatement(st) && !ts.isCallExpression(st.expression),
            st,
            'Expected a local register update',
          )
      }
      updates.forEach(checkUpdate)
      let step = block(updates, context, 0, new Set(keys), pack)
      if (step.kind === 'let' && step.body.kind === 'variable' && step.body.text === step.name)
        step = step.arg
      need(
        t.tags.every((tag) => tag.tag !== 'assert' || tag.node.parent.parent === ret),
        loop,
        'Only exit assertions supported for induction',
      )
      const inv = invariants
        .map((tag) => expect(expr(tag.expr!, context, tag.checker!), 'Bool', tag.node))
        .reduceRight((b, a) => branch(a, b, flag(false), loop), flag(true))
      exit = block([ret], context)
      const transition = {
        kind: 'while' as const,
        start,
        step,
        guard: truth(expr(loop.expression, context, checker), loop.expression),
      }
      if (infer) {
        need(
          context.get(keys[0])!.sort === 'Int' && args.every((s) => s === 'Int'),
          fn,
          'Expected bigint registers',
        )
        iteration = { ...transition, infer: true }
      } else {
        const rank = expr(ranks[0].expr!, context, ranks[0].checker!)
        need(num(rank.sort), loop, 'Expected an integral rank')
        iteration = { ...transition, inv, rank }
      }
    } else if (
      unroll === undefined &&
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
        rank = named(variable('state', args[0]), fn.parameters[0])
      const context = new Map([[fn.parameters[0].name.getText(), rank]])
      const inv = t.tags
        .filter((x) => x.tag === 'requires')
        .map((tag) => expect(expr(tag.expr!, context, tag.checker!), 'Bool', tag.node))
        .reduceRight((b, a) => branch(a, b, flag(false), fn), flag(true))
      exit = expr(stop.expression, context, checker)
      iteration = {
        kind: 'tail',
        start,
        rank,
        inv,
        step: expect(expr(call.arguments[0], context, checker), args[0], call),
        guard: branch(expr(init.expression, context, checker), flag(false), flag(true), init),
      }
    } else need(!invariants.length && !ranks.length, fn, 'Unexpected loop contracts')
    const traceBody =
      trace && t === root ? ownership(fn, checker, scope, expr, resources, trace.target) : undefined
    if (traceBody)
      need(
        !iteration && !asyncFn && !t.tags.some((x) => x.tag === 'assert'),
        fn,
        'Expected synchronous ownership scope',
      )
    const region =
      frame || iteration || traceBody
        ? undefined
        : localHeap(fn, scope, checker, t === root ? resources : {}, expr)
    if (t.tags.some((x) => x.tag === 'assert'))
      need(
        !region &&
          (!iteration || iteration.kind === 'while') &&
          !fn.body.statements.some((s) => ts.isTryStatement(s)),
        fn,
        'Assertions require explicit statement lowering',
      )
    if (t === root && !traceBody && Object.keys(resources).length)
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
    }
    let body = page?.body ?? exit ?? traceBody ?? region ?? implementation(stmts)
    if (binding && !page) {
      const signature = checker.getSignatureFromDeclaration(fn)
      const result = signature && checker.getReturnTypeOfSignature(signature)
      const expected = {
        Text: () => checker.getStringType(),
        Bool: () => checker.getBooleanType(),
        Number: () => checker.getNumberType(),
        Int: () => checker.getBigIntType(),
      }
      need(
        result &&
          !(result.flags & (TypeFlags.Any | TypeFlags.Unknown)) &&
          (typeof body.sort === 'string'
            ? Object.hasOwn(expected, body.sort) &&
              checker.isTypeAssignableTo(result, expected[body.sort as keyof typeof expected]())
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
      if (restricted(args[1]))
        body = branch({ kind: 'domain', sort: 'Bool', inputs: [1], sorts: args }, body, page.inputs[0], fn)
    }
    const initial = t.tags.find((x) => x.tag === 'initial')
    let seed = initial ? expr(initial.expr!, new Map(), initial.checker!) : (page?.seed ?? extension?.seed)
    // Evaluate record initializers in source order, then project state in
    // the declared layout order used by both Reach and its invariant.
    function stateOrder(value: Term, sort: Sort): Term {
      if (same(value.sort, sort)) return value
      const actual = value.sort
      need(
        typeof sort === 'object' &&
          'fields' in sort &&
          typeof actual === 'object' &&
          'fields' in actual &&
          !actual.nullable &&
          !actual.optional &&
          !actual.variants &&
          !actual.tuple &&
          !actual.settlement &&
          actual.fields.length === sort.fields.length,
        fn,
        'Incompatible state shape',
      )
      return strict(value, (ref) => ({
        kind: 'record',
        sort,
        values: sort.fields.map(([name, field]) => {
          const i = actual.fields.findIndex(([key]) => key === name)
          need(i >= 0, fn, 'Missing state field ' + name)
          return stateOrder({ kind: 'field', a: ref, i, sort: actual.fields[i][1] }, field)
        }),
      }))
    }
    if (initial && seed && args.length) {
      seed = stateOrder(seed, args[0])
      body = stateOrder(body, args[0])
    }
    if (seed)
      need(
        (!!extension || t.tags.filter((x) => x.tag === 'initial').length === 1) &&
          t === root &&
          !iteration &&
          args.length >= 1 &&
          same(seed.sort, args[0]) &&
          same(seed.sort, body.sort) &&
          (page ||
            args
              .slice(1)
              .every(
                (s, i) => s === 'Bool' || s === 'Int' || s === 'Number' || (s === 'Text' && !!allowed[i + 1]),
              )) &&
          !asyncFn,
        fn,
        'Expected a synchronous transition with scalar events',
      )

    need(!(typeof body.sort === 'object' && 'promise' in body.sort), fn, 'No implicit Promise assimilation')
    // Existing JSDoc remains an independent target. A rule must also
    // establish any original call preconditions throughout its own domain.
    const posts = extension
      ? t.tags.some((x) => x.tag === 'requires')
        ? [
            {
              source: span(fn),
              term: requires.reduceRight((b, a) => branch(a.term, b, flag(false), fn), flag(true)),
            },
          ]
        : []
      : t.tags
          .filter((x) => !safety && x.tag === 'prove')
          .map((x) => ({ source: span(x.node), term: contract(x, body.sort) }))
    if (extension) {
      requires = extension.pre ? [{ source: span(fn), term: extension.pre }] : []
    }
    need(
      safety || extension || posts.length || (t !== root && !t.tags.length),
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
      returned: returned?.id,
      frame,
      allowed: allowed.some(Boolean) ? allowed : undefined,
      fieldDomains: fieldDomains.length ? fieldDomains : undefined,
      lemma: t.tags.some((x) => x.tag === 'lemma') || undefined,
      pure: t.tags.some((x) => x.tag === 'pure') || frame?.length === 0,
      products,
      policy: extension?.policy,
      events: page?.events,
      mappingIndices: page?.mappingIndices,
      id: 'f' + done.size,
      key: label,
      iteration,
      seed,
      source: span(fn),
      sha256: sha256(sf.text),
      args,
      names: page ? ['state', 'event'] : names,
      requires,
      body,
      posts,
    }
    done.set(key, def)
    visiting.delete(declaration)
    return def
  }
  const main = visit(root)
  const program = [...done.values()]
  return {
    schema: 'ts2lean.core/1',
    root: main.id,
    program,
  }
}
