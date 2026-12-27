import * as ts from 'typescript/unstable/ast'
import type { Checker } from 'typescript/unstable/sync'
import type { Term, Sort } from './certify.js'
import type { Mapping, RuleRef } from './rules.js'
import { at, requireModel as need } from './project.js'
import { domain, same } from './certificate-data.js'

// Match imports by their lexical symbol, not by spelling. A local binding
// with the same name must never inherit a framework API's meaning.
function imported(c: Checker, n: ts.Node, ref: RuleRef) {
  if (!ts.isIdentifier(n)) return false
  const sym = c.getSymbolAtLocation(n)
  const spec = sym?.declarations[0]?.resolve()
  if (!spec || !ts.isImportSpecifier(spec) || spec.isTypeOnly || sym?.declarations.length !== 1) return false
  const decl = spec.parent.parent.parent
  return (
    ts.isImportDeclaration(decl) &&
    ts.isStringLiteral(decl.moduleSpecifier) &&
    decl.moduleSpecifier.text === ref.file &&
    (spec.propertyName ?? spec.name).text === ref.export
  )
}
function unwrap(n: ts.Expression): ts.Expression {
  while (ts.isParenthesizedExpression(n)) n = n.expression
  return n
}
export function lowerPage(
  fn: ts.FunctionDeclaration,
  checker: Checker,
  mappings: readonly Mapping[],
  snapshots: boolean,
  expr: (n: ts.Expression, scope: Map<string, Term>, checker: Checker) => Term,
) {
  const used = new Set<number>()
  function matches(test: (mapping: Mapping) => boolean) {
    const index = mappings.findIndex(test)
    if (index < 0) return false
    used.add(index)
    return true
  }
  const stmts = fn.body!.statements
  const ret = stmts.at(-1)
  need(
    fn.parameters.length === 0 &&
      stmts.length >= 2 &&
      stmts.length <= 9 &&
      ret &&
      ts.isReturnStatement(ret) &&
      ret.expression,
    fn,
    'Expected 1..8 state declarations and a returned JSX tree',
  )
  const slots = stmts.slice(0, -1).map((decl) => {
    need(
      ts.isVariableStatement(decl) &&
        decl.declarationList.flags & ts.NodeFlags.Const &&
        !(decl.declarationList.flags & ts.NodeFlags.Using) &&
        decl.declarationList.declarations.length === 1,
      decl,
      'Expected a const state declaration',
    )
    const { name, initializer: hook } = decl.declarationList.declarations[0]
    need(
      ts.isArrayBindingPattern(name) &&
        name.elements.length === 2 &&
        hook &&
        ts.isCallExpression(hook) &&
        !hook.questionDotToken &&
        hook.arguments.length === 1 &&
        matches((m) => m.kind === 'stateHook' && imported(checker, hook.expression, m.symbol)),
      decl,
      'Unrecognized state hook or destructuring',
    )
    const [value, set] = name.elements.map((e) => {
      need(
        ts.isBindingElement(e) && e.name && ts.isIdentifier(e.name) && !e.initializer && !e.dotDotDotToken,
        e,
        'Expected direct state binding',
      )
      return e.name
    })
    const setter = checker.getSymbolAtLocation(set)
    const seed = expr(hook.arguments[0], new Map(), checker)
    need(setter && typeof seed.sort === 'string', hook, 'Use a scalar state initializer')
    return { name: value.text, setter: setter.id, seed }
  })
  const stateSort: Sort =
    slots.length === 1 ? slots[0].seed.sort : { fields: slots.map((s) => [s.name, s.seed.sort]) }
  const seed: Term =
    slots.length === 1 ? slots[0].seed : { kind: 'record', sort: stateSort, values: slots.map((s) => s.seed) }
  const state: Term = { kind: 'variable', text: 'x0', sort: stateSort }
  function field(a: Term, i: number): Term {
    need(typeof a.sort === 'object' && 'fields' in a.sort, fn, 'Expected event or state record')
    return { kind: 'field', a, i, sort: a.sort.fields[i][1] }
  }
  const slot = (a: Term, i: number) => (slots.length === 1 ? a : field(a, i))
  // A page uses at most one scalar payload type. Other IDs and invalid
  // snapshots stutter. Captured values are never read from current state.
  const fields: [string, Sort][] = [['id', 'Int']]
  if (snapshots) fields.push(['snapshot', stateSort])
  const payloads = new Set(
    mappings.flatMap((m) => (m.kind === 'eventProperty' && m.payload !== 'none' ? [m.payload] : [])),
  )
  need(payloads.size <= 1, fn, 'Use one scalar payload type per page mapping set')
  const payload = [...payloads][0]
  if (payload)
    fields.push(['payload', payload === 'boolean' ? 'Bool' : payload === 'bigint' ? 'Int' : 'Number'])
  const event: Term = { kind: 'variable', text: 'x1', sort: fields.length === 1 ? 'Int' : { fields } }
  const id = fields.length === 1 ? event : field(event, 0)
  const snapshot = snapshots ? field(event, 1) : undefined
  const events: { node: ts.Node; update: Term }[] = []
  function walk(n: ts.Node) {
    if (ts.isJsxText(n)) return
    need(
      ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n),
      n,
      'Expected a static JSX tree without dynamic children',
    )
    const tag = ts.isJsxElement(n) ? n.openingElement : n
    for (const p of tag.attributes.properties) {
      need(ts.isJsxAttribute(p) && ts.isIdentifier(p.name), p, 'No spread attributes in a page rule')
      const attr = p.name.text
      const init = p.initializer
      if (!/^on[A-Z]/.test(attr) && (!init || ts.isStringLiteral(init))) continue
      const mi = mappings.findIndex(
        (m) => m.kind === 'eventProperty' && m.prop === attr && imported(checker, tag.tagName, m.component),
      )
      const m = mappings[mi]
      need(
        m?.kind === 'eventProperty' && init && ts.isJsxExpression(init) && init.expression,
        p,
        'Unmapped event or dynamic attribute',
      )
      used.add(mi)
      const handler = unwrap(init.expression)
      need(
        ts.isArrowFunction(handler) &&
          !handler.modifiers?.length &&
          !handler.typeParameters &&
          !ts.isBlock(handler.body) &&
          handler.parameters.length === (m.payload === 'none' ? 0 : 1),
        handler,
        'Expected synchronous event arrow matching payload',
      )
      const call = unwrap(handler.body)
      need(
        ts.isCallExpression(call) &&
          !call.typeArguments &&
          !call.questionDotToken &&
          ts.isIdentifier(call.expression) &&
          call.arguments.length === 1,
        handler,
        'Expected one direct state update',
      )
      const setter = checker.getSymbolAtLocation(call.expression)
      const index = slots.findIndex((s) => s.setter === setter?.id)
      need(index >= 0, call, 'Unrecognized setter')
      const arg = unwrap(call.arguments[0])
      const scope = new Map<string, Term>()
      if (snapshot) slots.forEach((s, i) => scope.set(s.name, slot(snapshot, i)))
      if (handler.parameters.length) {
        const param = handler.parameters[0]
        need(
          ts.isIdentifier(param.name) && !param.dotDotDotToken && !param.questionToken && !param.initializer,
          param,
          'Expected plain payload parameter',
        )
        const type = checker.getTypeAtLocation(param.name)
        need(type && checker.typeToString(type, param) === m.payload, param, 'Callback payload type mismatch')
        scope.set(param.name.text, field(event, fields.length - 1))
      }
      let rhs = arg
      if (ts.isArrowFunction(arg)) {
        const param = arg.parameters[0]
        need(
          !arg.modifiers?.length &&
            !arg.typeParameters &&
            arg.parameters.length === 1 &&
            ts.isIdentifier(param.name) &&
            !param.dotDotDotToken &&
            !param.initializer &&
            !param.questionToken &&
            !ts.isBlock(arg.body),
          arg,
          'Expected one plain updater parameter',
        )
        scope.set(param.name.text, slot(state, index))
        rhs = arg.body
      }
      // Do not equate render-time captures with the current state.
      const update = expr(rhs, scope, checker)
      need(
        same(update.sort, slots[index].seed.sort) && events.length < 32,
        arg,
        'Expected at most 32 updates of the state type',
      )
      const next: Term =
        slots.length === 1
          ? update
          : {
              kind: 'record',
              sort: stateSort,
              values: slots.map((_, i) => (i === index ? update : slot(state, i))),
            }
      events.push({ node: p, update: next })
    }
    if (ts.isJsxElement(n)) n.children.forEach(walk)
  }
  walk(unwrap(ret.expression))
  need(events.length, fn, 'Page rule matched no handlers')
  const body = events.reduceRight<Term>(
    (no, { update }, i) => ({
      kind: 'if',
      sort: state.sort,
      test: {
        kind: 'binary',
        op: '===',
        sort: 'Bool',
        a: id,
        b: { kind: 'literal', sort: 'Int', text: String(i) },
      },
      yes: update,
      no,
    }),
    state,
  )
  return {
    seed,
    body,
    inputs: [state, event],
    snapshot,
    guards: domain(event.sort, 'x1'),
    events: events.map((e) => at(e.node)),
    mappingIndices: [...used],
  }
}
