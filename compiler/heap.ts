import { writeOf, type Write } from './scriptc.js'
import * as ts from 'typescript/unstable/ast'
import type { Checker } from 'typescript/unstable/sync'
import { requireModel as need } from './project.js'
import { symbol } from './bind.js'
import type { Term, Access } from '../src/protocol/program.js'
import { same, num } from '../src/protocol/program.js'

type Ref = { id: number; root: number; release?: string }
// Straight-line local region. Alias identities are independently replayed in
// Lean. Ref values never leave this region, including through a helper call.
export function localHeap(
  fn: ts.FunctionDeclaration,
  scope: Map<string, Term>,
  c: Checker,
  resources: Record<string, string>,
  expr: (n: ts.Expression, env: Map<string, Term>, c: Checker) => Term,
  updated: (write: Write, old: Term, rhs: Term) => Term,
): Extract<Term, { kind: 'region' }> | undefined {
  const stmts = fn.body!.statements
  if (
    !Object.keys(resources).length &&
    !stmts.some(
      (st) =>
        ts.isExpressionStatement(st) &&
        ts.isBinaryExpression(st.expression) &&
        ts.isPropertyAccessExpression(st.expression.left),
    )
  )
    return
  const env = new Map(scope),
    refs = new Map<string, Ref>(),
    cells = new Map<number, Term>()
  const binds: { name: string; arg: Term }[] = [],
    ops: Access[] = []
  function bind(arg: Term): Term {
    const name = 'slot' + binds.length
    binds.push({ name, arg })
    return { kind: 'variable', sort: arg.sort, text: name }
  }
  function address(n: ts.Identifier) {
    const ref = refs.get(n.text)
    need(ref && !ref.release, n, 'Only fresh record fields can be accessed')
    ops.push(['use', ref.id, ref.root])
    return ref.root
  }
  function evaluate(n: ts.Expression): Term {
    function check(node: ts.Node) {
      need(!ts.isCallExpression(node), node, 'Calls may escape local storage')
      if (ts.isIdentifier(node) && refs.has(node.text)) {
        const p = node.parent
        if (ts.isPropertyAccessExpression(p) && p.name === node) return
        need(
          ts.isPropertyAccessExpression(p) && p.expression === node,
          node,
          'Reference escape or unknown alias',
        )
        env.set(node.text, cells.get(address(node))!)
      }
      node.forEachChild(check)
    }
    check(n)
    const t = expr(n, env, c)
    need(typeof t.sort === 'string', n, 'Expected a scalar value')
    return t
  }
  function external(n: ts.CallExpression) {
    const id = n.expression
    need(ts.isIdentifier(id) && !n.questionDotToken && !n.typeArguments, n, 'Expected a direct external call')
    const decl = symbol(c, id)?.valueDeclaration?.resolve()
    need(
      decl &&
        ts.isFunctionDeclaration(decl) &&
        !decl.body &&
        decl.name?.text === id.text &&
        decl.parent === fn.parent,
      n,
      'Declare resource functions in the same module',
    )
    return id.text
  }
  for (const [index, st] of stmts.entries()) {
    if (ts.isVariableStatement(st)) {
      const list = st.declarationList
      need(
        list.flags & ts.NodeFlags.Const && !(list.flags & ts.NodeFlags.Using),
        st,
        'Local region needs const bindings',
      )
      for (const d of list.declarations) {
        need(
          ts.isIdentifier(d.name) && d.initializer && !env.has(d.name.text) && !refs.has(d.name.text),
          d,
          'Use unique initialized bindings',
        )
        const name = d.name.text,
          v = d.initializer,
          id = refs.size
        if (ts.isIdentifier(v) && refs.has(v.text)) {
          const ref = refs.get(v.text)!
          ops.push(['alias', id, ref.id])
          refs.set(name, { ...ref, id })
        } else if (ts.isCallExpression(v)) {
          const key = external(v)
          need(Object.hasOwn(resources, key) && !v.arguments.length, v, 'Unknown acquisition')
          refs.set(name, { id, root: id, release: resources[key] })
          ops.push(['fresh', id])
        } else if (ts.isObjectLiteralExpression(v)) {
          const fields: [string, Term['sort']][] = [],
            values: Term[] = []
          for (const p of v.properties) {
            need(
              ts.isPropertyAssignment(p) &&
                ts.isIdentifier(p.name) &&
                p.name.text !== '__proto__' &&
                !fields.some(([k]) => k === (p.name as ts.Identifier).text),
              p,
              'Use unique plain data properties',
            )
            const item = evaluate(p.initializer)
            fields.push([p.name.text, item.sort])
            values.push(item)
          }
          need(fields.length > 0 && fields.length <= 32, v, 'Expected 1..32 fields')
          cells.set(id, bind({ kind: 'record', sort: { fields }, values }))
          refs.set(name, { id, root: id })
          ops.push(['fresh', id])
        } else env.set(name, bind(evaluate(v)))
      }
    } else if (ts.isExpressionStatement(st) && ts.isCallExpression(st.expression)) {
      const call = st.expression,
        release = external(call),
        arg = call.arguments[0]
      need(call.arguments.length === 1 && ts.isIdentifier(arg), call, 'Expected one handle')
      const ref = refs.get(arg.text)
      need(ref && ref.release === release, call, 'Release does not match acquisition')
      ops.push(['release', ref.id])
    } else if (ts.isExpressionStatement(st) && ts.isBinaryExpression(st.expression)) {
      const write = writeOf(st.expression)
      need(
        write &&
          write.rhs &&
          ts.isPropertyAccessExpression(write.target) &&
          ts.isIdentifier(write.target.expression),
        st,
        'Expected local field assignment',
      )
      const left = write.target
      const root = address(write.target.expression),
        cell = cells.get(root)!,
        s = cell.sort
      need(typeof s === 'object' && 'fields' in s, left, 'Unknown record')
      const at = s.fields.findIndex(([k]) => k === left.name.text)
      const rhs = evaluate(write.rhs)
      need(
        at >= 0 && same(rhs.sort, s.fields[at][1]) && (write.operator === '=' || num(rhs.sort)),
        left,
        'Invalid field update',
      )
      const values = s.fields.map(([, sort], i): Term => {
        const old: Term = { kind: 'field', a: cell, i, sort }
        return i !== at ? old : updated(write, old, rhs)
      })
      cells.set(root, bind({ kind: 'record', sort: s, values }))
    } else {
      need(
        index === stmts.length - 1 && ts.isReturnStatement(st) && st.expression,
        st,
        'Expected a straight-line local region with a scalar return',
      )
      const result = evaluate(st.expression)
      for (const id of cells.keys()) ops.push(['release', id])
      if (!ops.length) return
      const body = binds.reduceRight<Term>(
        (body, arg) => ({ kind: 'let', sort: body.sort, ...arg, body }),
        result,
      )
      return {
        kind: 'region',
        sort: body.sort,
        ops,
        body,
        external: [...refs.values()].some((ref) => !!ref.release),
      }
    }
  }
  need(false, fn, 'Missing return from local region')
}
