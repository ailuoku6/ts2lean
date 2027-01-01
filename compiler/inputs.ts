import * as ts from 'typescript/unstable/ast'
import type { Checker } from 'typescript/unstable/sync'
import { same, type Definition, type Sort } from '../src/protocol/program.js'
import { requireModel as need } from './project.js'
import type { Target } from './types.js'
import { parameters, symbol } from './bind.js'
import { parseSort, finiteInput, structuralInput, taggedInput, withUndefined } from './data.js'
import { writeOf } from './scriptc.js'
import { treeFold } from './tree.js'

// The declared input domain and the frame are properties of the proof
// boundary. The compiler only sees representation types, never permissions,
// literal-domain assumptions or the alias partition chosen by a caller.
export function inputModel(
  fn: ts.FunctionDeclaration,
  t: Target,
  checker: Checker,
  {
    root,
    safety,
    binding,
    instance,
    externalResources,
  }: {
    root: boolean
    safety: boolean
    binding: boolean
    instance?: Sort[]
    externalResources: boolean
  },
) {
  need(fn.body, fn, 'Expected implementation')
  const asyncFn = fn.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) ?? false
  need(!asyncFn || !t.tags.some((x) => x.tag === 'pure'), fn, 'Frames require synchronous implementations')
  if (binding)
    need(!asyncFn && !fn.typeParameters?.length, fn, 'Use synchronous named functions in rule graphs')
  const generic = fn.typeParameters?.[0]
  if (generic)
    need(
      (instance && !t.tags.length && instance.length === fn.parameters.length && !asyncFn) ||
        (root && !generic.constraint && !generic.defaultType && fn.typeParameters?.length === 1),
      fn,
      'Expected one unconstrained type parameter',
    )
  const names = parameters(fn, asyncFn, !!generic, root && !binding && !generic)
  const tree =
    root &&
    !safety &&
    !binding &&
    !asyncFn &&
    !generic &&
    t.tags.every((tag) => tag.tag === 'prove' || tag.tag === 'pure')
      ? treeFold(fn, checker)
      : undefined
  const allowed: (string[] | null)[] = []
  const fieldDomains: NonNullable<Definition['fieldDomains']> = []
  const args = names.map((name, i): Sort => {
    const p = fn.parameters[i]
    need(p.type && names.indexOf(name) === i, p, 'Expected explicit parameter type')
    const finite =
      root && !binding && !t.tags.some((a) => a.tag === 'invariant')
        ? finiteInput(p.type, checker)
        : undefined
    allowed.push(finite?.values ?? null)
    const base =
      instance?.[i] ??
      (tree
        ? 'Tree'
        : (finite?.sort ??
          (root && !binding ? taggedInput(p.type, checker) : undefined) ??
          (root ? structuralInput(p.type, checker, generic) : undefined) ??
          parseSort(
            p.type,
            checker,
            0,
            root && !binding ? (path, values) => fieldDomains.push({ root: i, path, values }) : undefined,
          )))
    const sort = p.questionToken ? withUndefined(base, p) : base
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
    (!containsCall(fn.body) || externalResources) &&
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
    const write = ts.isExpressionStatement(n) && writeOf(n.expression)
    if (write && ts.isPropertyAccessExpression(write.target) && (!straightLocal || !write.rhs)) return true
    return !!n.forEachChild((child) => hasFieldWrite(child) || undefined)
  }
  const explicit = !!(writes.length || t.tags.some((x) => x.tag === 'pure'))
  const implicit =
    root &&
    !explicit &&
    !safety &&
    !binding &&
    args.filter((a) => typeof a === 'object').length <= 1 &&
    hasFieldWrite(fn.body)
  const framed = root && (explicit || implicit)
  if (framed) {
    need(
      !asyncFn &&
        !tree &&
        !generic &&
        !t.tags.some((x) => ['invariant', 'initial', 'lemma', 'decreases'].includes(x.tag)),
      fn,
      'Expected synchronous flat frame',
    )
    need(!writes.length || !t.tags.some((x) => x.tag === 'pure'), fn, 'Choose one frame', 'INVALID_CONTRACT')
    const shapes = args.filter(
      (s): s is Extract<Sort, { fields: unknown }> => typeof s === 'object' && 'fields' in s,
    )
    need(!args.some((s) => typeof s === 'object' && 'list' in s), fn, 'Frames do not support array arguments')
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
  return { args, names, allowed, fieldDomains, tree, frame, asyncFn }
}
