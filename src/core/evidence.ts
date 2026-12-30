import { matches, parseRegex, UnsupportedModel } from './regex.js'
import type { Evidence, TextOp } from './cfg.js'
import { validText } from './text.js'
import type { Definition, Term } from './program.js'

/** Only direct, top-level conjuncts can supply a layout bound or a fixed value. */
export function* conjuncts(t: Term): Generator<Term> {
  if (t.kind === 'if' && t.conjunction && t.no.kind === 'literal' && t.no.text === 'false') {
    yield* conjuncts(t.test)
    yield* conjuncts(t.yes)
  } else yield t
}
export const methods = {
  'String.toLowerCase': 'lower',
  'String.toUpperCase': 'upper',
  'String.startsWith': 'startsWith',
  'String.endsWith': 'suffix',
  'String.includes': 'contains',
  'String.split': 'split',
} as const
export function fixedBindings(d: Definition) {
  const values = new Map<string, string | null>()
  for (const c of d.requires)
    for (const t of conjuncts(c.term)) {
      if (t.kind !== 'binary' || t.op !== '===' || t.a.sort !== 'Text') continue
      const [a, b] = t.a.kind === 'variable' ? [t.a, t.b] : [t.b, t.a]
      if (a.kind !== 'variable' || b.kind !== 'literal') continue
      values.set(a.text, values.has(a.text) && values.get(a.text) !== b.text ? null : b.text)
    }
  return values
}
export function evidence(t: Extract<Term, { kind: 'builtin' }>, fixed: Map<string, string | null>): Evidence {
  const values = t.args.map((a) => {
    const v = a.kind === 'literal' ? a.text : a.kind === 'variable' ? fixed.get(a.text) : undefined
    if (a.sort !== 'Text' || v == null || !validText(v) || /[^\x00-\x7f]/.test(v))
      throw new UnsupportedModel('Text replay requires fixed ASCII operands')
    return v
  })
  const [text, ...args] = values
  if (t.op === 'RegExp.test') {
    if (!t.regex || values.length !== 1) throw new UnsupportedModel('Invalid regular expression operands')
    const { pattern, flags } = t.regex
    return { kind: 'regex', pattern, flags, text, matched: matches(parseRegex(pattern, flags), text) }
  }
  if (!Object.hasOwn(methods, t.op) || values.length !== (t.op.endsWith('Case') ? 1 : 2))
    throw new UnsupportedModel('Invalid string operation')
  const op = t.op as TextOp
  const a = args[0]
  if ((op === 'String.includes' || op === 'String.split') && text.length * a.length > 8192)
    throw new UnsupportedModel('Text comparison budget exceeded')
  if (op === 'String.split' && !a) throw new UnsupportedModel('Expected a nonempty delimiter')
  const result =
    op === 'String.toLowerCase'
      ? text.toLowerCase()
      : op === 'String.toUpperCase'
        ? text.toUpperCase()
        : op === 'String.includes'
          ? text.includes(a)
          : op === 'String.startsWith'
            ? text.startsWith(a)
            : op === 'String.endsWith'
              ? text.endsWith(a)
              : text.split(a)
  if (Array.isArray(result) && result.length > 32) throw new UnsupportedModel('Too many split fields')
  return { kind: 'text', op, text, args, result }
}
