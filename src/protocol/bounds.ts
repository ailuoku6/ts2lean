import type { Term, Definition } from './program.js'
/** Only direct, top-level conjuncts can supply a layout bound or a fixed value. */
export function* conjuncts(t: Term): Generator<Term> {
  if (t.kind === 'if' && t.conjunction && t.no.kind === 'literal' && t.no.text === 'false') {
    yield* conjuncts(t.test)
    yield* conjuncts(t.yes)
  } else yield t
}
export function arrayBound(d: Pick<Definition, 'requires'>, index: number) {
  // The bound must precede any potentially unsafe premise. No earlier
  // precondition safety goal can be restricted to a later input domain.
  for (const premise of d.requires)
    for (const t of conjuncts(premise.term)) {
      if (
        t?.kind === 'binary' &&
        ['===', '<='].includes(t.op) &&
        t.a.kind === 'length' &&
        t.a.a.kind === 'variable' &&
        typeof t.a.a.sort === 'object' &&
        'list' in t.a.a.sort &&
        t.b.kind === 'literal' &&
        t.b.sort === 'Number' &&
        !t.b.scale &&
        Number(t.b.text) <= (t.op === '===' ? 64 : 32) &&
        Number(t.b.text) >= 0
      ) {
        if (t.a.a.text === 'x' + index) return { max: Number(t.b.text), exact: t.op === '===' }
      } else return
    }
}
