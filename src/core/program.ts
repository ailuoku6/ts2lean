export * from '../protocol/program.js'
import { flag, restricted, type Definition, type Term } from '../protocol/program.js'
// A certificate may need a candidate closed form. Extract it from the
// already lowered contract, never use it as the implementation.
export function candidate(d: Definition): Term | undefined {
  const post = d.posts[0]?.term
  if (post?.kind !== 'binary' || post.op !== '===' || post.a.kind !== 'variable' || post.a.text !== 'result')
    return
  function mentionsResult(t: unknown): boolean {
    if (!t || typeof t !== 'object') return false
    if ('kind' in t && t.kind === 'variable' && 'text' in t && t.text === 'result') return true
    return Object.values(t).some(mentionsResult)
  }
  return mentionsResult(post.b) ? undefined : post.b
}

// The domain guard precedes all user clauses. Each subsequent clause is lazy.
export function precondition(d: Definition): Term {
  const inputs = d.args.flatMap((s, i) => (restricted(s) && (!d.events || i === 0) ? [i] : []))
  const terms = d.requires.map((r) => r.term)
  if (inputs.length) terms.unshift({ kind: 'domain', sort: 'Bool', inputs, sorts: d.args })
  return terms.reduceRight<Term>(
    (yes, test) => ({ kind: 'if', sort: 'Bool', test, yes, no: flag(false) }),
    flag(true),
  )
}
