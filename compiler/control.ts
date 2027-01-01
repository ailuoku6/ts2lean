// Shared continuations for compiled statements and model-specific blocks.
// All state is supplied by the caller. In particular no exception, return
// value, break or continue can bypass an enclosing finally.
import { flag, type Term, type Span } from '../src/protocol/program.js'

// Only bindings visible at entry can survive a lexical scope or back edge.
export function project(scope: Map<string, Term>, inner: Map<string, Term>) {
  return new Map([...scope].map(([name, value]) => [name, inner.get(name) ?? value]))
}

export type Next<S> = (state: S) => Term
export type Jumps<S> = { stop: Next<S>; next?: Next<S> }
type Completion<S, L> = (state: S, value: Term, site: L) => Term
export type Handlers<S, L> = {
  returned?: Completion<S, L>
  raised?: Completion<S, L>
  rejected?: (state: S, failure: Term, awaited: boolean) => Term
}

type Scope = Map<string, Term>
type Resume = Next<Scope>
type Block<L> = (
  scope: Scope,
  resume: Resume,
  jumps: Jumps<Scope> | undefined,
  handlers: Handlers<Scope, L>,
) => Term

// A return must evaluate its value before finally changes the scope.
export function complete<L>(
  value: Term,
  state: Scope,
  site: L,
  handlers: Handlers<Scope, L>,
  bind: (value: Term, next: (ref: Term) => Term) => Term,
) {
  const k = handlers.returned
  return k ? bind(value, (ref) => k(state, ref, site)) : value
}

// Catch sees the state at the throw. A throw or jump from cleanup uses
// the outer handlers, replacing the interrupted completion.
export function protect<L>(
  scope: Scope,
  resume: Resume,
  outer: Handlers<Scope, L>,
  exits: Jumps<Scope> | undefined,
  uncaught: (site: L) => Term,
  body: Block<L>,
  cleanup?: (state: Scope, next: Resume) => Term,
  caught?: Block<L>,
  bindError?: (state: Scope, value?: Term) => void,
) {
  const clean = (state: Scope, next: Resume) => {
    const local = project(scope, state)
    return cleanup ? cleanup(local, next) : next(local)
  }
  const jump =
    (next: Resume): Resume =>
    (state) =>
      clean(state, next)
  const normal = jump(resume)
  const jumps = exits && { stop: jump(exits.stop), next: exits.next && jump(exits.next) }
  const saved: Required<Handlers<Scope, L>> = {
    returned: (s, v, l) => clean(s, (out) => outer.returned?.(out, v, l) ?? v),
    raised: (s, v, l) => clean(s, (out) => outer.raised?.(out, v, l) ?? uncaught(l)),
    rejected: (s, v, a) => clean(s, (out) => outer.rejected?.(out, v, a) ?? v),
  }
  if (!caught) return body(scope, normal, jumps, saved)
  function recover(state: Scope, value?: Term) {
    const local = project(scope, state)
    bindError?.(local, value)
    return caught!(local, normal, jumps, saved)
  }
  return body(scope, normal, jumps, {
    ...saved,
    raised: recover,
    // Only await turns rejection into a catchable completion.
    rejected: (s, v, awaited) => (awaited ? recover(s) : saved.rejected(s, v, awaited)),
  })
}

// Cutoff is a proof obligation even on the last path. Do not assume the
// loop terminates, or permit a break to execute the update.
export function bounded(
  scope: Scope,
  initial: Scope,
  limit: number,
  site: Span,
  resume: Resume,
  guard: (state: Scope, index: number) => Term,
  step: (state: Scope, index: number, next: Resume, exits: Jumps<Scope>) => Term,
  branch: (test: Term, yes: Term, no: Term) => Term,
  update?: (state: Scope, next: Resume) => Term,
): Term {
  const stop: Resume = (out) => resume(project(scope, out))
  function go(state: Scope, index: number): Term {
    const test = guard(state, index)
    const done = stop(state)
    if (index === limit)
      return {
        kind: 'assert',
        condition: branch(test, flag(false), flag(true)),
        body: done,
        sort: done.sort,
        site,
        code: 'UNROLL_LIMIT',
      }
    const more: Resume = (s) => go(s, index + 1)
    const next: Resume = (out) => {
      const local = project(state, out)
      return update ? update(local, more) : more(local)
    }
    const body = step(state, index, next, { stop, next })
    const result = branch(test, body, done)
    if (result.kind === 'if') result.split = true
    return { ...result, site }
  }
  return go(initial, 0)
}

// A matched arm runs the suffix (including default), with break scoped
// to the switch and continue still bound to the enclosing loop.
export function dispatch<C, S>(
  cases: readonly C[],
  statements: (c: C) => readonly S[],
  isDefault: (c: C) => boolean,
  scope: Scope,
  resume: Resume,
  exits: Jumps<Scope> | undefined,
  run: (body: S[], stop: Resume, jumps: Jumps<Scope>) => Term,
  compare: (clause: C) => Term | undefined,
  branch: (clause: C, test: Term, yes: Term, no: Term) => Term,
  unmatched?: (path: (index: number) => Term) => Term,
): Term {
  const stop: Resume = (state) => resume(project(scope, state))
  const path = (i: number) => run(cases.slice(i).flatMap(statements), stop, { stop, next: exits?.next })
  const fallback = cases.findIndex(isDefault)
  let result = fallback >= 0 ? path(fallback) : unmatched ? unmatched(path) : resume(scope)
  for (let i = cases.length - 1; i >= 0; i--) {
    const test = compare(cases[i])
    if (test) result = branch(cases[i], test, path(i), result)
  }
  return result
}
