# ts2lean language support

ts2lean is an early, conservative proof-of-concept. It runs the official TypeScript 7.0.2 Compiler API, lowers a deliberately small JavaScript semantic subset to Lean propositions and asks Lean 4.33.1 to check them. A TypeScript compiler success is separate from a Lean result. The translator rejects unmodeled operations encountered in the selected function. Unselected code has no proof status.

The separate `@ts2lean/compiler` package resolves symbols and contracts with the TypeScript checker. The verifier accepts structured Core data through `ts2lean/core` without loading this compiler. Eligible bodies and expression regions compile to scriptc Typed IR v17 before conversion to Core. The same Core graph supplies proof obligations for source contracts and custom rules. A rejected compiled region stops that target. Dedicated verification models handle features such as aliasing, resource traces, induction and bounded array access.

## Business contracts

For a JSDoc business check, attach `@prove` to a top-level named function declaration. A separate `defineRules` rule can select an exported implementation without JSDoc.

```ts
/**
 * @requires stock >= 0n && stock <= 1000000n
 * @requires requested >= 0n && requested <= stock
 * @prove next => next === stock - requested
 * @prove next => next >= 0n
 */
export function remaining(stock: bigint, requested: bigint) {
  return stock - requested
}
```

The `@prove` arrow must be synchronous, expression-bodied, have one plain identifier parameter, and no type annotation/default/rest. Its name is lexical and can be anything that does not shadow an input. `result` is available as an ordinary parameter name. Multiple preconditions combine by conjunction. Multiple postconditions are checked independently. A precondition must be defined and satisfiable. The report records the generated theorem names. Structural paths with explicit preconditions include a separate existence proof.

### Supported implementation subset

- `number` inputs range over safe integers. Literals and intermediates also support exact dyadic fractions with a safe numerator and denominator 2^k, k from 0 to 52. Addition, subtraction, comparison, multiplication, remainder, Math.min/max/abs and division by a positive literal power of two preserve scaling. Other integer divisions require a proof of exact divisibility. A failed range obligation refers to this model. General IEEE rounding, NaN, infinity, signed-zero observations and coercion are outside it.
- `bigint` denotes an integer with ideal unbounded storage. Boolean, safe integer and string literals and homogeneous unions are supported, as are optional target parameters and nullish unions.
- Strings use bijective base 65536 on UTF-16 code units. Equality, truthiness, length and concatenation with a short literal suffix are available. Ordinary string inputs use a conservative length abstraction for universal proofs. Witness search reconstructs the exact length from each ID. Literals are limited to 256 units. Isolated surrogate and replacement-character literals are rejected because TS7 can normalize them in type metadata.
- Plain records have exactly the declared own data fields except optional properties. Compatible record unions retain a branch selector. Missing reads yield undefined. Optional spreads that could replace existing values are rejected. No implicit prototype lookup, getters, proxies or external mutation. A single flat writable record input in a synchronous business function and fresh local records support direct numeric field updates through aliases. Parameters in postconditions retain their entry values. Conditional references, general input aliasing and arbitrary heap writes are outside the model.
- Truth tests of modeled numbers, bigints, booleans, strings, optional fields and nullable records. A zero or empty string can select the default in `x || d`, while `x ?? d` preserves both. Supported `typeof` tests include a guard on an optional string before reading its length. Type narrowing still requires the relevant runtime tag.
- Strict equality of scalars, comparisons, boolean short circuit, null tests, `??`, `?.field`, ternaries, `if`, `switch` with fall-through, unlabeled loop control, explicit throws and `try/catch/finally`. A normal cleanup resumes a pending return, throw, break or continue. A new completion in cleanup overrides the earlier one. Evaluation of a discarded value can still fail a safety check. Uncaught explicit throws in scalar business targets require a proof that the path is unreachable. Implicit faults such as null dereference produce safety obligations even inside catch.
- Static functions and constant arrows, multi-statement local functions after declaration, immediate calls and captures. Contract-free generic helpers specialize to the actual argument types. Every argument is evaluated, including unused ones. Local closures can read updated numeric bindings and standalone synchronous block calls can update them. Postconditions can directly invoke a returned pure arrow. Its scalar captures are saved at return, including values computed or reassigned in a straight-line prefix. No general escaping mutable closures, dynamic external callbacks or arbitrary generic targets.
- Locally constructed classes with an empty readonly parameter-property constructor and ordinary pure methods using `this`. Assume stable class and method bindings. No inheritance, decorators, dynamic prototype changes or accessors.
- Classic TSX (`jsx: "react"`) with an explicit `jsxFactory` implemented by a top-level function in the same file. Intrinsic tags, named expression or boolean attributes, nested elements and expression children lower to the actual factory body. This does not certify a JSX transform for all inputs or a framework runtime.

### Data and control flow

- On the scalar backend, arrays without an explicit bound expose only their length (0 through 2^32 − 1). Use required tuples or leading `@requires xs.length === N` or `@requires xs.length <= N` guards for element operations. The latter includes every length from zero through N. An upper bound may range from 0 to 32. An exact length may range from 0 to 64 and is encoded in the layout. The total input budget is 64 scalar variables including dynamic lengths, record fields and tags. Standard dense immutable arrays support checked indexing, `for...of`, `map`, `filter`, `reduce` with an initial value, `some` and `every` with pure callbacks. For bounded receivers, a local or inline callback can use a block body, index and original array. No holes, custom iteration or array mutation.
- Local numeric `let` bindings support standalone `=`, `+=`, `-=`, `++` and `--`. Assignments inside expressions are unsupported.
- `--unroll N` (API `unroll`, 0–32) selects bounded proof search instead of automatic recurrence synthesis. It covers `while`, counted `for` and recursive calls with explicit scalar return types, including specification helpers. A cutoff emits a path exclusion obligation. A reachable cutoff yields `unknown` with `UNROLL_LIMIT`, never evidence of nontermination. The expansion, path and formula budgets still apply.
- Without `--unroll`, pure direct tail recursion or a sum of the form `term + recurse(...)` with explicit `bigint` parameters, a `bigint` or `boolean` return annotation and conditional returns can generate an inductive finite evaluation relation. A final straight-line `while` over local bigint registers followed by a bigint return can use the same proof. The Lean solver tries a base result, constant-stride accumulator, or arithmetic series and a decreasing nonnegative rank. Lean checks the equations, well-definedness and termination on all register values. This stronger obligation may fail even for valid restricted inputs. Recurrence results are only used when all supporting theorems pass, including on witness paths. Actual JS stack limits are outside the model.
- `--induct step=initial` (API `induct: {step: 'initial'}`) adds a proof for every finite history. Select exactly one annotated transition by name. The visible zero-argument initializer returns the first parameter's state shape. Use bigint, safe integer, boolean or finite string states, or fixed records of these types, including nested records. Fields are projected by name in declaration order after evaluating the initializers in source order. Literal membership must hold initially and after every step. The remaining arguments can vary at every step. Use a finite alphabet for string events. Each `@requires` must refer only to the state and stable definitions. Lean checks the initial predicate and preservation along each branch and derives a reachability theorem. Step counterexamples may start at invariant states unreachable from the initializer. Ordinary `@prove` claims still apply to one step.
- Recurrence and reachability theorems are generated from closed IR in the Node frontend and audited with the native renderer's arithmetic obligations. The AST extraction, register updates, input projection and IR translation remain trusted. No JS from the project runs.

### Structural and modular proofs

Run `node dist/cli.js --project examples/tsconfig.json --file examples/structural.ts --json` after building. These are distinct proof strategies with restricted combinations. Use synchronous, named functions and explicit parameter types. Operations in contracts resolve through the TypeScript checker. Specification-only bindings are injected only when there is no conflicting binding.

| Feature | Accepted model and obligations |
|---|---|
| Unbounded sequences | All finite dense lists of bigint, string or one opaque type. Pure expression arrows for map, filter, every and some, plus bigint reduce with an initial accumulator. Use length comparisons, membership or list equality. An unguarded standard callback or a collection predicate selects this path. General indexing, holes, mutation and custom iterators are excluded. |
| Keyed collections | Map from bigint to bigint, Set of bigint, Record from string to bigint. Copy before updating. Use set, add, delete, has, get, or a spread with one computed field. Read maps and tables as optional values, sets as membership predicates. These overapproximate finite stores. Assume standard built-ins and own data. No prototypes, iteration order or size model. |
| Recursive data | A two-variant string-discriminated union of plain records with required bigint fields or direct recursive children. Test the tag, return directly in each case and call the same function on a child. Lean checks the bigint fold by structural recursion and proves its contract by induction on finite acyclic trees. Physical stack limits are excluded. |
| Parametric functions | One unconstrained type parameter, uniformly quantified as a Lean type. Use identity or pure list operations without inspecting opaque elements. Generic constraints, type-dependent branching and arbitrary conditional types have no general translation. |
| Quantifiers and relations | `forall(xs, p)` and `exists(xs, p)` quantify over members of a list or set. `subset(a,b)` checks inclusion without multiplicity. `equal(a,b)` means mathematical equality for like modeled values, including list order and multiplicity or extensional keyed collections. `implies(a,b)` and `iff(a,b)` combine propositions. These bindings are available only in annotations. |
| Preconditions | Concrete collection proofs try empty collections and zero values as a witness before proving the implication. A failed witness search leaves the precondition unproved. Generic and recursive tree proofs require unconditional specifications. |
| Loops | Write `@invariant` and one `@decreases` immediately above a final while followed by return. Use 1–12 initialized local bigint registers, bigint parameters, direct register updates and optional if/else blocks. The integer rank projected to a natural number must strictly decrease. Each iteration must preserve the invariant. |
| Assertions | Place `@assert predicate` immediately before a top-level statement in a scalar business target, or before the return of an annotated loop. It must hold on every path reaching that point. Nested annotations are rejected. |
| Modular calls | Use `@lemma` and `@prove` on a named straight-line bigint function. The proof generator rechecks each distinct dependency once per target and proves the preconditions at each call. The caller receives the proved postcondition. Cyclic dependencies are rejected. File selection limits root targets. Imported lemmas can come from unselected files or npm packages when the checker resolves an annotated implementation. Declaration files alone cannot certify a body. Assume the runtime loads the same implementation. No external proof cache is trusted. |
| Heap, aliases and closures | Use `@pure` or one or more `@modifies a.field` tags for synchronous, non-inductive scalar business targets. Up to six compatible flat non-null record parameters share symbolic addresses. Equal addresses imply equal entry data. Permission follows the address and field, including writes in direct synchronous block closures. Fresh local writes are allowed. Nested heaps, mixed record/array roots, arbitrary closure escape and concurrency are excluded. |
| Snapshots | Postcondition parameters denote entry data. `old(a)` or `old(a.v)` explicitly reads an input snapshot on the scalar path. Observe exit data through the return value. A forbidden write fails even if a later write restores the entry value. Safety subcommands report only their selected checks. |

The structural backend emits `ts2lean.deduction/1` with generated declarations. Reports list additional `contracts` with locations and `dependencies` by source path and declaration offset. The kernel audit and emit-only distinction also apply here. Failure to close a structural goal normally yields `unknown`, without a counterexample.

`formal/Core.lean` defines big-step execution (`TsCore.Runs`) and verification conditions (`TsCore.wp`) for assignments, guards, sequencing, branches and invariant-annotated loops. `TsCore.sound` proves existence of a terminating run satisfying the postcondition by well-founded induction. `deterministic` and `allResults` cover uniqueness and every successful run. The annotated loop generator applies this theorem directly. `foldInvariant` supplies a separate list induction rule for reduce. The theorems do not certify extraction from TypeScript, the existing scalar symbolic executor or the JS engine.

### Promise outcomes

For async targets the arrow argument is the fulfilled value. A business proof requires fulfillment on every modeled path. A direct `Promise<T>` input has one stable fulfillment flag and a symbolic payload. The model assumes standard native promises eventually settle and no unrelated writes occur across suspension. A rejection reason is opaque. Use binding-free catch. A direct promise return adopts its outcome after finally, while `return await p` can enter the local catch. Standalone await and `const v = await p` can be repeated. The value of a previously settled input stays the same across awaits.

Supported operations include `Promise.resolve`, `Promise.reject`, explicit lists of up to 32 entries for `Promise.all` and `Promise.allSettled` (status and value only), and pure synchronous `then` and `catch` handlers. Rejection handlers take no parameters. Mutable captures in delayed handlers, nested callback promises, thenables, races, pending tasks, cancellation, scheduler fairness and host event ordering are outside the model.

## Safety models

`ts2lean safety --check nullSafety` considers every symbolic parameter value allowed by its declared type and records an explicit null/undefined tag. For supported plain records, member access generates a Lean path obligation. A TypeScript non-null assertion `!` is erased and cannot prove safety. Optional chaining and nullish coalescing retain their modeled branch behavior. A Lean witness is returned only after Lean checks it.

`resourceLifecycle` checks that every owned DOM interval or timeout is released at synchronous function exit, including throws. Aliases denote the same handle. A callback runs outside this trace. Nonempty timer callbacks prevent nullSafety verification. Use `--resource acquire=release` for explicit external protocols. Both functions must be unique top-level ambient declarations in the calling source file. A zero-argument acquisition always succeeds with a fresh opaque handle. Release is synchronous, idempotent and cannot throw. The report lists these assumptions. No implementation is inferred from a type signature.

`heapReachability --target-object item` checks that a non-null record parameter cannot be reached at exit from the returned or thrown value or a live timer callback. The frontend follows plain data, fixed or bounded arrays and simple lexical captures. Inputs are disjoint trees. Lean checks path guards and timer release traces. Unknown capture bindings and unsupported escape routes prevent verification. Caller references, module caches, external tasks, arbitrary cycles and other host roots are excluded.

`capacity --max-live 1` checks the peak number of simultaneously owned handles, including intermediate prefixes. Each acquisition adds one unit. Lean replays releases by identity. Neither check establishes GC timing, RSS, byte bounds or leak freedom across a whole process. The default safety checks remain nullSafety and resourceLifecycle.

The API equivalents are `targetObject`, `maxLive` and `resources: { acquire: 'release' }`. Use explicit `checks` with `command: 'safety'`.

## CLI and reports

```sh
npm install --save-dev ts2lean
npx ts2lean doctor
npx ts2lean --file src/pricing.ts --json
npx ts2lean safety --check nullSafety,resourceLifecycle
npx ts2lean safety --file src/owner.ts --check heapReachability,capacity --target-object item --max-live 1
npx ts2lean emit
```

Running `npx ts2lean` without a subcommand runs `check` against `tsconfig.json` in the current working directory. `--project` can point to a different config. Only functions with `@prove` are business-proof targets, and a project can still have TypeScript diagnostics even when no functions are selected.

Lean 4.33.1 is downloaded from the official GitHub Release on the first proof run when no matching Lean is available on `PATH`. The archive is SHA-256 checked and cached per platform. Set `TS2LEAN_LEAN=/path/to/lean` or pass `--lean` to use an existing installation. The command rejects mismatched versions. `emit` does not download Lean.

Every selected proof is `verified`, `counterexample`, `unknown`, `vacuous`, `invalid`, `unsupported`, `unavailable` or `emitted`. Only `verified` means all generated theorem declarations were accepted by Lean and the emitted `#print axioms` output passed the allowlist. Lean searches up to 4096 candidate rows per scalar target. Its suggestions in `F<N>.solver.json` have no proof authority. The checker requires an independent kernel proof for a counterexample, a universal claim or an empty input domain. There is no TypeScript search fallback. `emit` only generates files. Standalone scalar files defer feasibility search and inference to Lean when elaborated.

## Trusted boundary and known limits

The stability of TypeScript 7.0.2's experimental API, root-function selection, conservative subset recognition, external API identification and Lean translation are part of the trusted computing base. Source coverage reporting does not amount to a formal proof that every TS statement is represented. This package is not ready for security-critical or regulatory assurance. Review generated `.ts2lean/runs/*/F*.lean`, JSON IR and logs for important use cases.

The checker uses Lean tactics for small arithmetic, boolean and finite trace obligations. A difficult obligation remains `unknown`. There is no complete decision procedure for termination or for arbitrary TypeScript contracts.

