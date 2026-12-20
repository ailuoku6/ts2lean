# ts2lean language support

ts2lean is an early, conservative proof-of-concept. It runs the official TypeScript 7.0.2 Compiler API, lowers a deliberately small JavaScript semantic subset to Lean propositions and asks Lean 4.33.1 to check them. A TypeScript compiler success is separate from a Lean result. The translator rejects unmodeled operations encountered in the selected function. Unselected code has no proof status.

## Business contracts

A target is a top-level named function declaration with an @prove JSDoc tag.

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

The `@prove` arrow must be synchronous, expression-bodied, have one plain identifier parameter, and no type annotation/default/rest. Its name is lexical and can be anything that does not shadow an input. `result` is available as an ordinary parameter name. Multiple preconditions combine by conjunction. Multiple postconditions are checked independently. A precondition must be defined and satisfiable. The report records a `feasible` Lean theorem and every safety/postcondition theorem.

### Supported implementation subset

- `number` is modeled as mathematical Int with a proved safe-integer input/output/intermediate range. Fractions, NaN, infinities, signed zero, JS coercion and unchecked floating point are unsupported or yield a safety counterexample.
- `bigint` is mathematical Int without overflow.
- Required parameters, booleans and nullish unions of supported values.
- Type aliases, interfaces and small plain records with required primitive fields. Heap identity, prototypes, getters, proxies, mutation and general aliasing are unsupported.
- Numeric, boolean and comparison expressions, `&&`, `||`, `!`, `===`, `!==`, strict null equality, `??`, `?.field` and ternaries.
- A direct return, local `const`/`let`, finite path branches with return, `throw`, and synchronous `try/finally`.
- Statically resolved, acyclic top-level helpers and local, non-escaping pure arrow functions.
- Specification calls only when the corresponding pure helper has supported semantics.

Loops, recursion, async functions, Promise semantics, arrays, generic runtime values, arbitrary function values, mutable captures, external effects and most built-in APIs are explicitly rejected. Parsing a TS syntax node alone does not imply semantic support.

## Safety models

`ts2lean safety --check nullSafety` considers every symbolic parameter value allowed by its declared type and records an explicit null/undefined tag. For supported plain records, member access generates a Lean path obligation. A TypeScript non-null assertion `!` is erased and cannot prove safety. Optional chaining and nullish coalescing retain their modeled branch behavior. A Lean witness is returned only after Lean checks it.

`ts2lean safety --check resourceLifecycle` records timer acquisition and matching `clearInterval` calls. Each normal-return and explicit throw path gets a Lean obligation that no owned handle remains live. This is a synchronous ownership trace. The synchronous owner ends at function exit. Timer callbacks run outside the trace. A nonempty callback prevents nullSafety verification. The result says nothing about timer execution order, async cancellation, browser resources or process memory. Other resources are unsupported without a model.

No heap reachability or memory-capacity checker is implemented. `heapReachability` and `capacity` cannot be selected. GC timing, RSS and host roots are not proved.

## CLI and reports

```sh
npm install --save-dev ts2lean
npx ts2lean doctor
npx ts2lean --file src/pricing.ts --json
npx ts2lean safety --check nullSafety,resourceLifecycle
npx ts2lean emit
```

Running `npx ts2lean` without a subcommand runs `check` against `tsconfig.json` in the current working directory. `--project` can point to a different config. Only functions with `@prove` are business-proof targets, and a project can still have TypeScript diagnostics even when no functions are selected.

Lean 4.33.1 must be installed separately. Set `TS2LEAN_LEAN=/path/to/lean` or pass `--lean`. The command rejects mismatched versions. The npm package does not bundle Lean.

Every selected proof is `verified`, `counterexample`, `unknown`, `vacuous`, `invalid`, `unsupported`, `unavailable` or `emitted`. Only `verified` means all generated theorem declarations were accepted by Lean and the emitted `#print axioms` output passed the allowlist. Bounded candidate search never proves universal claims. `emit` is generation only and never claims a proof.

## Trusted boundary and known limits

The stability of TypeScript 7.0.2's experimental API, root-function selection, conservative subset recognition, external API identification and Lean translation are part of the trusted computing base. Source coverage reporting does not amount to a formal proof that every TS statement is represented. This package is not ready for security-critical or regulatory assurance. Review generated `.ts2lean/runs/*/F*.lean`, JSON IR and logs for important use cases.

The checker uses Lean tactics for small arithmetic, boolean and finite trace obligations. A difficult obligation remains `unknown`. The package deliberately does not prove recursive algorithms, while loops, arbitrary termination or all TypeScript semantics.

