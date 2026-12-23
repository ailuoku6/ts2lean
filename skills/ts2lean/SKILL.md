---
name: ts2lean
description: Draft, review, or refine TypeScript JSDoc contracts and run ts2lean proofs using TypeScript 7 and Lean 4. Apply when a user wants contract annotations, a proof result, a counterexample, or help diagnosing unsupported TypeScript semantics.
---

# ts2lean contract and proof workflow

Use ts2lean to turn a user's stated business rule into a source-aligned `@requires` precondition and one or more `@prove output => predicate` postconditions, then run Lean verification. Keep the rule's intended domain explicit. Never weaken an obligation just to obtain a green result. Do not add an unsupported assumption, a tautology, or a self-call to make the proof pass. Keep implementation changes within the user’s request. Explain any discrepancy between the code and the intended rule before proposing a correction.

## Translation certificates and complex proofs

Use `npx ts2lean certify --project path/to/tsconfig.json --json` when the user asks for a checked TypeScript-to-Lean translation, reusable Lean functions, cross-module proofs, or a translation certificate. This checks the normalized core for pure, acyclic bigint and boolean functions. TS parsing, name resolution and extraction remain trusted. Only pass reviewed proof files explicitly. Lean tactics execute without sandbox isolation. Inspect the generated Lean and report dependencies. You may provide `--proofs file.json` for exact `<project-relative-file>#<function>#<post-index>` proof keys when automatic arithmetic proof search is insufficient. The JSON supplies tactic bodies only. Keep the TS contracts unchanged, ensure every call precondition is established, and require the Lean axiom audit and a `verified` status.

## Learn the target and draft a contract

1. Inspect the implementation, public types, call sites and project `tsconfig.json`. Check whether the requested property is already implied by the implementation or whether important cases are missing.
2. Ask only for domain details that materially change the contract. If the intent is clear, write a candidate JSDoc block and explain its input assumptions.
3. Use ordinary TS expressions. Use this example when overselling is excluded by the business rules.

```ts
/**
 * @requires stock >= 0n && stock <= 1000000n
 * @requires requested >= 0n && requested <= stock
 * @prove remaining => remaining === stock - requested
 * @prove remaining => remaining >= 0n
 */
export function remaining(stock: bigint, requested: bigint): bigint {
  return stock - requested
}
```

4. Give every `@prove` its own one-parameter arrow binder. It is a lexical variable that names the normal return value. Do not reserve `result`. Avoid assumptions that merely restate the desired result.

5. For list or set membership, use `forall`, `exists` and `subset`. Use `equal` for list order and multiplicity. For annotated bigint loops, derive a preserved `@invariant` and a strictly descending `@decreases` measure. Check a local fact with `@assert`. See the packaged `examples/structural.ts`.
6. Check source dependencies before using `@lemma`. Inspect the report's `contracts` and `dependencies`. Choose `@pure` or explicit `@modifies object.field` for compatible flat record inputs. Consider both equal and distinct addresses. Postcondition parameters denote entry values.

## Run verification

Use Node.js 24+ and keep the native executables with the package. From the project root, run `npx ts2lean` to check the current `tsconfig.json`. The CLI defaults to the `check` command and selects project functions annotated with `@prove`. Add `--json` for a machine-readable report. Do not generate a JavaScript or TypeScript wrapper around the library API for routine verification. Use `--project path/to/tsconfig.json` only when the intended project config is elsewhere, and `--file src/example.ts` to select specific files. Check `npx ts2lean doctor --json` when Lean availability is unclear. Never execute the analyzed program just to test an annotation.

```sh
npx ts2lean doctor
npx ts2lean --file src/pricing.ts --json
npx ts2lean --json
npx ts2lean safety --check nullSafety,resourceLifecycle
npx ts2lean emit
```

The file-specific `check` example is equivalent to `npx ts2lean check --file src/pricing.ts --json`. The implicit project is the `tsconfig.json` in the command's working directory.

- A proof is accepted only when the report says `verified`, all its Lean declarations passed the kernel, and the logged axiom report contains no forbidden axiom.
- `counterexample` is a candidate checked by Lean. Explain the input and path, then change code or contract only in line with the user's stated rule.
- `unknown` means Lean did not establish the goal. Read the generated Lean file and log. Never convert this to success based on tests or bounded samples.
- `vacuous` means the precondition was proved unsatisfiable. Fix the assumptions or report that the contract proves nothing.
- `unsupported` means an execution feature lacks a faithful model. Keep it visible and explain which operation, effect or TS construct is missing.
- `unavailable` can indicate a missing native backend or Lean toolchain. Inspect the diagnostic code and platform first. Report the requirement `leanprover/lean4:v4.33.1`. Do not silently substitute a different toolchain.
- Treat `invalid` as a TS or contract error and `emitted` as generation without proof. Check that all requested targets appear in `proofs`, then rerun after any change. Preserve the JSON report and generated artifacts with the code review context. Point to the source diagnostic and theorem names.

## Scope and soundness

For the precise accepted subset and model limits, read [language support](references/language-support.md).

Use the language support table for exact numeric limits, records and aliases, closures, bounded arrays and pure array callbacks, direct helpers, selected bigint recurrences, state induction, classes and classic TSX. Async postconditions bind the fulfilled value. Check rejection paths and report the eventual settlement assumption. Never infer fairness or cancellation.

Default safety checks cover null access and synchronous resource ownership. For explicit roots use `safety --check heapReachability --target-object item`. For peak handles use `safety --check capacity --max-live 1`. Use `--resource acquire=release` only with a justified external protocol. Report the assumed roots, handle unit, lifetime and excluded host effects. Avoid generalizing these checks to GC or process memory.

Lean checks generated mathematics. The Core soundness theorem covers generated commands in the annotated loop path. It does not establish translation correctness for arbitrary TypeScript. The TS7 parser/checker, supported-subset translator, IR printer and source coverage logic are part of the trusted boundary. If a source feature is silently dropped or aliasing/evaluation order changes, results may be unsound. Inspect the generated obligations and relevant source span whenever a result is surprising. The CLI must report unsupported constructs rather than skip them.

Use `--induct step=initial` for state-only preconditions that must hold initially and after each transition. Check for the audited `_invariant` theorem. Use `--unroll N` only as a proof strategy for bounded inputs. A cutoff is `unknown`. Never narrow input domains, add fixed lengths or remove assertions just to make the solver succeed.

## Failure reporting

Summaries should identify the target function, status, exact assumptions and the next useful evidence. Never describe the entire project as proven if only annotated or selected functions were checked. Distinguish TS compiler errors, a Lean counterexample, an uncompleted proof and an unsupported semantic model.
