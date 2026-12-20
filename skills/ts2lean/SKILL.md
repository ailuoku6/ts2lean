---
name: ts2lean
description: Draft, review, or refine TypeScript JSDoc contracts and run ts2lean proofs using TypeScript 7 and Lean 4. Apply when a user wants contract annotations, a proof result, a counterexample, or help diagnosing unsupported TypeScript semantics.
---

# ts2lean contract and proof workflow

Use ts2lean to turn a user's stated business rule into a source-aligned `@requires` precondition and one or more `@prove output => predicate` postconditions, then run Lean verification. Keep the rule's intended domain explicit. Never weaken an obligation just to obtain a green result. Do not add an unsupported assumption, a tautology, or a self-call to make the proof pass. Keep implementation changes within the user’s request. Explain any discrepancy between the code and the intended rule before proposing a correction.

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

The current proof model handles required parameters that are safe-integer `number`, `bigint`, booleans, nullish unions and small plain immutable records. It supports straight-line expressions, branches, simple local constants, local non-escaping pure arrows, statically resolved non-recursive helpers and synchronous `setInterval` / `clearInterval` lifecycle traces. The checker is pinned to TypeScript 7.0.2 and Lean must be 4.33.1.

The current number model is the safe-integer subset. Unsupported floating point, open object identity, shared mutable heap, async scheduling, recursive proof semantics and most host effects must remain unsupported. Resource checks model synchronous acquisition and cleanup paths. Do not generalize their results to timers running over time, async disposal, browser GC, heap/RSS, or unmodeled resource APIs.

Lean checks generated mathematics. The TS7 parser/checker, supported-subset translator, IR printer and source coverage logic are part of the trusted boundary. If a source feature is silently dropped or aliasing/evaluation order changes, results may be unsound. Inspect the generated obligations and relevant source span whenever a result is surprising. The CLI must report unsupported constructs rather than skip them.

## Failure reporting

Summaries should identify the target function, status, exact assumptions and the next useful evidence. Never describe the entire project as proven if only annotated or selected functions were checked. Distinguish TS compiler errors, a Lean counterexample, an uncompleted proof and an unsupported semantic model.

