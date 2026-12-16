# flick-scalar

Scalar leaf code of the VM, verified with [Anneal](https://github.com/google/anneal)
against Lean specifications: `Int` arithmetic under the numeric policy
(`src/numeric.rs`) and the NaN-boxed value word of the Engine's flat heap and
native regions (`src/value.rs`). `flick-vm-core::flat::layout` re-exports the
value word, so the verified code is the code the VM runs. What is proved, what
is not yet, and when to extend it: [docs/formal/anneal.md](../docs/formal/anneal.md).

## Layout

- `src/` — `#![no_std]`, no dependencies, scalars only: Anneal's Profile v1
  refuses references, structs, enums with payloads, slices, floats and calls
  other than direct ones and `wrapping_{add,sub,mul}`.
- `proof/request.json` — what Anneal compiles and which functions it verifies.
- `proof/Spec.lean` — the specification. `Int` results are stated with
  `formal/Formal/NumericPolicy.lean`, imported rather than restated; the value
  word as arithmetic, with the facts that make it reversible.
- `proof/Proof.lean`, `proof/Proof/` — the proof: a symbolic run of each body
  (`symProgExecTree`, checked by `rfl`) and the arithmetic of its result.
  `int_div` and `int_rem` divide, where symbolic runs stop: `Proof/Step.lean`
  steps them by hand (`Proof/DivRem.lean`), which needs bodies without calls.

## Rules

- Keep the crate scalar and dependency-free. Write what Anneal admits: a
  branch instead of `bool as u64`, `as` casts instead of `cast_unsigned()`,
  `wrapping_add` instead of `+` (debug builds trap on overflow).
- A changed function changes its captured MIR: update its proof in the same
  change. Never weaken `Spec.lean` to make a proof go through; a spec change is
  a contract change and needs review.
- `Formal/NumericPolicy.lean` stays `prelude` with targeted `Init` imports, as
  Anneal requires of a specification module; `formal/` builds it too.
- Proof modules may import `Init.*` and Anneal's bundled `Anneal.*` libraries.
  `--shard-min-bodies 100` keeps the capture in one module, so the proofs name
  bodies by index in source order; a new function renumbers the ones after it.
- Every function is `#[inline]`: the crate replaced code the VM inlined.

## Checks

- `cargo test -p flick-scalar`, `cargo clippy -p flick-scalar --all-targets -- -D warnings`.
- `just anneal` on x86-64 Linux with glibc after
  `cargo install cargo-anneal --version =0.2.0-alpha.18 --locked` and
  `cargo anneal setup`; the receipt lands in `target/anneal/receipt.json`.
  Anneal refuses a dynamic loader outside the standard system paths (NixOS):
  run it in a Debian or Ubuntu container there. CI runs the optional `Anneal`
  job on every change to this crate or the policy module.
- The VM checks of `vm/AGENTS.md` for the callers.
