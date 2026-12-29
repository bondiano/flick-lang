# flick-scalar

Scalar leaf code of the VM, verified with [Aeneas](https://github.com/AeneasVerif/aeneas)
against Lean specifications: `Int` arithmetic under the numeric policy
(`src/numeric.rs`), the NaN-boxed value word (`src/value.rs`) and the header
words and block sizes of heap objects (`src/header.rs`) of the Engine's flat
heap and native regions. `flick-vm-core::flat::layout` re-exports the last two,
so the verified code is the code the VM runs. What is proved, what is trusted
and how to upgrade: [docs/formal/aeneas.md](../docs/formal/aeneas.md).

## Layout

- `src/` — `#![no_std]`, no dependencies, scalars only.
- `proof/FlickScalar.lean` — what Aeneas makes of `src/`. `just aeneas` writes
  it; it is not in Git.
- `proof/Spec.lean` — the specification. `Int` results are stated with
  `formal/Formal/NumericPolicy.lean`, imported rather than restated; the words
  as arithmetic, with the facts that make them reversible.
- `proof/Proof/` — a theorem `NAME_spec` for each function; `Bits.lean` has the
  lemmas that turn `|||`, `&&&` and shifts into arithmetic. `proof/Proof.lean`
  has the round trips that follow.
- `proof/Proof/Coverage.lean` — fails if a function has no theorem or a theorem
  uses an axiom that is not standard.

## Rules

- A new function needs its theorem and a changed one its proof in the same
  change. Never weaken `Spec.lean` or a theorem to make a proof go through; a
  spec change is a contract change and needs review.
- Use library functions Aeneas has a model of. It has none for `ilog2`,
  `next_power_of_two` and `bit_width`, so `header.rs` counts leading zeros;
  without a model the function becomes an axiom, which Coverage refuses.
- No `bv_decide` and no `native_decide`: they add an axiom.
- After `step*`, write `<;> simp_all [...]`: on its own line it sees no goal.
- Functions the VM calls in a hot path are `#[inline]`.

## Checks

- `cargo test -p flick-scalar`, `cargo clippy -p flick-scalar --all-targets -- -D warnings`.
- `just aeneas-setup` once, then `just aeneas`, on x86-64 Linux with rustup and
  elan; Mathlib takes about 7 GB in `proof/.lake`. CI runs the `Aeneas` job on
  every change to this crate or the policy module.
- The VM checks of `vm/AGENTS.md` for the callers.
