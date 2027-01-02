# Verifying the VM's Rust with Aeneas

The Lean proofs in `formal/` cover Flick's models, not the Rust that runs them
(see `AGENTS.md`). [Aeneas](https://github.com/AeneasVerif/aeneas) covers Rust
itself: Charon takes the MIR of a crate from `rustc`, Aeneas translates it to
Lean functions, and Lean proves theorems about those functions.

## What is verified

All of `flick-scalar` (`just aeneas`, also the `Aeneas` CI job):

| Code | Specification | Callers |
| - | - | - |
| `numeric::int_add`, `int_sub`, `int_mul` | The `Int` result is `wrap 32 true` of the exact result, `wrap` imported from `formal/Formal/NumericPolicy.lean` | `flick_backend_support::numeric::int_arith` in the compiler's constant folding, the backend optimizer and the VM (Reference, Engine and native region helpers) |
| `numeric::int_div`, `int_rem` | `safeDiv 32 true` and `safeRem 32 true` from the same module: `a / 0 = 0`, `MIN / -1 = MIN`, `a % 0 = a % -1 = 0` | The same |
| `value::*`: `make_tagged_bits`, `val_*`, `is_tagged*`, `tag_of_bits`, `payload*`, `subtag_of_bits`, `nominal_*` | The 64-bit word as arithmetic (`Spec.tagged`, `Spec.nominal`) and the facts that make the encoding reversible (`Spec.Reversible`) | The Engine's flat heap (`flick-vm-core::flat`) and native regions (`flick-vm-engine::native::region`) through `flat::layout` |
| `header::pack_word0`, `word0_*`, `pack_word1`, `word1_*`, `with_aux`, `inline_slots` | The two header words of a heap object as arithmetic (`Spec.word0`, `Spec.word1`); every field is read back as it was written, and changing one keeps the others | The same |
| `header::block_size`, `block_class`, `cap_code` | A block has the smallest size that fits, and `word1_cap_words` reads the size back from its code | The same |

Each theorem is about total correctness: for all arguments that meet its
hypotheses the function returns, without a panic, an overflow or divergence,
and the result is the specified one. Since no plain operation overflows, the build's
overflow checks make no difference. The hypotheses are in the theorem, such as
"the slot count fits its field"; the arithmetic of `Int` has none.

`Proof/Coverage.lean` fails the build if a function of the crate has no theorem
`NAME_spec`, or if a theorem uses an axiom besides `propext`,
`Classical.choice` and `Quot.sound`. It does not read what a theorem says: a
review of `Spec.lean` and of the statements does.

## What is trusted

- Charon and Aeneas: that the Lean functions mean what the Rust means.
- Aeneas's Lean models of the Rust operations and library functions the crate
  calls (`wrapping_add`, `leading_zeros`, casts, shifts).
- `rustc` from MIR to machine code, and the Rust nightly of Charon giving the
  MIR that the toolchain of the project gives.
- The Lean kernel.
- The callers: that they pass arguments that meet the hypotheses. The VM's
  tests check that, not a proof.

## Not verified

- Other widths (`Int8` … `UInt64`) are not in the crate; the VM's tests cover
  them.
- The operations of the flat heap (`flick-vm-core::flat`), the shared kernel
  (`vm/kernel/`), the Engine and its translation to WebAssembly. Aeneas
  translates safe Rust with `&mut`, structs, enums, `Vec`, traits and loops, so
  the safe code of the heap is the next candidate, with `Formal.FlatHeap` as its
  specification. It does not translate `unsafe` code or interior mutability.

## Upgrading

The Lean toolchain of `flick-scalar/proof` is the one of `formal/`, and an
Aeneas release works with one Lean version. To upgrade, take a release for the
Lean version of `formal/lean-toolchain` and change together:

- `aeneas_release` and `aeneas_sha256` in `just/aeneas.just`;
- `rev` in `flick-scalar/proof/lakefile.toml`, then `lake update aeneas` there;
- `flick-scalar/proof/lean-toolchain`.

Then run `just aeneas-setup` and `just aeneas`, and adjust the proofs.
