# Verifying the VM's Rust with Anneal

The Lean proofs in `formal/` cover Flick's models, not the Rust that runs them
(see `AGENTS.md`). [Anneal](https://github.com/google/anneal) verifies Rust
itself: it captures the MIR `rustc` compiles, checks a Lean proof that this MIR
meets a Lean specification, and writes a receipt of what is proved and what is
assumed. It is alpha software (`0.2.0-alpha.18`, pinned by the `Anneal` CI job)
and its default Profile v1 admits scalar code only.

## What is verified

`flick-scalar` (`just anneal`, receipt `target/anneal/receipt.json`, status
`selected_unit_verified`, no taint):

| Code | Specification | Callers |
| - | - | - |
| `numeric::int_add`, `int_sub`, `int_mul` | The `Int` result is `wrap 32 true` of the exact result, `wrap` imported from `formal/Formal/NumericPolicy.lean` | None yet (see below) |
| `numeric::int_div`, `int_rem` | `safeDiv 32 true` and `safeRem 32 true` from the same module: `a / 0 = 0`, `MIN / -1 = MIN`, `a % 0 = a % -1 = 0` | None yet (see below) |
| `value::make_tagged_bits`, `val_*`, `is_tagged*`, `tag_of_bits`, `payload*`, `subtag_of_bits`, `nominal_*` | The 64-bit word as arithmetic (`Spec.tagged`, `Spec.nominal`) and the facts that make the encoding reversible (`Spec.Reversible`) | The Engine's flat heap (`flick-vm-core::flat`) and native regions (`flick-vm-engine::native::region`) through `flat::layout` |

Every verified function returns the specified value for every argument its
Rust type admits, without undefined behavior, a fault or divergence. The
receipt records the assumptions: a faithful pinned compiler capture, Anneal's
experimental pointer-free MIR semantics, the Lean kernel and its admitted
foundation, an intact build host, and the Landlock + seccomp sandbox of the
elaborator. The capture uses `-Coverflow-checks=no` like a release build; the
verified functions contain no operation whose result depends on that flag.

Anneal's symbolic runs stop at `Div` and `Rem`, which can fault, and at
branches on symbolic conditions. `proof/Proof/Step.lean` continues such a run
by hand: it replaces each guard by the value the path gives it, takes the
compiler's `assert`s and the division as single concrete steps, and runs the
rest symbolically (`proof/Proof/DivRem.lean`). This needs a body without calls,
so `int_div` negates in `i64` for `b == -1` instead of calling `wrapping_sub`.

## Not verified yet

- The crate's `const` items: their values enter the verified bodies as
  literals, but whole-crate (`CrateTheorem`) verification also checks each
  `const` body and needs every function proved first.
- Callers of the numeric policy: the compiler and the VM still call
  `flick_backend_support::numeric::int_arith`. Switching it to `flick-scalar`
  changes the official backend components (their optimizer folds constants
  with it), so it waits for a pinned-component rebuild.
- Other widths (`Int8` … `UInt64`) follow the same proof pattern; they are not
  in the crate yet.
- The flat heap's header words (`flick-vm-core::flat::layout::pack_word0`,
  `word0_*`, `pack_word1`, `word1_*`) are scalar and fit Profile v1; they are
  the next candidate.

## What the later VM targets need from Anneal

| Target | Code | Anneal features it needs |
| - | - | - |
| #1810 shared kernel | `vm/kernel/`, generic over value, register and heap traits | Mutable references (`&mut` state), structs, enums with payloads, `Vec`/`Box`, generics over traits, closures, loops with invariants, and capturing a crate with dependencies (the kernel depends on `flick-vm-core` and `flick-vm-stdlib`) |
| #1820 flat heap | `flick-vm-core::flat` word storage and its operations | Header words: Profile v1 today. Heap operations: slices and `Vec<u64>` indexing, structs and `&mut` (Profile v2, experimental), plus a link from the Rust heap to `Formal.FlatHeap`'s refinement theorem |
| #1825 native translation | the bytecode → Wasm translator in `vm/engine/src/native/` | Enums with payloads, `Vec`, `String` and maps over a large crate with dependencies; the emitted Wasm, Cranelift and wasmtime stay outside Anneal and trusted |

## When to revisit

Revisit on an Anneal release that does any of the following:

- evaluates `Div` and `Rem` symbolically in Profile v1: then the runs
  stepped by hand in `proof/Proof/DivRem.lean` can become symbolic runs;
- removes the "experimental Profile v2 MIR semantics" assumption, that is,
  bridges Profile v2 (references, slices, `Vec`, structs, enums with payloads)
  to its reference semantics universally: then start on the flat heap
  (#1820);
- reaches Stage 1 of its maturity track
  ([google/anneal#27](https://github.com/google/anneal/issues/27)) or admits
  crates with dependencies: then reassess the kernel (#1810).

To upgrade, bump `ANNEAL_VERSION` in `.github/workflows/anneal.yml` and the
version in `flick-scalar/AGENTS.md`, rerun `just anneal`, and adjust the proofs:
the captured MIR and Anneal's libraries change between releases.
