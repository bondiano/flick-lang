# Sealed Storage Capabilities

This document specifies how the checker derives the sealed classes `Send`,
`Share` and `DeepImmutable`, its executable model in
`flick-model/src/ownership/capabilities.rs`, and its Lean 4 mechanization in
`formal/Formal/Capabilities.lean` (definitions and implications) and
`formal/Formal/CapabilitiesSound.lean` (soundness). The user-facing rules are in the
[ownership reference](../src/content/docs/reference/ownership.md#storage-capabilities-send-share-deepimmutable).

## 1. What each capability means

Each capability is a property of everything a value reaches:

| Capability | Lean / model predicate | A value has it when |
| - | - | - |
| `DeepImmutable` | `Frozen` / `frozen` | nothing reachable is a `Ref` or `Local` cell, an `Owned` owner, a function or computation, or a `mut` or `atomic` slot |
| `Share` | `Shareable` / `shareable` | nothing reachable is a cell, an owner, a function, a value of an `affine` or `linear` type, or a `mut` slot, and each `atomic` slot holds a shareable value |
| `Send` | `Sendable` / `sendable` | nothing reachable is a cell or a function; a `mut` slot is reached only as a direct field of an `Owned` record, which moves with its owner, and each `atomic` slot holds a shareable value |

`Dup`, as a given, means that nothing reachable is an owner or a value of an
`affine` or `linear` type (`Duplicable`).

## 2. The derivation

`derive` mirrors `flick-core/src/types/classes/capability.rs`:

- Scalars hold every class; a cell holds none. A function or computation
  (`Eff`, `Lazy`, `Seq`) whose qualifier admits storage only its owner may
  use, one without a qualifier or under any but `^{}`, holds none either.
  Code under `^{}` (`Ty::Closed` in the model, `closed` in Lean) holds
  `Send` and `Share` when what it captures does, and never `DeepImmutable`.
  That such code captures no storage only its owner may use is the core
  calculus's part, not yet in Lean (see the gap in
  [the Lean README](../../formal/README.md)).
- A record or tuple holds a class when each field does. A `mut` field holds
  only `Send`, and only as a direct field of an `Owned` record; an `atomic`
  field holds `Send` and `Share` when its payload is `Share`, and never
  `DeepImmutable`.
- An error row (`Ty::ErrRow` in the model, `errRow` in Lean) holds a class
  when every error type in the row holds it (vacuously for an empty row `none`).
  A row variable holds the class when the signature's givens imply it; an open
  row checks its concrete errors and its tail. Storage capabilities (`Send`,
  `Share`, `DeepImmutable`) accept both `Type` and `ErrorRow` arguments, while
  `Dup` and `Discard` stay restricted to `Type`.
- `Owned` holds only `Send`; a value of an `affine` or `linear` type never
  holds `Share`.
- A type variable holds what the signature's givens imply: `Share` or
  `DeepImmutable` implies `Send`, and `DeepImmutable` with `Dup` implies
  `Share`.
- A named type whose constructors are visible holds a class when every field
  of every constructor does, with its arguments substituted. While it is
  unfolded, the same type under the same class is assumed to hold.
- A named type whose constructors are not visible, such as an opaque type of
  another module, holds a class only through the contract its module
  published: the contract names what each argument must have.

The checker gives up, and reports a missing capability, when a derivation
nests deeper than its depth budget or unfolds more named types than its
unfold budget. A type whose argument grows on each level, such as
`Nest a = Done | More a (Nest (List a))`, needs a new type at each level and
always reaches the budget. The fuel of `derive` stands for both budgets:
running out fails and never succeeds.

**Contracts.** At export, the checker publishes a contract for each opaque
type from its representation (`derived_contracts`): a class is published when
the representation has it while each storage-capable parameter has the
weakest class that suffices: `Send`, else `Share`, else `DeepImmutable` for
`Send`; `Share` for `Share`; `DeepImmutable` for `DeepImmutable`. A type
without a body publishes nothing, so it has no capability, apart from the
language's own types the checker lists (scalars, `String`, `FuncRef`,
`ServiceTag`, and `List` and `Redacted` of arguments that have the class).

**No declared evidence.** `instance`, `deriving` and `via` for a capability
are rejected (`FLICK-C012`).

**Claimed contracts.** A type whose representation the checker cannot see,
one without a body or a native type, may claim contracts with
`@capability Class when Class a, …`; a `Share` or `DeepImmutable` claim
gives `Send` too. Such a contract was not derived by its module, so it is an
assumption `ContractsValid` makes, not one it proves:

- A native type has a covering body that the checker sees. Each claim must
  hold of it (`contract_valid`: `derive` over the body under the claim's own
  requirements, the condition of `ContractsValid` for that one contract), or
  the claim is rejected with `FLICK-T120`–`FLICK-T122`. The native
  representation that replaces the body on some targets is not checked.
- A type without a body has no representation to check.
- Outside the built-in modules each claim needs `@reviewed` with the package
  and SHA-256 of the reviewed version (`FLICK-R016`). Inside them, a claim is
  a reviewed part of the standard library: `Bytes` and the other immutable
  values are `DeepImmutable`; the synchronized and transactional primitives
  are `Share` when their parameters are, because Go guards their storage with
  a lock or a transaction and JS and the VM run fibers on one thread.

## 3. What is proved in Lean 4

The two Lean files, pinned in `formal/Formal/Axioms.lean` with no `sorry`
and no axioms beyond `propext` and `Quot.sound`, prove:

1. **Soundness (`sound`, `closed_sound`):** if `derive` accepts a class for a
   type, every value of the type has the class as defined in section 1, for
   any substitution of the type's variables whose givens hold. This holds when
   every contract in the environment was derived by its module
   (`ContractsValid`). Values are finite, so the assumption made for a
   recursive type is discharged by induction on the size of the value: a
   recursive occurrence is always a strictly smaller value. A contract is
   used at the same value it describes, and its derivation unfolds the
   type's constructors at once, so it too needs only smaller values.
2. **Implications (`Shareable.sendable`, `Frozen.sendable`,
   `Frozen.shareable_of_dup`):** the implications between capabilities that
   the derivation uses for givens hold of values. `Frozen.not_code`: code,
   under `^{}` or not, is never `DeepImmutable`.
3. **No forged contracts (`forged_contract_unsound`):** a contract that its
   module did not derive can make `derive` accept a type with a value that
   lacks the class, so the hypothesis `ContractsValid` cannot be dropped. A
   claimed contract over a native representation or a type without a body
   is such a contract unless the claim is true of the values; the theorems
   hold for programs whose claims are, which is what `@reviewed` asserts.

## 4. Executable model

`flick-model/src/ownership/capabilities.rs` implements the same types,
values, predicates and derivation, and `derive_contracts` publishes
contracts as the checker does. Its tests check the derivation matrix
(recursive types, the same wrapper at two payloads, mixed `atomic` and `mut`
records, owners, `affine` values, functions, growing payloads and opaque
types with and without contracts), the contracts derived from
representations, the check of a claimed contract against its covering body,
the implications from givens, the forged contract, and two
`proptest` properties over generated types and their values: each derived
class holds of every value, and the implications between capabilities hold.

The model's type checker asks the same derivation of its own types
(`flick-model/src/check/capabilities.rs` and `capabilities/named.rs`), read
from the declarations flick-core exports:

- A `Send`, `Share` or `DeepImmutable` constraint is a logical premise of a
  scheme (`Premise::Holds`, `Premise::ErrorsHold` for an error row). Each use
  of the scheme owes it, and it is decided when the declaration ends, under
  the givens of the place that owes it.
- Code that captures a value which is not `Send` under those givens holds the
  owner element, so `^{}` and a `Send c` row refuse it. This covers
  `Fiber.spawn` and the parallel functions of std, whose signatures ask it.
- A field of an `Owned` record must be `Send` but for what its type variables
  stand for.
- A type whose representation its module hides has the weakest contract the
  module derives; a type without a body has what it claims.

`flick-model/src/check/tests/capabilities.rs` compares the answers with
flick-core's on a matrix of types and givens: the three classes, a capture
under `^{}`, a capture that must be `Send`, and a field of an `Owned` record.
The property `checkers_agree` compares them on generated programs.

## 5. Assumptions and proof gaps

A model proof is not a proof of the Rust compiler. The following remain
outside the Lean files and are covered by checker tests
(`tests/check/{pass,fail}/types/capabilities*.fl`,
`tests/check/projects/capabilities`) instead:

- **Rust checker correspondence:** the checker is not extracted from Lean.
  Its named types are applied types; the model's monomorphic constructor
  lists stand for the instantiated constructors the checker unfolds.
- **Kinds:** storage-capability contracts constrain parameters of kind `Type`
  or `ErrorRow` (and type constructors returning them); `Send` and `Share`
  constraints also accept `CaptureRow` arguments (allowing `Kind::Region` atoms
  checked by `Fiber.Outlives` while rejecting `Elem::Owner` and unconstrained
  capture-row variables, corresponding to `Ty::Closed` in the model and Lean).
  `DeepImmutable` stays restricted to `Type` and `ErrorRow`, and `Dup`/`Discard`
  remain restricted to `Type` (and `Row Type`).
- **Claimed contracts:** a claim's `when` may leave a parameter out, which
  says the type holds none of its values; a model contract names a class for
  every parameter. Over a covering body the checker gives such a parameter
  no class, so a body that stores it fails. The claims of native
  representations and types without a body are trusted: the model's checker
  reads them, and nothing derives them.
- **`Owned` fields:** the checker requires `Send` of every field of an
  `Owned` record (`FLICK-T117`), as the model's checker does. The Lean files
  do not state that premise.
- **Runtime behavior:** the predicates describe what a value reaches, not
  how a backend shares or moves it.
