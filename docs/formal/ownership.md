# Source Ownership, Loans, and Atomic Handoff

This document specifies the formal boundary of Flick's source-level ownership
layer (`#565`, `OWN-13`), its executable model in
`flick-model/src/ownership.rs`, and its Lean 4 mechanization in
`formal/Formal/Ownership.lean`.

## 1. Distinction from Phase M memory IR

Source ownership and Phase M reference counting are separate contracts:

| Layer | Mechanism | Purpose |
| - | - | - |
| Source ownership (`#565`) | Sealed `Dup` / `Discard` classes, `linear` / `affine` types, `Once`, `Owned`, `borrow_owned` / `borrow_read` | Static protocol safety: forbids unauthorized duplication and implicit dropping of logical owners |
| Memory IR (`docs/formal/memory.md`) | Counted `Dup` / `Drop` / `Reuse` instructions (`Formal/Memory*.lean`) | Physical memory reclamation and FBIP reuse for permitted source operations |

Physical sharing or reference-count retention in a backend never authorizes a
source-level duplication that `Dup` forbids, and garbage-collected runtimes
(JS/Go) do not replace static `Discard` accounting.

## 2. What is proved in Lean 4

`formal/Formal/Ownership.lean` (pinned in `formal/Formal/Axioms.lean` with zero
`sorry` and only `propext` / no axioms) proves:

1. **Preservation (`Step.preserves_wellFormed`, `Steps.preserves_wellFormed`):**
   Every valid transition (shared/exclusive loan entry and exit, task/channel
   transfer, acceptance/rejection, `defer`/`errdefer` registration and cleanup,
   and caller discharge) preserves `Resource.wellFormed`: exclusive-loan mutual
   exclusion (`LoansValid`) and the invariant that active loans exist only while
   the resource is caller-owned.
2. **Non-duplication and callable cardinality (`no_double_move_non_dup`,
   `once_callable_blocks_reusable`, `reusable_widens_to_once_only`):**
   Moving a `!Dup` binding transitions `live -> moved` and rejects any later
   use; capturing a `!Dup` type requires `once` cardinality (`Once`) and cannot
   satisfy `reusable`; `reusable` widens safely to `once`, never the reverse.
3. **Obligation accounting (`obligation_accounting_scope_exit`,
   `unconsumed_linear_fails_exit`):**
   Every `!Discard` (`linear`) binding in a scope satisfying `ScopeExitOk` is
   discharged (`moved`), and any unconsumed `live` linear binding refutes
   `ScopeExitOk`.
4. **Loan confinement (`loan_blocks_move_and_discharge`,
   `exclusive_loan_blocks_nested_borrow`,
   `shared_loan_allows_nested_shared_blocks_exclusive`,
   `field_loan_freezes_binding`,
   `shared_field_loan_keeps_binding_readable`,
   `loan_confined_excludes_handle`):**
   Active loans prevent authority transfers and discharge; exclusive loans block
   every nested borrow; shared loans permit nested shared borrows while blocking
   exclusive borrows. `borrowBinding` lends a place: the binding itself or a
   field reached by a path. An exclusive loan of a field freezes the binding
   (`lending`), a duplicable view included, so it is neither used nor lent
   again until the loan ends; a shared loan of a field leaves a duplicable
   binding readable. A loan-confined callback return type cannot mention the
   callback's region `r`.
5. **Atomic transfer and cancellation handoff
   (`channel_handoff_atomic_no_competing_cleanup`,
   `errdefer_blocks_competing_defer`):**
   Transferring an owner to a channel admits atomic acceptance (`discharged`)
   or atomic rejection/cancellation back to `caller` with no unowned interval
   and no competing cleanup authority; an armed `errdefer` cannot race with a
   competing `defer` on the same resource.

## 3. Executable model counterparts

`flick-model/src/ownership.rs` implements the corresponding executable state
machine (`UsageEnv`, `MoveState`, `ResourceStore`, `Event`, `check_scope_exit`,
and `step`) with unit tests and `proptest` properties checked by `just model`.
`UsageEnv::enter_field_borrow` is `borrowBinding` at a field place.

## 4. Assumptions and proof gaps

A model proof is not a proof of the Rust compiler or either runtime. The
following remain outside `Formal/Ownership.lean` and are covered by compiler,
IR validator, and cross-runtime tests instead:

- **Rust checker correspondence:** `flick-core/src/types/ownership/*`,
  `flick-core/src/types/classes/ownership*`, and `flick-core/src/types/ffi/ownership.rs`
  are not extracted from Lean.
- **Managed abnormal cleanup:** `defer` and `errdefer` discharge obligations
  under cooperative failure and interruption; forced process termination
  (`SIGKILL`), host OOM, and unreviewed external bugs remain outside guaranteed
  cleanup.
- **External FFI contracts:** `owned i`, `retention call`, and `reviewed "<fingerprint>"`
  are checked syntactically and statically at foreign declarations, while host
  JavaScript/Go/native code behavior behind a reviewed wrapper is a trusted
  audit boundary.
  An argument `retention call` borrows is an exclusive loan of its binding
  (`enter_borrow`), which ends when the call returns (`exit_borrow`): the
  rules and their proofs are those of `loan_blocks_move_and_discharge`. That
  the host returns nothing it was lent is part of the audit.
- **IR, optimizer, and backend correspondence:** `StorageOp::Borrow` validation
  in `flick-ir`, inliner/hoist guards in `flick-backend-support`, and JS/Go/VM
  runtime implementations of `borrow_owned`, `borrow_read`, `Queue.offer_owned`,
  `Queue.close_drain`, and `Fiber.spawn_once` are verified by tests rather than
  mechanized extraction.
- **Non-lexical lifetimes and borrowing across suspension:** Explicitly out of
  scope for the bounded synchronous callback subset (`borrow_owned` / `borrow_read`)
  and rejected statically by the checker.
