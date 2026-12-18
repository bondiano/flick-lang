# Automatic Transient Collection Sessions

This document specifies the release-only dead-version analysis and edit-token
transient session lowering for persistent collections (`#1055`), together with
its soundness invariants and proof obligations.

## Goal and scope

Pure updates to persistent collections (`HashMap.insert`, `HashMap.remove`,
`HashMap.modify`, `HashSet.insert`, `HashSet.remove`, `Trie.insert`,
`Trie.remove`, `Trie.modify`, `HashRing.add`, `HashRing.remove`) allocate a
fresh structural copy along every modified spine path even when every
intermediate collection value is immediately overwritten by the next step.

In `Profile::Release`, when a backend declares target transient capabilities
(`TransientCaps`) for a collection family, the compiler recognizes chains whose
intermediate versions are provably dead and executes the chain inside one
edit-token-scoped transient session:

1. **`List.fold_left` and `List.fold_right` loops** whose callback linearly
   threads the accumulator parameter through zero or more updates of one
   collection family (including conditional `if` / `match` branches and local
   single-use `let` bindings).
2. **Self tail-recursive accumulator loops** whose parameter is linearly
   updated along every self-tail jump and only leaves the session at
   non-recursive tail exits.
3. **Uncaptured `let mut` (`Stmt::Var`) bindings** updated exclusively inside
   linear assignments or loops (`while`, `for`, `Each`, fused `List.fold_left`
   loops), automatically finishing right before the first non-update read.
4. **Nested update pipelines and single-use `let` chains** of length `>= 2`
   (both piped `|>` and nested direct calls), preserving left-to-right operand
   evaluation order.

Targets whose capabilities are disabled (`TransientCaps::NONE`, the default for
JS and Wasm) remain completely untouched. `Profile::Debug` never enables
automatic transient sessions.

## Linearity and non-escape contract

An intermediate version `v` is eligible to remain inside an active session only
when the static analyzer (`flick-backend-support/src/opt/transient/`) proves
all of the following:

- **Single linear consumption (`MultiUse`):** `v` is consumed at most once,
  solely as the collection operand of the next recognized update of the same
  collection family (`MixedCollection` declines mixed chains).
- **No closure capture (`CapturedByClosure`):** `v` does not appear free inside
  any lambda, local function, or lazy generator.
- **No data-structure escape (`StoredInData`):** `v` is not placed into a
  record, tuple, list, constructor, record update/overlay, or storage cell.
- **No cross-fiber transfer (`CrossesFiber`):** `v` does not appear inside
  `task`, `await`, `within`, owner-evidence brackets, or `perform` arguments.
- **No unknown calls (`UnknownCall`):** `v` is never passed to any function
  other than a recognized update step on the same collection family.
- **No handler boundary escape (`EscapesHandle`):** `v` does not cross an
  enclosing `handle` / `try` arm inside the session.

Any violation declines the session and records a deterministic counter in
`TransientStats` (included in `OptimizeReport::transient`), leaving the code on
the persistent path.

## Edit-token copy-on-write and unwind safety

Every Go runtime session (`HashMap*Session`, `HashSet*Session`, `TrieSession`,
`HashRingSession`) owns a fresh heap `*editToken{active: true}` allocated at
`Begin`:

- **Copy-on-write ownership:** An in-session update mutates a node in place
  **only** when `node.edit == sess.token && sess.token.active`. Every node
  reachable from the starting value `orig` (or any earlier frozen version) has
  `edit == nil` or a distinct closed token and is copied before mutation.
- **Slab allocation:** Typed HAMT sessions (`hamt_typed_slab.go`) and typed
  ternary-search-tree `Trie` sessions (`trie_transient.go`) allocate fresh
  nodes, entries, and child slices from session-local chunked slabs with
  3-index slice capacity clamping (`slab[0:n:reserve]`), amortizing 10,000+
  inserts to `< 0.01` Go heap allocations per insert while ensuring post-`Finish`
  persistent updates never corrupt adjacent slab slots.
- **O(1) close on normal exit (`Finish`):** `Finish()` sets
  `token.active = false` in O(1), permanently freezing every node stamped with
  `token` so subsequent updates (persistent or in a later session) must copy on
  write.
- **Abort safety on failure/unwind (`Abort`):** Flick's algebraic effects are
  one-shot. When an effectful step inside a session fails (`fail`), aborts, or
  discontinues, Go unwinds the stack, `defer sess.Abort()` closes
  `token.active = false` (loop-scoped effectful sessions wrap in an inline
  closure so `defer` runs per iteration), and `orig` plus every still-reachable
  snapshot remains bit-for-bit unchanged.

## Go runtime representation of `Trie` and `HashRing`

On the Go target (`@native ... when go`), `Trie` and `HashRing` use typed Go
runtime data structures (`flickrt.typedTrie[V]` and `flickrt.typedHashRing[V]`)
with edit-token transient sessions while keeping the pure Flick implementations
in `packages/std/src/Trie.fl` (`Trie.Node`) and `packages/std/src/HashRing.fl`
unchanged as the portable implementation for JS, VM, Wasm, and `flick-model`.

- `Trie` preserves exact UTF-16 code-unit ordering (matching JS `String.charCodeAt`
  and pure Flick `Trie.fl`) with a zero-allocation ASCII fast path and stack-buffered
  UTF-16 decoding for non-ASCII keys.
- `HashRing` defers virtual-point generation and `slices.SortStableFunc` until
  `Finish()` during a transient session, turning `N` sequential `add`/`remove`
  updates into a single rebuild and sort while keeping `orig` intact on `Abort()`.

## Formal verification map

The Lean 4 formalization in `formal/Formal/Equiv/Transient.lean` (axiom-pinned
in `formal/Formal/Axioms/Transient.lean`) proves two layers with zero `sorry`
and no custom axioms:

| Theorem | Module | Guarantee |
| - | - | - |
| `applyOp_preserves_unowned` | `Flick.Transient` | Copy-on-write never mutates any node not owned by the active session token |
| `session_finish_matches_persistent` | `Flick.Transient` | `begin` -> `applyOps` -> `finish` yields the exact persistent fold result, closes the token, and preserves every prior version |
| `session_abort_preserves_orig` | `Flick.Transient` | Mid-chain `abort` closes the token and leaves `orig` and every prior snapshot unchanged |
| `closed_token_never_mutates_in_place` | `Flick.Transient` | After `finish` or `abort`, no operation under the closed token can mutate any existing node in place |
| `transient_chain_ctxEquiv` | `Flick.Equiv` | Core-calculus `CtxEquiv` for non-empty linear dead-version update chains |
| `transient_fold_ctxEquiv` | `Flick.Equiv` | Core-calculus `CtxEquiv` for `List.fold_left` transient sessions |

As with all model proofs in this repository, the Lean proofs establish soundness
of the edit-token CoW invariant and core-calculus rewrite; Rust codegen, Go
runtime implementations, and cross-target parity are separately verified by
`flick-backend-support`, `runtime-go`, `flick-model`, and end-to-end JS/Go
tests.
