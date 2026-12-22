# Scoped borrow surface syntax evaluation (#1284)

Status: accepted (defer dedicated borrow-block syntax; adopt existing `use` continuation sugar alongside callback loans)
Class: syntax-evaluation

## Problem

Callback loans (`borrow_owned c (fun loc -> ...)` and `borrow_read c (fun view -> ...)`)
enforce scoped exclusive and shared borrows of `Owned` records and nested `Owned`
fields without introducing general non-lexical lifetime inference or borrows
across suspension. Issue `#1284` asks whether Flick should add dedicated
surface borrow syntax that elaborates to the callback contract while preserving:

- single evaluation of receivers with observable effects,
- identical invocation count and loan lifetime,
- identical diagnostic codes and loan-origin / conflict spans, and
- full compatibility with the frozen core syntax (`#944`).

## Decision

**Defer dedicated borrow-block syntax (`borrow mut loc = recv { ... }` or
`with mut loc = recv { ... }`) until after 1.0.** Standardize flat scoped
borrows on Flick's existing continuation sugar `use p <- e` (`#1558`), which is
already part of the frozen core grammar (`#944`), while keeping the explicit
callback API (`borrow_owned`, `borrow_read`) and expression sections
(`borrow_read c .id`, `borrow_owned c helper`) usable independently.

```flick
// Explicit callback
let first =
  borrow_owned c (fun loc ->
    loc.count = loc.count + 1
    loc.count
  )

// Existing continuation sugar (`use p <- e`), flat under `flick fmt`
let second =
  use loc <- borrow_owned c
  loc.count = loc.count + 1
  loc.count
```

## Elaboration and grammar review against `#944`

The core syntax freeze (`#944`, closed) forbids reserving new keywords and
requires any post-freeze syntax to be strictly additive without taking over
valid parses. Earlier region-ergonomics evaluation (`#440`, closed) already
rejected single-purpose region block syntax in favor of general `use p <- e`
continuation statements (`#1558`).

1. **Zero grammar impact with `use`:** `use loc <- borrow_owned c` parses as
   `K::UseStmt` and elaborates through `flick_syntax::syntax::sugar::use_application`
   to `AppExpr(borrow_owned, c, FunExpr(loc, block))` without modifying the
   lexer, parser, CST, or editor grammars (`editors/`).
2. **Exact semantic and IR equivalence:** Type checking (`infer.rs`), loan
   origin tracking (`ownership/borrow.rs`, `ownership/loans.rs`), and IR
   lowering (`ir/lower/storage_primitive.rs`) recognize `use loc <- borrow_owned c`
   through the same `(head.range().0, callback.range().1)` key, emitting
   identical `StorageOp::Borrow` instructions and `OwnershipEvidence`.
3. **Single receiver evaluation:** Because Flick is strict call-by-value,
   evaluating `use loc <- borrow_owned (next_owner ())` evaluates `next_owner ()`
   once as argument 0 before calling the body lambda, matching
   `borrow_owned (next_owner ()) (fun loc -> ...)`.
4. **Diagnostic span fidelity:** Both forms report the exact same error code
   (`FLICK-T118` for return/capture escape, `FLICK-T119` for conflicting use of
   the borrowed owner, `FLICK-E001`/`FLICK-E002` for suspension or disallowed
   services/errors), point at the exact offending expression inside the body,
   and attach the related span `"the loan starts here"` to `borrow_owned <recv>`
   / `borrow_read <recv>`.

## Alternatives considered

**1. `borrow mut loc = recv { body }` / `borrow loc = recv { body }`.**
- *Grammar impact:* `borrow` is not reserved (`#944` forbids new reserved
  keywords). Contextual lookahead (`borrow mut <pat> = ...` or `borrow <pat> = ...`)
  must disambiguate from ordinary applications `borrow f x`. Even when
  disambiguated, it introduces a new CST node touching 16+ compiler, formatter,
  REPL, IDE/LSP, and editor-grammar modules (`flick-syntax`, `flick-core/src/{resolve,types,ir,fmt,repl,ide}`,
  `editors/`) plus EN/RU documentation.
- *Expressive power:* Identical to `let res =\n  use loc <- borrow_owned recv\n  body`
  (single-shot synchronous loan, no non-lexical lifetimes, no suspension).
- *Verdict:* Deferred; duplicates `use` for one specific library function after
  the core syntax freeze.

**2. `mut loc = recv { body }` (reusing reserved `mut`).**
- *Grammar impact:* Visually collides with `mut s { ... }` (named storage
  region block) and `let mut x = expr` (mutable local binding), making block
  headers harder to read and complicating error recovery when `let` is omitted.
- *Verdict:* Rejected.

**3. `with mut loc = recv { body }` (reusing reserved `with`).**
- *Grammar impact:* `with` is reserved for `match ... with` and `try ... with`.
  Overloading `with` as a prefix statement form introduces a third unrelated
  meaning for `with` while still duplicating `use`.
- *Verdict:* Rejected.

## Formatter and migration behavior

- **Formatter (`flick fmt`):** `flick-core/src/fmt/block.rs` (`use_`) and
  `printer.rs` (`statements`) already format `use loc <- borrow_owned c` flat
  at the enclosing block's column with no extra indentation for subsequent
  statements, and keep single-line shorthands (`borrow_read c .id`,
  `borrow_owned c bump_local`) compact. Both explicit callbacks and `use`
  continuations are idempotent under `flick fmt`.
- **Migration:** No migration or deprecation is required. Existing callback
  calls remain permanently valid and idiomatic for one-liners and function
  arguments (`borrow_owned c bump_local`, `borrow_read c .id`), while multi-line
  and nested/field loans can use `use loc <- borrow_owned c` to eliminate
  callback pyramid nesting.
- **Re-evaluation trigger:** Revisit dedicated borrow-block syntax only after
  1.0 if real codebase usage shows that scoping sequential loans of one owner
  via `let _ =\n  use loc <- borrow_owned c\n  ...` causes measurable ergonomic
  friction.

## Verification

- Comparative compile-pass and compile-fail fixtures:
  - `tests/check/pass/types/borrow_syntax_equivalence.fl`
  - `tests/check/fail/types/borrow_syntax_equivalence_fail.fl`
- Span-parity, IR single-evaluation, and formatter idempotence unit tests:
  - `flick-core/src/types/ownership/borrow_syntax_tests.rs`
- Runtime single-evaluation and parity check:
  - `flick/tests/borrow_syntax_eval.rs` (verifies observable receiver side
    effect count `== 1` for both explicit callback and `use` sugar).
