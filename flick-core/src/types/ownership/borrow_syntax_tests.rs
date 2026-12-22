//! Comparative elaboration, diagnostic span-fidelity, IR single-evaluation,
//! and formatter idempotence tests for `#1284` (evaluating `use p <- borrow_owned recv`
//! continuation sugar against explicit callback loans).

use crate::diagnostics::codes;
use crate::fmt;
use crate::ir::{self, Expr, ExprKind, ItemKind};
use crate::resolve;
use crate::source::{FileId, SourceMap};
use crate::syntax;
use crate::types::{self, ForeignBackendSpec, Limits, Options, StaticContext, Thresholds, Watched};
use flick_ir::StorageOp;

#[test]
fn use_sugar_and_callback_report_identical_loan_origins_and_conflict_spans() {
    let source = r"module App.BorrowSyntaxSpans exposing (..)

type alias Counter = { id : Int; mut count : Int }

make : Int ->{Alloc} Owned Counter
let make n = { id = n; count = 0 }

escape_cb : Unit ->{State} Int
let escape_cb () =
  let c = make 1
  let read = borrow_owned c (fun loc -> fun () -> loc.count)
  ignore c
  read ()

escape_use : Unit ->{State} Int
let escape_use () =
  let c = make 1
  let read =
    use loc <- borrow_owned c
    fun () -> loc.count
  ignore c
  read ()

conflict_cb : Unit ->{State} Int
let conflict_cb () =
  let c = make 1
  borrow_owned c (fun loc ->
    loc.count = 2
    borrow_read c .id
  )

conflict_use : Unit ->{State} Int
let conflict_use () =
  let c = make 1
  use loc <- borrow_owned c
  loc.count = 2
  borrow_read c .id
";
    let mut sources = SourceMap::default();
    let file = sources.add("App/BorrowSyntaxSpans.fl", source);
    let diagnostics = crate::check(&sources, file);

    let nth_range = |needle: &str, nth: usize| {
        let (start, _) = source
            .match_indices(needle)
            .nth(nth)
            .unwrap_or_else(|| panic!("missing occurrence {nth} of `{needle}`"));
        let start = u32::try_from(start).expect("small source");
        let len = u32::try_from(needle.len()).expect("short needle");
        (start, start + len)
    };

    let cases = [
        (
            "escape_cb",
            codes::T118,
            nth_range("fun () -> loc.count", 0),
            nth_range("borrow_owned c", 0),
        ),
        (
            "escape_use",
            codes::T118,
            nth_range("fun () -> loc.count", 1),
            nth_range("borrow_owned c", 1),
        ),
        (
            "conflict_cb",
            codes::T119,
            {
                let (s, _) = nth_range("c .id", 0);
                (s, s + 1)
            },
            nth_range("borrow_owned c", 2),
        ),
        (
            "conflict_use",
            codes::T119,
            {
                let (s, _) = nth_range("c .id", 1);
                (s, s + 1)
            },
            nth_range("borrow_owned c", 3),
        ),
    ];

    for (label, code, site, origin) in cases {
        let found = diagnostics
            .iter()
            .find(|d| d.code == code && d.span.is_some_and(|s| (s.start, s.end) == site))
            .unwrap_or_else(|| panic!("{label}: expected {code:?} at {site:?}: {diagnostics:?}"));
        assert!(
            found.related.iter().any(|r| {
                r.message == "the loan starts here" && (r.span.start, r.span.end) == origin
            }),
            "{label}: expected related loan origin at {origin:?}: {found:?}"
        );
    }
}

#[test]
fn use_sugar_and_callback_lower_receiver_once_into_identical_storage_borrow_shape() {
    let source = r"module App.BorrowIr exposing (by_cb, by_use)

import Ref

type alias Counter = { id : Int; mut count : Int }

next_owner : Ref Int ->{State} Owned Counter
let next_owner calls =
  Ref.update calls (+ 1)
  { id = Ref.get calls; count = 0 }

by_cb : Ref Int ->{State} Int
let by_cb calls =
  borrow_owned (next_owner calls) (fun loc ->
    loc.count = loc.id + 1
    loc.count
  )

by_use : Ref Int ->{State} Int
let by_use calls =
  use loc <- borrow_owned (next_owner calls)
  loc.count = loc.id + 1
  loc.count
";
    let file = FileId::default();
    let parsed = syntax::parse(source, file);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let mod_syntax = resolve::module_syntax(&parsed.tree, source, file);
    let module = resolve::Module {
        name: "App.BorrowIr",
        file,
        text: source,
        tree: &parsed.tree,
        syntax: &mod_syntax,
        generated: resolve::NO_GENERATED,
    };
    let builtins = types::builtins();
    let lookup = |name: &str| builtins.iter().find(|i| i.module == name).cloned();
    let (mut iface, mut diags) = resolve::resolve(&module, &lookup);
    let local = |name: &str| name == "App.BorrowIr";
    let backend = ForeignBackendSpec::js();
    let (checked, typing) = types::check_typed_with_static_context(
        &module,
        &lookup,
        builtins,
        Options {
            local: &local,
            limits: Limits::default(),
            no_let_assert: false,
            thresholds: Thresholds::default(),
            watched: Watched::none(),
            stages_by_class: false,
            foreign_backend: &backend,
            validate_foreign_metadata: true,
            native_overrides: None,
            plugin_attributes: &[],
        },
        &mut iface,
        StaticContext::default(),
    );
    diags.extend(checked);
    assert!(diags.is_empty(), "{diags:?}");

    let lowered = ir::lower(&module, &typing).expect("lowers cleanly");
    let count_ops = |fn_name: &str| -> (usize, usize) {
        fn walk(expr: &Expr, borrows: &mut usize, next_calls: &mut usize) {
            match &expr.kind {
                ExprKind::Storage(s) if matches!(s.op, StorageOp::Borrow { .. }) => {
                    *borrows += 1;
                }
                ExprKind::Global { name, .. } if name == "next_owner" => {
                    *next_calls += 1;
                }
                _ => {}
            }
            expr.each_child(&mut |child| walk(child, borrows, next_calls));
        }
        let body = lowered
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ItemKind::Value { name, body, .. } if name == fn_name => Some(body),
                _ => None,
            })
            .expect("lowered item");
        let (mut borrows, mut next_calls) = (0, 0);
        walk(body, &mut borrows, &mut next_calls);
        (borrows, next_calls)
    };

    assert_eq!(count_ops("by_cb"), (1, 1));
    assert_eq!(count_ops("by_use"), (1, 1));
}

#[test]
fn formatter_keeps_use_borrow_flat_and_idempotent() {
    let source = r"module App.BorrowFmt exposing (update_both)

type alias Counter = { id : Int; mut count : Int }

make_counter : Int ->{Alloc} Owned Counter
let make_counter n = { id = n; count = 0 }

update_both : Unit ->{State} Int
let update_both () =
  let c = make_counter 1
  let a =
    borrow_owned c (fun loc ->
      loc.count = loc.count + 1
      loc.count
    )
  let b =
    use loc <- borrow_owned c
    loc.count = loc.count + 1
    loc.count
  ignore c
  a + b
";
    let first = fmt::format(source, FileId::default()).expect("formats cleanly");
    let second = fmt::format(&first, FileId::default()).expect("idempotent format");
    assert_eq!(first, second, "formatter must be idempotent");
    assert!(
        first.contains("  let b =\n    use loc <- borrow_owned c\n    loc.count = loc.count + 1\n    loc.count\n"),
        "use-borrow stays flat at block column:\n{first}"
    );
}
