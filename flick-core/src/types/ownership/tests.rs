//! Focused tests for plugin-expanded ownership checking (`OWN-15`) and
//! diagnostic related spans (`T106`..`T110`).

use crate::diagnostics::codes;
use crate::source::SourceMap;

#[test]
fn plugin_expanded_code_undergoes_ownership_checks() {
    let source = "\
module App.PluginOwnership exposing (..)

import Ui

linear type Ticket = Ticket Int

use_ticket : Ticket -> Int
let use_ticket (Ticket n) = n

component dup_view (t : Ticket) =
  let _ = (use_ticket t, use_ticket t)
  Ui.text \"ok\"

component leak_view (t : Ticket) =
  Ui.text \"ok\"
";
    let mut sources = SourceMap::default();
    let file = sources.add("App/PluginOwnership.fl", source);
    let diagnostics = crate::check_with_packages(&sources, file, &["std", "ui"]);
    assert!(
        diagnostics.iter().any(|d| d.code == codes::T106),
        "expected FLICK-T106 from plugin-expanded component body, got: {diagnostics:?}"
    );
    assert!(
        diagnostics.iter().any(|d| d.code == codes::T107),
        "expected FLICK-T107 from plugin-expanded component body, got: {diagnostics:?}"
    );
}

#[test]
fn ownership_diagnostics_carry_binding_move_and_op_related_spans() {
    let source = "\
module App.RelatedSpans exposing (..)

linear type Ticket = Ticket Int

use_ticket : Ticket -> Int
let use_ticket (Ticket n) = n

effect Step =
  control step : Unit ->{} Int

bad_move : Ticket -> (Int, Int)
let bad_move t = (use_ticket t, use_ticket t)

bad_resume : Ticket ->{} Int
let bad_resume t =
  try
    let n = Step.step ()
    n + use_ticket t
  with
  | Step.step () -> resume 1 + resume 2
";
    let mut sources = SourceMap::default();
    let file = sources.add("App/RelatedSpans.fl", source);
    let diagnostics = crate::check(&sources, file);
    let t106 = diagnostics
        .iter()
        .find(|d| d.code == codes::T106)
        .expect("expected T106");
    assert!(
        t106.related.iter().any(|r| r.message == "value moved here"),
        "expected first-move related span on T106: {t106:?}"
    );
    assert!(
        t106.related.iter().any(|r| r.message == "`t` bound here"),
        "expected binder related span on T106: {t106:?}"
    );
    let t110 = diagnostics
        .iter()
        .find(|d| d.code == codes::T110)
        .expect("expected T110");
    assert!(
        t110.related
            .iter()
            .any(|r| r.message == "effect performed while value is live"),
        "expected op-span related label on T110: {t110:?}"
    );
    assert!(
        t110.related
            .iter()
            .any(|r| r.message == "first `resume` here"),
        "expected first-resume related label on T110: {t110:?}"
    );
}

/// The span of the one-letter name that ends the only occurrence of `marker`.
fn end_span(source: &str, marker: &str) -> (u32, u32) {
    assert_eq!(source.matches(marker).count(), 1, "marker `{marker}`");
    let end = source.find(marker).expect("marker") + marker.len();
    let start = end - 1;
    (
        u32::try_from(start).expect("offset"),
        u32::try_from(end).expect("offset"),
    )
}

#[test]
fn owned_use_after_transfer_points_at_the_transfer_site() {
    let source = "\
module App.OwnedTransfer exposing (..)

type alias Counter = { name : String; mut count : Int }

type alias Slot = { tag : Int; box : Owned Counter }

fresh : String ->{} Owned Counter
let fresh name = { name = name; count = 0 }

take_owned : Owned Counter ->{} Int
let take_owned o = o.count

take_with : Owned Counter -> Int ->{} Int
let take_with o n = take_owned o + n

via_binding : Unit ->{} Int
let via_binding () =
  let a = fresh \"a\"
  let moved_to = a
  take_owned moved_to + take_owned a

via_branch : Bool ->{} Int
let via_branch flag =
  let b = fresh \"b\"
  let n = if flag then take_owned b else 0
  n + take_owned b

via_record : Unit ->{} Int
let via_record () =
  let c = fresh \"c\"
  let slot : Slot = { tag = 1; box = c }
  slot.tag + take_owned c

via_partial : Unit ->{} Int
let via_partial () =
  let d = fresh \"d\"
  let g = take_with d
  g 1 + take_owned d
";
    let mut sources = SourceMap::default();
    let file = sources.add("App/OwnedTransfer.fl", source);
    let diagnostics = crate::check(&sources, file);
    let cases = [
        ("moved_to + take_owned a", "let moved_to = a"),
        ("n + take_owned b", "if flag then take_owned b"),
        ("slot.tag + take_owned c", "box = c"),
        ("g 1 + take_owned d", "take_with d"),
    ];
    assert_eq!(
        diagnostics.iter().filter(|d| d.code == codes::T106).count(),
        cases.len(),
        "{diagnostics:?}"
    );
    for (use_site, transfer) in cases {
        let used = end_span(source, use_site);
        let moved = end_span(source, transfer);
        let t106 = diagnostics
            .iter()
            .find(|d| d.code == codes::T106 && d.span.is_some_and(|s| (s.start, s.end) == used))
            .unwrap_or_else(|| panic!("no T106 at `{use_site}`: {diagnostics:?}"));
        assert!(
            t106.related.iter().any(|r| {
                r.message == "value moved here" && (r.span.start, r.span.end) == moved
            }),
            "T106 at `{use_site}` should point at `{transfer}`: {t106:?}"
        );
    }
}

#[test]
fn loan_diagnostics_point_at_the_site_and_the_loan_origin() {
    let source = "\
module App.Loans exposing (..)

type alias Counter = { id : Int; mut count : Int }

make : Int ->{} Owned Counter
let make n = { id = n; count = 0 }

escape : Unit ->{} Int
let escape () =
  let c = make 1
  let read = borrow_owned c (fun loc -> fun () -> loc.count)
  ignore c
  read ()

conflict : Unit ->{} Int
let conflict () =
  let c = make 1
  borrow_owned c (fun loc ->
    loc.count = 2
    borrow_read c .id
  )
";
    let mut sources = SourceMap::default();
    let file = sources.add("App/Loans.fl", source);
    let diagnostics = crate::check(&sources, file);
    let range = |start: usize, needle: &str| {
        let start = u32::try_from(start).expect("small source");
        (
            start,
            start + u32::try_from(needle.len()).expect("short needle"),
        )
    };
    let loan = "borrow_owned c";
    let cases = [
        (
            codes::T118,
            range(
                source.find("fun () -> loc.count").expect("closure"),
                "fun () -> loc.count",
            ),
            range(source.find(loan).expect("first loan"), loan),
        ),
        (
            codes::T119,
            range(source.find("c .id").expect("owner use"), "c"),
            range(source.rfind(loan).expect("second loan"), loan),
        ),
    ];
    for (code, site, origin) in cases {
        let found = diagnostics
            .iter()
            .find(|d| d.code == code && d.span.is_some_and(|s| (s.start, s.end) == site))
            .unwrap_or_else(|| panic!("expected {code:?} at {site:?}: {diagnostics:?}"));
        assert!(
            found.related.iter().any(|r| {
                r.message == "the loan starts here" && (r.span.start, r.span.end) == origin
            }),
            "expected the loan origin on {code:?}: {found:?}"
        );
    }
}

#[test]
fn an_exclusive_loan_in_a_shared_callback_points_at_both_loans() {
    let source = "\
module App.NestedLoans exposing (..)

type alias Counter = { id : Int; mut count : Int }

make : Int ->{} Owned Counter
let make n = { id = n; count = 0 }

nested : Unit ->{} Int
let nested () =
  let c = make 1
  let d = make 2
  let n = borrow_read c (fun view -> borrow_owned d (fun inner -> view.id + inner.count))
  ignore c
  ignore d
  n
";
    let mut sources = SourceMap::default();
    let file = sources.add("App/NestedLoans.fl", source);
    let diagnostics = crate::check(&sources, file);
    let at = |needle: &str| {
        let start = u32::try_from(source.find(needle).expect("in source")).expect("small");
        (start, start + u32::try_from(needle.len()).expect("short"))
    };
    let conflict = diagnostics
        .iter()
        .find(|d| d.code == codes::T119)
        .unwrap_or_else(|| panic!("expected T119: {diagnostics:?}"));
    assert_eq!(
        conflict.span.map(|s| (s.start, s.end)),
        Some(at("borrow_owned d"))
    );
    assert!(
        conflict.related.iter().any(|r| {
            r.message == "the loan starts here" && (r.span.start, r.span.end) == at("borrow_read c")
        }),
        "expected the shared loan's origin: {conflict:?}"
    );
    assert!(
        !diagnostics.iter().any(|d| d.code == codes::E001),
        "the conflict replaces the runtime-call error: {diagnostics:?}"
    );
}

#[test]
fn a_write_in_a_shared_callback_points_at_the_write_and_the_shared_loan() {
    let source = "\
module App.SharedWrite exposing (..)

type alias Counter = { id : Int; mut count : Int }

make : Int ->{Alloc} Owned Counter
let make n = { id = n; count = 0 }

copy : Unit ->{State} Int
let copy () =
  let c = make 1
  let d = make 2
  let n =
    borrow_owned c (fun outer ->
      borrow_read d (fun view ->
        let seen = outer.count
        outer.count = view.id
        seen
      )
    )
  ignore c
  ignore d
  n
";
    let mut sources = SourceMap::default();
    let file = sources.add("App/SharedWrite.fl", source);
    let diagnostics = crate::check(&sources, file);
    let at = |needle: &str| {
        let start = u32::try_from(source.find(needle).expect("in source")).expect("small");
        (start, start + u32::try_from(needle.len()).expect("short"))
    };
    let [conflict] = diagnostics.as_slice() else {
        panic!("only the write is rejected: {diagnostics:?}");
    };
    assert_eq!(conflict.code, codes::T119);
    assert_eq!(
        conflict.span.map(|s| (s.start, s.end)),
        Some(at("outer.count = view.id"))
    );
    assert!(
        conflict.related.iter().any(|r| {
            r.message == "the loan starts here" && (r.span.start, r.span.end) == at("borrow_read d")
        }),
        "expected the shared loan's origin: {conflict:?}"
    );
}

#[test]
fn a_frozen_view_points_at_its_use_and_the_field_loan() {
    let source = "\
module App.FieldLoan exposing (..)

type alias Counter = { id : Int; mut count : Int }
type alias Holder = { tag : Int; inner : Owned Counter }

make : Int ->{Alloc} Owned Holder
let make n =
  let c : Owned Counter = { id = n; count = 0 }
  { tag = n; inner = c }

peek : Unit ->{State} Int
let peek () =
  let h = make 1
  let n =
    borrow_owned h (fun lo ->
      borrow_owned lo.inner (fun li ->
        li.count = lo.tag
        li.count
      )
    )
  ignore h
  n
";
    let mut sources = SourceMap::default();
    let file = sources.add("App/FieldLoan.fl", source);
    let diagnostics = crate::check(&sources, file);
    let at = |needle: &str| {
        let start = u32::try_from(source.find(needle).expect("in source")).expect("small");
        (start, start + u32::try_from(needle.len()).expect("short"))
    };
    let [conflict] = diagnostics.as_slice() else {
        panic!("only the use of the frozen view is rejected: {diagnostics:?}");
    };
    assert_eq!(conflict.code, codes::T119);
    let (start, _) = at("lo.tag");
    assert_eq!(
        conflict.span.map(|s| (s.start, s.end)),
        Some((start, start + 2))
    );
    assert!(
        conflict
            .related
            .iter()
            .any(|r| (r.span.start, r.span.end) == at("borrow_owned lo.inner")),
        "{:?}",
        conflict.related
    );
}
