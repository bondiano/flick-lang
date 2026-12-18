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
