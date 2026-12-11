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
