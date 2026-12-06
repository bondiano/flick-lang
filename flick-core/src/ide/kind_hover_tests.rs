use std::sync::atomic::AtomicBool;

use super::tests::fixture_of;
use super::{HoverCancelled, Target};
use crate::diagnostics::{Diagnostic, Severity};
use crate::types::EvalBudget;

#[test]
fn kind_hover_documents_every_builtin_and_row_constructor() {
    let source = "module App.Kinds exposing (..)

type Sample
  (a : Type)
  (services : ServiceRow)
  (errors : ErrorRow)
  (captures : CaptureRow)
  (fields : FieldRow)
  (label : Symbol)
  (region : Region)
  (constraint : Constraint)
  (row : Row Type)
  (higher_row : Row (Type -> Type))
";
    let f = fixture_of(&[("src/App/Kinds.fl", source)]);
    let ide = f.ide();
    assert!(
        ide.analysis.diagnostics.iter().all(Diagnostic::unnecessary),
        "{:?}",
        ide.analysis.diagnostics
    );
    let file = f.file("App.Kinds");
    for (needle, code, phrase) in [
        ("a : Type", "Type", "ordinary value types"),
        ("services : ServiceRow", "ServiceRow", "service identities"),
        ("errors : ErrorRow", "ErrorRow", "errors a computation"),
        (
            "captures : CaptureRow",
            "CaptureRow",
            "regions a value may capture",
        ),
        ("fields : FieldRow", "FieldRow", "record field rows"),
        ("label : Symbol", "Symbol", "type-level string labels"),
        ("region : Region", "Region", "region identity"),
        (
            "constraint : Constraint",
            "Constraint",
            "type-class constraints",
        ),
        ("row : Row Type", "Row k", "whose entries have kind `k`"),
        (
            "higher_row : Row (Type -> Type)",
            "Row k",
            "whose entries have kind `k`",
        ),
    ] {
        let start =
            source.find(needle).expect("kind annotation") + needle.find(':').expect("present") + 2;
        let start = u32::try_from(start).expect("small");
        let width = if code == "Row k" { 3 } else { code.len() };
        let (markdown, range) = ide.hover(file, start + 1).expect("kind hover");
        assert_eq!(range, (start, start + u32::try_from(width).expect("small")));
        assert!(
            markdown.starts_with(&format!("```flick\n{code}\n```\n\n")),
            "{markdown}"
        );
        assert!(markdown.contains(phrase), "{markdown}");
    }
    let nested_type =
        u32::try_from(source.find("Row (Type -> Type)").expect("present") + 5).expect("present");
    assert!(
        ide.hover(file, nested_type + 1)
            .expect("nested kind hover")
            .0
            .contains("ordinary value types")
    );
    let arrow = u32::try_from(source.find("Type -> Type").expect("present") + "Type ".len())
        .expect("present");
    let (markdown, range) = ide.hover(file, arrow).expect("kind arrow hover");
    assert_eq!(range, (arrow, arrow + 2));
    assert!(
        markdown.starts_with("```flick\nType -> Type\n```"),
        "{markdown}"
    );
    assert!(
        markdown.contains("A kind arrow describes a type constructor"),
        "{markdown}"
    );
}

#[test]
fn named_kind_hover_shows_its_declaration_and_member_kind() {
    let source = "module App.Kinds exposing (..)

/// Controls the state of a switch.
kind Mode = Off | On

type Switch (mode : Mode)
";
    let f = fixture_of(&[("src/App/Kinds.fl", source)]);
    let ide = f.ide();
    assert!(
        ide.analysis.diagnostics.iter().all(Diagnostic::unnecessary),
        "{:?}",
        ide.analysis.diagnostics
    );
    let file = f.file("App.Kinds");
    for needle in ["Mode =", "mode : Mode"] {
        let start = u32::try_from(
            source.find(needle).expect("present") + needle.rfind("Mode").expect("present"),
        )
        .expect("present");
        let (markdown, range) = ide.hover(file, start + 1).unwrap_or_else(|| {
            panic!(
                "named kind hover at {needle}: {:?}",
                ide.symbol_at(file, start + 1)
            )
        });
        assert_eq!(range, (start, start + 4));
        assert!(
            markdown.starts_with("```flick\nkind Mode = Off | On\n```"),
            "{markdown}"
        );
        assert!(
            markdown.contains("Controls the state of a switch."),
            "{markdown}"
        );
    }
    let start = u32::try_from(source.find("Off |").expect("present")).expect("present");
    let (markdown, range) = ide.hover(file, start + 1).expect("kind member hover");
    assert_eq!(range, (start, start + 3));
    assert!(
        markdown.starts_with("```flick\nOff : Mode\n```"),
        "{markdown}"
    );
    assert!(
        markdown.contains("A member of the finite kind `Mode`."),
        "{markdown}"
    );
}

#[test]
fn imported_kind_annotation_hovers_and_navigates_to_its_declaration() {
    let owner = "module App.Mode exposing (Mode(..), Type(..))

/// The available operating modes.
kind Mode = Off | On

kind Type = Small | Large
";
    let user = "module App.Main exposing (..)

import App.Mode exposing (Mode)

type Switch (mode : Mode)

type Indexed (index : App.Mode.Type)
";
    let f = fixture_of(&[("src/App/Mode.fl", owner), ("src/App/Main.fl", user)]);
    let ide = f.ide();
    assert!(
        ide.analysis.diagnostics.iter().all(Diagnostic::unnecessary),
        "{:?}",
        ide.analysis.diagnostics
    );
    let file = f.file("App.Main");
    let start = u32::try_from(user.find("mode : Mode").expect("present") + "mode : ".len())
        .expect("present");
    let (symbol, range) = ide.symbol_at(file, start + 1).expect("kind symbol");
    assert_eq!(range, (start, start + 4));
    assert_eq!(
        ide.definition(&symbol).expect("kind definition").target,
        Target::File(f.file("App.Mode"))
    );
    let (markdown, _) = ide.hover(file, start + 1).expect("kind hover");
    assert!(
        markdown.starts_with("```flick\nkind Mode = Off | On\n```"),
        "{markdown}"
    );
    assert!(
        markdown.contains("The available operating modes."),
        "{markdown}"
    );
    let start = u32::try_from(user.rfind("Type").expect("present")).expect("present");
    let (markdown, range) = ide.hover(file, start + 1).expect("qualified kind hover");
    assert_eq!(range, (start, start + 4));
    assert!(
        markdown.starts_with("```flick\nkind Type = Small | Large\n```"),
        "{markdown}"
    );
    assert!(
        markdown.contains("A kind defined by a `kind` declaration and its members."),
        "{markdown}"
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn type_let_hover_covers_computed_rows_source_spelling_blocked_exhausted_cancelled_and_emoji() {
    let errors = "module App.Errors exposing (Missing(..), Timeout(..))

type error Missing = Missing

type error Timeout = Timeout
";
    let policy = "module App.Policy exposing (WithoutMissing, ElemOrSelf, Spin, Counted(..))

import App.Errors exposing (Missing)

/// Drops `Missing` from an expected-error row.
type WithoutMissing : ErrorRow -> ErrorRow
type let WithoutMissing e = {; -Missing | e}

/// Element type of a `List`, or the type itself.
type ElemOrSelf : Type -> Type
type let ElemOrSelf t =
  match t with
  | List a -> a
  | other -> other

/// Recursive Peano step counter.
type Spin : Nat -> Nat
type let rec Spin n =
  match n with
  | 0 -> 0
  | Succ m -> 1 + Spin m

type Counted (n : Nat) = Counted
";
    let main = "module App.Main exposing (..)

import App.Errors exposing (Missing, Timeout)
import App.Policy exposing (WithoutMissing, ElemOrSelf, Spin, Counted(..))
import App.Qual

// 🚀 astral prefix before computed error row
recovered : Unit ->{; WithoutMissing {; Missing, Timeout}} Unit
let recovered () = ()

generic : forall t. ElemOrSelf t -> ElemOrSelf (List Int) -> Int
let generic _ xs = xs

counted : Counted (Spin 40) -> Counted 40
let counted c = c
";
    let qual = "module App.Qual exposing (..)

import App.Errors
import App.Policy exposing (WithoutMissing)

qualified : Unit ->{; WithoutMissing {; App.Errors.Missing, App.Errors.Timeout}} Unit
let qualified () = ()
";
    let f = fixture_of(&[
        ("src/App/Errors.fl", errors),
        ("src/App/Policy.fl", policy),
        ("src/App/Qual.fl", qual),
        ("src/App/Main.fl", main),
    ]);
    let ide = f.ide();
    assert!(
        ide.analysis
            .diagnostics
            .iter()
            .all(|d| d.severity != Severity::Error),
        "{:?}",
        ide.analysis.diagnostics
    );

    let main_file = f.file("App.Main");
    let wm_start = u32::try_from(
        main.find("WithoutMissing {; Missing, Timeout}")
            .expect("WithoutMissing call"),
    )
    .expect("u32");
    let (wm_md, wm_range) = ide
        .hover(main_file, wm_start + 2)
        .expect("WithoutMissing hover");
    assert_eq!(
        wm_range,
        (
            wm_start,
            wm_start + u32::try_from("WithoutMissing".len()).expect("u32")
        )
    );
    assert!(
        wm_md.contains("type WithoutMissing : ErrorRow -> ErrorRow"),
        "{wm_md}"
    );
    assert!(
        wm_md.contains("type let WithoutMissing e = {; -Missing | e}"),
        "{wm_md}"
    );
    assert!(
        wm_md.contains("WithoutMissing {; Missing, Timeout} = {; Timeout}"),
        "{wm_md}"
    );
    assert!(
        !wm_md.contains("App.Errors.Timeout"),
        "expected unqualified in-scope Timeout spelling: {wm_md}"
    );
    assert!(
        wm_md.contains("Drops `Missing` from an expected-error row."),
        "{wm_md}"
    );
    assert!(wm_md.contains("from `App.Policy`"), "{wm_md}");

    // Qualified import preserves qualified error name spelling.
    let qual_file = f.file("App.Qual");
    let q_start = u32::try_from(
        qual.find("WithoutMissing {; App.Errors.Missing")
            .expect("qualified WithoutMissing"),
    )
    .expect("u32");
    let (q_md, _) = ide
        .hover(qual_file, q_start + 2)
        .expect("qualified WithoutMissing hover");
    assert!(
        q_md.contains(
            "WithoutMissing {; App.Errors.Missing, App.Errors.Timeout} = {; App.Errors.Timeout}"
        ),
        "{q_md}"
    );

    // Rigid scrutinee `t` reports signature + blocked scrutinee `t`.
    let blocked_start =
        u32::try_from(main.find("ElemOrSelf t").expect("ElemOrSelf t")).expect("u32");
    let (blocked_md, _) = ide
        .hover(main_file, blocked_start + 2)
        .expect("blocked ElemOrSelf hover");
    assert!(
        blocked_md.contains("type ElemOrSelf : Type -> Type")
            && blocked_md.contains("type let ElemOrSelf t =")
            && blocked_md.contains("ElemOrSelf t  -- blocked on `t`"),
        "{blocked_md}"
    );

    // Concrete scrutinee `List Int` reduces to `Int`.
    let concrete_start = u32::try_from(
        main.find("ElemOrSelf (List Int)")
            .expect("ElemOrSelf (List Int)"),
    )
    .expect("u32");
    let (concrete_md, _) = ide
        .hover(main_file, concrete_start + 2)
        .expect("concrete ElemOrSelf hover");
    assert!(
        concrete_md.contains("ElemOrSelf (List Int) = Int"),
        "{concrete_md}"
    );

    // Tight interactive budget reports reducer exhaustion unambiguously.
    let spin_start = u32::try_from(main.find("Spin 40").expect("Spin 40")).expect("u32");
    let (exhausted_md, _) = ide
        .hover_with_options(
            main_file,
            spin_start + 1,
            EvalBudget {
                steps: 10,
                depth: 50,
            },
            None,
        )
        .expect("not cancelled")
        .expect("exhausted hover");
    assert!(
        exhausted_md
            .contains("Spin 40  -- reduction stopped: exceeded interactive budget (10 steps"),
        "{exhausted_md}"
    );

    // Cancellation returns `Err(HoverCancelled)` and never renders a computed type.
    let cancelled_flag = AtomicBool::new(true);
    let cancelled_res = ide.hover_with_options(
        main_file,
        spin_start + 1,
        EvalBudget::INTERACTIVE,
        Some(&cancelled_flag),
    );
    assert_eq!(cancelled_res, Err(HoverCancelled));
}

#[test]
fn display_truncation_shortens_hover_output_without_truncating_compiler_equality() {
    let valid = "module App.Trunc exposing (..)

type RepeatOne : Nat -> List Nat
type let rec RepeatOne n =
  match n with
  | 0 -> []
  | Succ m -> Cons 1 (RepeatOne m)

type Tagged (xs : List Nat) = Tagged

same : Tagged (List.Append (RepeatOne 30) [7]) -> Tagged (List.Append (RepeatOne 30) [7])
let same x = x
";
    let f_ok = fixture_of(&[("src/App/Trunc.fl", valid)]);
    let ide = f_ok.ide();
    assert!(
        ide.analysis
            .diagnostics
            .iter()
            .all(|d| d.severity != Severity::Error),
        "{:?}",
        ide.analysis.diagnostics
    );
    let file = f_ok.file("App.Trunc");
    let call_start = u32::try_from(valid.find("RepeatOne 30").expect("RepeatOne 30")).expect("u32");
    let (md, _) = ide.hover(file, call_start + 2).expect("truncated hover");
    assert!(
        md.contains("RepeatOne 30 = [") && md.contains("… (display truncated)"),
        "{md}"
    );

    // Compiler equality must NOT truncate at 24 items: a mismatch at item 31 fails checking!
    let mismatch = valid.replace(
        "-> Tagged (List.Append (RepeatOne 30) [7])",
        "-> Tagged (List.Append (RepeatOne 30) [8])",
    );
    let f_bad = fixture_of(&[("src/App/Trunc.fl", &mismatch)]);
    assert!(
        f_bad
            .analysis
            .diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error),
        "expected full equality check beyond display cap to reject [7] vs [8]"
    );
}

#[test]
fn editing_private_helper_body_with_unchanged_public_kind_updates_hover() {
    let v1 = "module App.Edit exposing (Public, Tag(..), check)

type Helper : Nat -> Nat
type let Helper n = n + 1

type Public : Nat -> Nat
type let Public n = Helper n

type Tag (n : Nat) = Tag

check : Tag (Public 5) -> Tag (Public 5)
let check x = x
";
    let f1 = fixture_of(&[("src/App/Edit.fl", v1)]);
    let ide1 = f1.ide();
    let file1 = f1.file("App.Edit");
    let pos1 = u32::try_from(v1.find("Public 5").expect("Public 5")).expect("u32");
    let (md1, _) = ide1.hover(file1, pos1 + 1).expect("hover v1");
    assert!(md1.contains("Public 5 = 6"), "{md1}");

    // Edit ONLY the private helper's body (`n + 1` -> `n + 20`), keeping public kinds unchanged.
    let v2 = v1.replace("type let Helper n = n + 1", "type let Helper n = n + 20");
    let f2 = fixture_of(&[("src/App/Edit.fl", &v2)]);
    let ide2 = f2.ide();
    let file2 = f2.file("App.Edit");
    let pos2 = u32::try_from(v2.find("Public 5").expect("Public 5")).expect("u32");
    let (md2, _) = ide2.hover(file2, pos2 + 1).expect("hover v2");
    assert!(md2.contains("Public 5 = 25"), "{md2}");
}

#[path = "kind_hover_type_let_tests.rs"]
mod type_let;
