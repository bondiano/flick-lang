use crate::diagnostics::{Code, Diagnostic, codes};
use crate::source::SourceMap;

const STATE: &str = "module RecordExhaust exposing (..)\n\ntype State = Done Bool | Waiting\n\n";

#[test]
fn variant_inference_follows_construction_aliases_and_the_current_arm() {
    for body in [
        "let state = Done true\n  let alias = state\n  match alias with | Done b -> b",
        "let state = Done true\n  let Done b = state\n  b",
        "let Done b = Done true\n  b",
        "let Done _ as s = Done true\n  match s with | Done b -> b",
        "let t = Some true\n  let Some b = t\n  b",
        "match (Done true) with | Done b -> b",
        "match Waiting with | Waiting -> true",
        "match (match () with | () ->\n      let (_, _) = (1, 2)\n      Done true) with | Done b -> b",
        "let state =\n    let inner = Done true\n    ignore 1\n    inner\n  let Done b = state\n  b",
        "let state =\n    let (x, _) = (true, 2)\n    if x then Done x else Done false\n  match state with | Done b -> b",
        "let state =\n    let Some x = Some true else Done false\n    Done x\n  match state with | Done b -> b",
        "match (match Done true with | Done _ as whole -> whole) with | Done b -> b",
    ] {
        let out = check(&format!("{STATE}f : Bool\nlet f =\n  {body}\n"));
        assert!(out.is_empty(), "{body}: {out:?}");
    }
    for (input, body) in [
        ("Bool", "let state = if flag then Done true else Done false"),
        (
            "State",
            "let state = match flag with | Waiting -> Done true | Done b -> Done b",
        ),
    ] {
        let out = check(&format!(
            "{STATE}f : {input} -> Bool\nlet f flag =\n  {body}\n  match state with | Done b -> b\n"
        ));
        assert!(out.is_empty(), "{body}: {out:?}");
    }
    let out = check(&format!(
        "{STATE}f : State -> Bool\nlet f s =\n  let Done _ = s else false\n  match s with | Done x -> x\n"
    ));
    assert!(out.is_empty(), "{out:?}");
    let out = check(&format!(
        "{STATE}f : State -> Bool\nlet f s =\n  match s with\n  | Done _ as alias ->\n    let Done b = alias\n    match s with | Done x -> b && x\n  | Waiting -> false\n"
    ));
    assert!(out.is_empty(), "{out:?}");
}

#[test]
fn variant_inference_does_not_forget_payloads_guards_or_lexical_scope() {
    let head = format!("{STATE}f : State -> Bool\nlet f s =\n  ");
    for body in [
        "let t = if true then Done true else s\n  match t with | Done b -> b",
        "let t = Done true\n  let t = s\n  match t with | Done b -> b",
        "let mut t = Done true\n  t = s\n  match t with | Done b -> b",
        "let Done _ = s else (match s with | Done x -> x)\n  true",
        "let Done _ = (identity s) else false\n  match s with | Done x -> x",
        "match s with\n  | Done _ when false -> true\n  | _ -> match s with | Done b -> b",
        "match s with\n  | Done _ | Waiting -> match s with | Done b -> b",
        "match s with\n  | Done _ as x | Waiting as x -> match x with | Done b -> b",
        "let t = Done true\n  match t with | Done _ when false -> true",
        "let t = Done true\n  let Done true = t\n  true",
        "let t =\n    let x = Done true\n    let x = s\n    x\n  match t with | Done b -> b",
        "let t =\n    let mut x = Done true\n    x = s\n    x\n  match t with | Done b -> b",
        "let t =\n    let Some x = Some true else Waiting\n    Done x\n  match t with | Done b -> b",
        "let t =\n    let assert Some x = Some true\n    Done x\n  match t with | Done b -> b",
        "let t =\n    let (x, _) = (true, 1)\n    if x then Done x else s\n  match t with | Done b -> b",
    ] {
        let out = check(&format!("{head}{body}\n"));
        assert!(
            out.iter().any(|(c, _)| *c == codes::T009),
            "{body}: {out:?}"
        );
    }
    let out = check(&format!(
        "{STATE}f : Bool\nlet f =\n  let t = Done true\n  match t with | Done true -> true\n"
    ));
    assert_eq!(out.len(), 1, "{out:?}");
    assert!(
        out[0].1.contains("Done false") && !out[0].1.contains("Waiting"),
        "{out:?}"
    );
}

#[test]
fn variant_inference_fixes_add_only_missing_payloads() {
    for body in [
        "let Done true = t\n  true",
        "match t with | Done true -> true",
    ] {
        let source = format!("{STATE}f : Bool\nlet f =\n  let t = Done true\n  {body}\n");
        let d = missing_diagnostic(&source);
        let fix = &d.fixes[0].edits[0];
        assert!(fix.replacement.contains("Done false -> todo"), "{fix:?}");
        assert!(!fix.replacement.contains("Waiting"), "{fix:?}");
        let mut fixed = source.clone();
        fixed.replace_range(fix.span.range(), &fix.replacement);
        assert!(check(&fixed.replace("todo", "false")).is_empty(), "{fixed}");
    }
}

#[test]
fn variant_inference_reports_impossible_arms_without_skipping_typechecking() {
    let head =
        format!("{STATE}f : Bool\nlet f =\n  let t = Done true\n  match t with\n  | Waiting -> ");
    let out = check(&format!("{head}false\n  | Done b -> b\n"));
    assert_eq!(out.len(), 1, "{out:?}");
    assert_eq!(out[0].0, codes::T010);
    let out = check(&format!("{head}\"wrong\"\n  | Done b -> b\n"));
    assert!(out.iter().any(|(c, _)| *c == codes::T003), "{out:?}");
}

fn check(source: &str) -> Vec<(Code, String)> {
    let mut sources = SourceMap::default();
    let file = sources.add("RecordExhaust.fl", source);
    crate::check(&sources, file)
        .into_iter()
        .map(|d| (d.code, d.message))
        .collect()
}

#[test]
fn missing_match_subject_reports_a_syntax_error() {
    let source = "module App exposing (..)\nvalue : Int\nlet value = match ...value;\n";
    let mut sources = SourceMap::default();
    let file = sources.add("App.fl", source);
    let diagnostics = crate::check(&sources, file);
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == codes::S007),
        "{diagnostics:?}"
    );
    for span in diagnostics.iter().filter_map(|diagnostic| diagnostic.span) {
        assert!(span.end as usize <= source.len());
    }
}

#[test]
fn record_with_closed_error_row_reports_missing_variant() {
    let source = "\
module RecordExhaust exposing (..)

type error Gone = Gone
type error Busy = Busy

describe : { cause : Errors {Gone, Busy} } -> Int
let describe r =
  match r with
  | { cause = Gone } -> 1
";
    let diags = check(source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].0, codes::T009);
    assert!(diags[0].1.contains("`{ cause = Busy }`"), "{diags:?}");
}

#[test]
fn record_with_closed_error_row_accepts_total_match() {
    let source = "\
module RecordExhaust exposing (..)

type error Gone = Gone
type error Busy = Busy

describe : { cause : Errors {Gone, Busy} } -> Int
let describe r =
  match r with
  | { cause = Gone } -> 1
  | { cause = Busy } -> 2
";
    assert_eq!(check(source), Vec::new());
}

#[test]
fn record_with_indexed_gadt_accepts_total_match() {
    let source = "\
module RecordExhaust exposing (..)

type Tag a =
  | IsNat : Tag Int
  | IsBool : Tag Bool

read_nat : { payload : Tag Int } -> Int
let read_nat r =
  match r with
  | { payload = IsNat } -> 1

read_nat_open : { payload : Tag Int | rest } -> Int
let read_nat_open r =
  match r with
  | { payload = IsNat } -> 1

type alias Boxed a = { payload : a }

read_nat_alias : Boxed (Tag Int) -> Int
let read_nat_alias r =
  match r with
  | { payload = IsNat } -> 1
";
    assert_eq!(check(source), Vec::new());
}

#[test]
fn nested_record_with_closed_error_row_reports_missing_variant() {
    let source = "\
module RecordExhaust exposing (..)

type error Gone = Gone
type error Busy = Busy

type alias Inner = { cause : Errors {Gone, Busy} }

describe : { outer : Inner } -> Int
let describe r =
  match r with
  | { outer = { cause = Gone } } -> 1
";
    let diags = check(source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].0, codes::T009);
    assert!(
        diags[0].1.contains("`{ outer = { cause = Busy } }`"),
        "{diags:?}"
    );
}

#[test]
fn record_with_correlated_gadt_fields_tracks_shared_index() {
    let total = "\
module RecordExhaust exposing (..)

type Tag a =
  | IsNat : Tag Int
  | IsBool : Tag Bool

agree : { x : Tag a; y : Tag a } -> Bool
let agree r =
  match r with
  | { x = IsNat; y = IsNat } -> true
  | { x = IsBool; y = IsBool } -> false
";
    assert_eq!(check(total), Vec::new());

    let unreachable = "\
module RecordExhaust exposing (..)

type Tag a =
  | IsNat : Tag Int
  | IsBool : Tag Bool

agree : { x : Tag a; y : Tag a } -> Bool
let agree r =
  match r with
  | { x = IsNat; y = IsNat } -> true
  | { x = IsBool; y = IsBool } -> false
  | { x = IsNat; y = IsBool } -> false
";
    let diags = check(unreachable);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].0, codes::T010);
}

#[test]
fn let_pattern_on_record_with_closed_error_row_is_refutable() {
    let source = "\
module RecordExhaust exposing (..)

type error Gone = Gone
type error Busy = Busy

only_gone : { cause : Errors {Gone, Busy} } -> Int
let only_gone r =
  let { cause = Gone } = r
  1
";
    let diags = check(source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].0, codes::T009);
    assert!(diags[0].1.contains("`{ cause = Busy }`"), "{diags:?}");
}

#[test]
fn constructor_rows_keep_partial_payloads_and_ignore_guarded_coverage() {
    let source = "\
module RecordExhaust exposing (..)

type Choice = A Bool | B

pick : Choice -> Int
let pick value =
  match value with
  | _ when false -> 0
  | A true -> 1
  | B -> 2
  | A false -> 3
";
    assert_eq!(check(source), Vec::new());
}

#[test]
fn constructor_rows_report_redundancy_after_an_or_pattern() {
    let source = "\
module RecordExhaust exposing (..)

type Choice = A Bool | B Bool | C

pick : Choice -> Int
let pick value =
  match value with
  | A true -> 0
  | A _ | B _ -> 1
  | C -> 2
  | B false -> 3
";
    let diags = check(source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].0, codes::T010);
    assert_eq!(
        diags[0].1,
        "this arm is never reached: the arms above match every value it matches"
    );
}

#[test]
fn missing_constructor_fix_keeps_declaration_order() {
    let source = "\
module RecordExhaust exposing (..)

type Choice = Z Int | A Int | M Int

pick : Choice -> Int
let pick value =
  match value with
  | A n -> n
";
    let mut sources = SourceMap::default();
    let file = sources.add("RecordExhaust.fl", source);
    let diags = crate::check(&sources, file);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].code, codes::T009);
    assert_eq!(
        diags[0].message,
        "`match` does not cover every value: `Z _` and `M _` are not matched"
    );
    let [fix] = diags[0].fixes.as_slice() else {
        panic!("one missing-constructor fix: {diags:?}");
    };
    let [edit] = fix.edits.as_slice() else {
        panic!("one missing-constructor edit: {fix:?}");
    };
    assert_eq!(edit.replacement, "\n  | Z _ -> todo\n  | M _ -> todo");
    let end = u32::try_from(source.trim_end().len()).expect("small fixture");
    assert_eq!((edit.span.start, edit.span.end), (end, end));
}

#[test]
fn named_constructor_fields_keep_gadt_correlations() {
    let source = "\
module RecordExhaust exposing (..)

type Tag a =
  | IsNat : Tag Int
  | IsBool : Tag Bool

type Pair a = Pair (Tag a) (Tag a)

agree : Pair a -> Bool
let agree pair =
  match pair with
  | Pair IsNat IsNat -> true
  | Pair IsBool IsBool -> false
";
    assert_eq!(check(source), Vec::new());
}

fn missing_diagnostic(source: &str) -> Diagnostic {
    let mut sources = SourceMap::default();
    let file = sources.add("RecordExhaust.fl", source);
    let diagnostics = crate::check(&sources, file);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    let diagnostic = diagnostics.into_iter().next().expect("one diagnostic");
    assert_eq!(diagnostic.code, codes::T009, "{diagnostic:?}");
    diagnostic
}

#[test]
fn missing_arms_cover_large_variants_and_partial_payloads_in_one_edit() {
    let source = "\
module RecordExhaust exposing (..)

type Choice = Z Bool | A | B | C | D | E | F | G | H | I | J Int | K

pick : Choice -> Int
let pick value =
  match value with
  | A | B -> 0
  | Z true -> 1
  | C when false -> 2
";
    let diagnostic = missing_diagnostic(source);
    assert!(
        diagnostic.message.contains("`I` and `J _`"),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic.message.ends_with("2 more patterns are missing"),
        "{diagnostic:?}"
    );
    let edit = &diagnostic.fixes[0].edits[0];
    let expected = ["C", "D", "E", "F", "G", "H", "I", "J _", "K", "Z false"];
    assert_eq!(
        edit.replacement,
        format!("\n  | {} -> todo", expected.join(" -> todo\n  | "))
    );
    let mut fixed = source.to_owned();
    fixed.replace_range(edit.span.range(), &edit.replacement);
    let after = check(&fixed);
    // The full match now crosses the complexity threshold as well.
    let mut codes: Vec<_> = after.iter().map(|(code, _)| *code).collect();
    codes.sort_unstable();
    let mut expected_codes = vec![codes::T022; expected.len()];
    expected_codes.push(codes::T038);
    assert_eq!(codes, expected_codes, "{after:?}");
}

#[test]
fn bounded_list_witnesses_are_not_advertised_as_a_complete_fix() {
    let source = "\
module RecordExhaust exposing (..)

pick : List Int -> Int
let pick xs =
  match xs with
  | [_, _, _, _, _, _, _, _, _, _] -> 0
";
    let diagnostic = missing_diagnostic(source);
    assert!(
        diagnostic
            .message
            .ends_with("Other patterns are also missing"),
        "{diagnostic:?}"
    );
    let fix = &diagnostic.fixes[0];
    assert_eq!(fix.message, "add the first 8 missing arms");
    assert_eq!(fix.edits[0].replacement.matches("-> todo").count(), 8);
}

#[test]
fn redundant_arm_points_only_to_a_sufficient_unguarded_pattern() {
    let prefix =
        "module RecordExhaust exposing (..)\n\npick : Bool -> Int\nlet pick b =\n  match b with\n";
    for (arms, covering) in [
        (
            "  | _ when b -> 0\n  | _ -> 1\n  | true -> 2\n",
            Some("_ -> 1"),
        ),
        ("  | true -> 0\n  | false -> 1\n  | _ -> 2\n", None),
        (
            "  | true -> 0\n  | false -> 1\n  | true -> 2\n",
            Some("true -> 0"),
        ),
    ] {
        let text = format!("{prefix}{arms}");
        let mut sources = SourceMap::default();
        let file = sources.add("RecordExhaust.fl", text.as_str());
        let diagnostics = crate::check(&sources, file);
        let warning = diagnostics
            .iter()
            .find(|d| d.code == codes::T010)
            .expect("dead arm");
        let expected = covering.map(|needle| {
            let start = text.find(needle).expect("covering pattern");
            start..start + needle.find(' ').expect("pattern delimiter")
        });
        assert_eq!(
            warning
                .related
                .iter()
                .map(|r| r.span.range())
                .collect::<Vec<_>>(),
            expected.into_iter().collect::<Vec<_>>(),
            "{warning:?}"
        );
    }
}

#[test]
fn list_fix_covers_every_longer_length_without_changing_the_example() {
    let source = "\
module RecordExhaust exposing (..)

pick : List Int -> Int
let pick xs =
  match xs with
  | [] -> 0
";
    let diagnostic = missing_diagnostic(source);
    assert!(diagnostic.message.contains("`[_]` is not matched"));
    let edit = &diagnostic.fixes[0].edits[0];
    assert_eq!(edit.replacement, "\n  | [_, ..._] -> todo");
    let mut fixed = source.to_owned();
    fixed.replace_range(edit.span.range(), &edit.replacement);
    assert!(matches!(check(&fixed).as_slice(), [(codes::T022, _)]));
}

#[test]
fn guarded_arms_do_not_hide_missing_reachable_gadt_constructors() {
    let source = "\
module RecordExhaust exposing (..)

type Tag a =
  | IsNat : Tag Int
  | IsBool : Tag Bool
  | AlsoNat Int : Tag Int

pick : Tag Int -> Int
let pick tag =
  match tag with
  | IsNat | AlsoNat _ when false -> 0
";
    let diagnostic = missing_diagnostic(source);
    let edit = &diagnostic.fixes[0].edits[0];
    assert_eq!(
        edit.replacement,
        "\n  | IsNat -> todo\n  | AlsoNat _ -> todo"
    );
}
