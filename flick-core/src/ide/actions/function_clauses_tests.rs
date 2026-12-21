use super::super::tests::Fixture;
use super::Action;
use super::tests::{applied, main};
use crate::diagnostics::Severity;

const TITLE: &str = "Convert match to function clauses";

fn action(f: &Fixture, at: u32) -> Option<Action> {
    f.ide()
        .actions_with_analysis(f.file("App.Main"), at, at, &mut |candidate| {
            let (checked, _) = main(candidate);
            Some((checked.sources, checked.analysis.diagnostics))
        })
        .into_iter()
        .find(|action| action.title == TITLE)
}

fn rewrite(source: &str, at: &str) -> String {
    let source = format!("module App.Main exposing (..)\n\n{source}\n");
    let (fixture, _) = main(&source);
    let at = fixture.at("App.Main", at, 0);
    let selected = action(&fixture, at).unwrap_or_else(|| {
        panic!(
            "missing action for {source}: {:?}",
            fixture.ide().analysis.diagnostics
        )
    });
    assert_eq!(selected.kind, "refactor.rewrite");
    let result = applied(&source, &selected);
    let (checked, _) = main(&result);
    let errors: Vec<_> = checked
        .ide()
        .analysis
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errors.is_empty(), "{result}\n{errors:?}");
    result
}

#[test]
fn rewrites_the_whole_recursive_definition_from_its_name_or_match() {
    let source = "count : List Int -> Int\nlet rec count xs =\n  match xs with\n  | [] -> 0\n  | [_, ...rest] -> 1 + count rest";
    for at in ["count xs", "match xs"] {
        let result = rewrite(source, at);
        assert!(
            result.contains("let rec count = fun\n  | [] -> 0\n  | [_, ...rest] -> 1 + count rest"),
            "{result}"
        );
    }
}

#[test]
fn arguments_stay_in_call_order_and_a_tuple_argument_stays_one_column() {
    let source = "pick : Int -> Option Int -> Int\nlet pick n value =\n  match ((value), n) with\n  | (Some x, 0) when x > 0 -> x\n  | _ -> n";
    let out = rewrite(source, "match");
    assert!(
        out.contains("| 0, Some x when x > 0 -> x\n  | n, _ -> n"),
        "{out}"
    );
    let out = rewrite(
        "pick : (Int, Int) -> Int\nlet pick pair = match pair with | (x, y) -> x + y",
        "match",
    );
    assert!(out.contains("fun | (x, y) -> x + y"), "{out}");
}

#[test]
fn matches_inside_tuple_and_record_parameters_keep_the_other_bindings() {
    let out = rewrite(
        "pick : (Option Int, Int) -> Int\nlet pick (input, rest) = match input with | Some x -> x + rest | None -> rest",
        "match",
    );
    assert!(
        out.contains("| (Some x, rest) -> x + rest | (None, rest) -> rest"),
        "{out}"
    );
    let out = rewrite(
        "pick : { input : Option Int } -> Int\nlet pick { input } = match input with | Some x -> x | None -> 0",
        "match",
    );
    assert!(
        out.contains("| { input = Some x } -> x | { input = None } -> 0"),
        "{out}"
    );
}

#[test]
fn callbacks_preserve_guards_closures_shadowing_and_parentheses() {
    let out = rewrite(
        "pick : Int -> Option Int -> Int\nlet pick = (fun outer input -> (match input with | Some outer when outer > 0 -> outer | _ -> outer))",
        "fun outer",
    );
    assert!(
        out.contains("| _, Some outer when outer > 0 -> outer | outer, _ -> outer"),
        "{out}"
    );
    let out = rewrite(
        "later : Option Int -> (Unit -> Option Int)\nlet later opt = match opt with | _ -> fun () -> opt",
        "match",
    );
    assert!(out.contains("fun | opt -> fun () -> opt"), "{out}");
}

#[test]
fn preserves_comments_before_and_inside_rows_and_nested_match_layout() {
    let source = "pick : Option (Option Int) -> Int\nlet pick input =\n  // keep before\n  match input /* why */ with\n  | Some inner ->\n    match inner with\n    | Some n -> n // keep this\n    | None -> 0\n  | None -> 1";
    let out = rewrite(source, "pick input");
    for comment in ["// keep before", "/* why */", "// keep this"] {
        assert_eq!(out.matches(comment).count(), 1, "{out}");
    }
    assert!(
        out.contains(
            "    match inner with\n    | Some n -> n // keep this\n    | None -> 0\n  | None -> 1"
        ),
        "{out}"
    );
}

fn unavailable(source: &str, at: &str) {
    let (f, _) = main(&format!("module App.Main exposing (..)\n\n{source}\n"));
    let errors: Vec<_> = f
        .ide()
        .analysis
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errors.is_empty(), "{source}\n{errors:?}");
    let at = f.at("App.Main", at, 0);
    assert!(action(&f, at).is_none(), "{source}");
}

#[test]
fn computed_scrutinees_other_statements_and_correlated_alternatives_stay_intact() {
    unavailable(
        "f : Int -> Int\nlet f x = match x + 1 with | 0 -> 1 | _ -> x",
        "match",
    );
    unavailable(
        "f : Int -> Int\nlet f x =\n  let value = x + 1\n  match x with | 0 -> value | _ -> x",
        "match",
    );
    unavailable(
        "f : Bool -> Bool -> Bool\nlet f x y = match (x, y) with | (true, false) | (false, true) -> true | _ -> false",
        "match",
    );
    unavailable(
        "f : Option Int -> Option Int\nlet f x = match x with | Some _ -> x | None -> None",
        "match",
    );
    unavailable(
        "f : Bool -> Bool\nlet f x = match (x, x) with | (true, true) -> true | _ -> false",
        "match",
    );
}

#[test]
fn an_effectful_match_guard_cannot_become_a_clause_guard() {
    unavailable(
        "import Host\nimport Platform\n\ngate : Int ->{Host.Console} Bool\nlet gate n =\n  Platform.stdout_line (show n)\n  true\n\nf : Option Int ->{Host.Console} Int\nlet f x = match x with | Some n when gate n -> n | _ -> 0",
        "match",
    );
}

#[test]
fn sections_convert_only_their_own_holes() {
    let source = "pick : Option Int -> Int\nlet pick = (match _ with | Some n -> n | None -> 0)";
    assert!(rewrite(source, "match _").contains("(fun | Some n -> n | None -> 0)"));
    let source = "pick : Int -> Option Int -> Int\nlet pick = (match _2 with | Some n -> n + _1 | None -> _1)";
    let out = rewrite(source, "match _2");
    assert!(!out.contains("_1") && !out.contains("_2"), "{out}");
    let out = rewrite(
        "pick : Option Int -> (Int -> Int)\nlet pick = (match _ with | Some n -> (if _ > 0 then n else 0) | None -> (if _ > 0 then 1 else 0))",
        "match _",
    );
    assert!(
        out.contains("fun | Some n -> (if _ > 0 then n else 0) | None -> (if _ > 0 then 1 else 0)"),
        "{out}"
    );
    unavailable(
        "f : Int -> Int\nlet f = (match _ + 1 with | 0 -> 1 | other -> other)",
        "match",
    );
}

#[test]
fn an_earlier_destructuring_stage_keeps_its_original_capture() {
    let source = "pick : (Int, Int) -> Option Int -> Int\nlet pick (left, _) input = match input with | Some n -> n + left | None -> left";
    assert!(
        rewrite(source, "match")
            .contains("let pick (left, _) = fun | Some n -> n + left | None -> left")
    );
}

#[test]
fn preserves_an_existing_missing_case_and_an_unrelated_error() {
    let source = "module App.Main exposing (..)\n\nbad : Int\nlet bad = true\n\npick : Option Int -> Int\nlet pick x = match x with | Some n -> n\n";
    let (f, _) = main(source);
    let at = f.at("App.Main", "match", 0);
    let a = action(&f, at).expect("keeps the existing diagnostics");
    let (after, _) = main(&applied(source, &a));
    let codes = |f: &super::super::tests::Fixture| {
        let mut codes: Vec<_> = f
            .ide()
            .analysis
            .diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .map(|d| d.code.to_string())
            .collect();
        codes.sort();
        codes
    };
    assert_eq!(codes(&f), ["FLICK-T003", "FLICK-T009"]);
    assert_eq!(codes(&after), codes(&f));
}

#[test]
fn contracts_keep_their_named_parameter_scope() {
    unavailable(
        "f : Int -> Int\nlet f x where require (x >= 0) = match x with | 0 -> 1 | _ -> 2",
        "match",
    );
}

#[test]
fn generated_declarations_elsewhere_in_the_module_do_not_block_the_action() {
    let source = "import Codec\n\ntype alias Data = { label : String }\n  deriving Schema\n\nlet codec = Codec.json Data.schema\n\npick : Option Int -> Int\nlet pick x = match x with | Some n -> n | None -> 0";
    assert!(rewrite(source, "match").contains("let pick = fun | Some n -> n | None -> 0"));
}

#[test]
fn a_local_function_retains_its_name_and_outer_bindings() {
    let source = "run : Int -> Int\nlet run outer =\n  let pick x = match x with | Some n -> outer + n | None -> outer\n  pick None";
    assert!(
        rewrite(source, "pick x")
            .contains("  let pick = fun | Some n -> outer + n | None -> outer")
    );
}

#[test]
fn an_unused_earlier_argument_stays_out_of_the_partial_application() {
    let source = "pick : a -> Option Int -> Int\nlet pick unused input = match input with | Some n -> n | None -> 0";
    assert!(rewrite(source, "match").contains("let pick unused = fun | Some n -> n | None -> 0"));
}

#[test]
fn an_unfinished_arm_is_left_for_the_author() {
    let source =
        "module App.Main exposing (..)\n\nlet f x = match x with | Some n -> n | None ->\n";
    let (f, _) = main(source);
    let at = f.at("App.Main", "match", 0);
    assert!(action(&f, at).is_none());
}

#[test]
fn a_higher_rank_callback_keeps_its_own_parameter_stage() {
    let source = "type Wrapped (m : Type -> Type) a =
  | Value a
  | Call (m b) (b -> Wrapped m a) : Wrapped m a

map_wrap :
  forall c d m n a.
  (forall v x. (m x)^v -> (n x)^(c + v))^c -> (Wrapped m a)^d -> (Wrapped n a)^(c + d)
let rec map_wrap transform step =
  match step with
  | Value x -> Value x
  | Call action next -> Call (transform action) (fun x -> map_wrap transform (next x))";
    assert!(rewrite(source, "match step").contains("let rec map_wrap transform = fun"));
}

#[test]
fn the_expanded_guard_must_be_pure_at_its_own_stage() {
    let source = r#"import Host
import Platform
import Ui exposing (plugin ui)

log : Int ->{Host.Console} String
let log n =
  Platform.stdout_line (show n)
  "seen"

accept : a -> Bool
let accept _ = true

pick : Option Int ->{Host.Console} Int
let pick opt =
  match opt with
  | Some n when accept (ui { text (log n) }) -> 1
  | _ -> 0"#;
    unavailable(source, "match opt");
    let pure = source.replace("text (log n)", "text (show n)");
    assert!(rewrite(&pure, "match opt").contains("Some n when accept (ui { text (show n) })"));
    let deferred = source.replace("ui { text (log n) }", "fun () -> ui { text (log n) }");
    assert!(rewrite(&deferred, "match opt").contains("Some n when accept (fun () -> ui"));
    let effectful_body = pure.replace("-> 1", "->\n    Platform.stdout_line (log n)\n    1");
    assert!(rewrite(&effectful_body, "match opt").contains("Platform.stdout_line (log n)"));
}

#[test]
fn a_higher_rank_callback_in_a_plugin_body_keeps_its_prefix() {
    let source = r#"import Ui exposing (plugin ui)

sink : a -> Int
let sink _ = 5

pick : (forall a. a -> a) -> Option Int -> Int
let pick transform opt =
  match opt with
  | Some n -> sink (ui { text (if transform true then show (transform n) else "unused") })
  | None -> 0"#;
    assert!(rewrite(source, "match opt").contains("let pick transform = fun"));
}

#[test]
fn a_higher_rank_callback_using_a_generated_schema_keeps_its_prefix() {
    let source = "type alias Data = { label : String }
  deriving Schema

sink : a -> Int
let sink _ = 5

pick : (forall a. a -> a) -> Option Int -> Int
let pick transform opt =
  match opt with
  | Some n -> if transform true then sink (transform Data.schema) else n
  | None -> 0";
    assert!(rewrite(source, "match opt").contains("let pick transform = fun"));
}

#[test]
fn a_section_in_a_plugin_hole_must_satisfy_its_expected_higher_rank_type() {
    let source = "import Host
import Std.Base exposing (identity)
import Ui exposing (plugin ui)

apply : ((forall a. a -> a) -> Option Int -> Int) -> Int
let apply f = f identity (Some 8)

main : Unit ->{Host.Console} Unit
let main () =
  let _view = ui { text (show (apply (match _2 with | Some n -> if _1 true then _1 n else 1 | None -> 0))) }
  ()";
    unavailable(source, "match _2");
}

#[test]
fn the_hostless_entry_accepts_plain_functions_and_withholds_opaque_modules() {
    let pick = "pick : Option Int -> Int\nlet pick x = match x with | Some n -> n | None -> 0";
    for (extra, expected) in [
        ("", true),
        (
            "type alias Data = { label : String }\n  deriving Schema\n\n",
            false,
        ),
    ] {
        let source = format!("module App.Main exposing (..)\n\n{extra}{pick}\n");
        let (f, _) = main(&source);
        let at = f.at("App.Main", "match", 0);
        let found = super::tests::action(&f, at, at, TITLE).is_some();
        assert_eq!(found, expected, "{source}");
    }
}

#[test]
fn candidate_diagnostics_use_paths_across_independent_source_maps() {
    use crate::diagnostics::{Diagnostic, codes};
    use crate::source::{SourceMap, Span};
    let (mut f, _) = main(
        "module App.Main exposing (..)\n\npick : Option Int -> Int\nlet pick x = match x with | Some n -> n\n",
    );
    let file = f.file("App.Main");
    let path = f.sources.get(file).path.clone();
    let other = f.sources.add("Other.fl", "some error");
    f.analysis.diagnostics.push(Diagnostic::error(
        codes::T003,
        "existing",
        Span::new(other, 2, 4),
    ));
    let at = f.at("App.Main", "match", 0);
    for (message, missing_in_target, expected) in [
        ("existing", true, true),
        ("new in other module", true, false),
        ("existing", false, false),
    ] {
        let actions = f
            .ide()
            .actions_with_analysis(file, at, at, &mut |candidate| {
                let mut sources = SourceMap::default();
                let target = sources.add(&path, candidate);
                let dep = sources.add("Other.fl", "some error");
                assert_ne!(target, file);
                assert_ne!(dep, other);
                let keyword = super::to_u32(candidate.find("fun |").expect("candidate"));
                let missing = Diagnostic::error(
                    codes::T009,
                    "missing case",
                    Span::new(
                        if missing_in_target { target } else { dep },
                        keyword,
                        keyword + 3,
                    ),
                );
                let other = Diagnostic::error(codes::T003, message, Span::new(dep, 2, 4));
                Some((sources, vec![missing, other]))
            });
        assert_eq!(actions.iter().any(|a| a.title == TITLE), expected);
    }
}
