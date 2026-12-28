//! Outline, signature help, type definition, inlay hints, semantic tokens
//! and folding.

use super::tests::fixture_of;
use super::{TOKEN_TYPES, Target};
use crate::diagnostics::Diagnostic;

const SHAPES: &str = "module App.Shapes exposing (..)

type Shape = Circle Float | Rect Float Float | Empty
";

const MAIN: &str = "module App.Main exposing (add3, area, doubled)

import List
import App.Shapes exposing (..)

add3 : Float -> Float -> Float -> Float
let add3 a b c = a + b + c

area : Shape -> Float
let area shape =
  let base = add3 1 2 3
  match shape with
  | Circle r -> r * base
  | _ -> 0

doubled : List Float -> List Float
let doubled xs =
  xs
    |> List.map (fun x -> x * 2)
    |> List.map (fun x -> x + 1)
";

fn at(needle: &str) -> u32 {
    u32::try_from(MAIN.find(needle).expect("occurs")).expect("small")
}

#[test]
fn outline_nests_constructors_and_finds_symbols_by_letters() {
    let f = fixture_of(&[("src/App/Shapes.fl", SHAPES), ("src/App/Main.fl", MAIN)]);
    let ide = f.ide();
    let outline = ide.document_symbols(f.file("App.Shapes"));
    assert_eq!(outline.len(), 1, "{outline:?}");
    let names: Vec<&str> = outline[0]
        .children
        .iter()
        .map(|c| c.name.as_str())
        .collect();
    assert_eq!(names, ["Circle", "Rect", "Empty"]);
    let main: Vec<String> = ide
        .document_symbols(f.file("App.Main"))
        .into_iter()
        .map(|o| o.name)
        .collect();
    assert_eq!(main, ["add3", "area", "doubled"]);
    let found: Vec<String> = ide
        .workspace_symbols("crc")
        .into_iter()
        .map(|(_, o)| o.name)
        .collect();
    assert_eq!(found, ["Circle"]);
}

#[test]
fn signature_help_marks_the_argument_being_written() {
    let f = fixture_of(&[("src/App/Shapes.fl", SHAPES), ("src/App/Main.fl", MAIN)]);
    let help = f
        .ide()
        .signature_help(f.file("App.Main"), at("2 3") + 1)
        .expect("help");
    assert_eq!(help.label, "add3 : Float -> Float -> Float -> Float");
    assert_eq!(help.params.len(), 3);
    assert_eq!(help.active, 1);
    let (s, e) = help.params[1];
    assert_eq!(&help.label[s as usize..e as usize], "Float");
}

#[test]
fn signature_help_and_function_tokens_follow_captured_arrow_stages() {
    let text = "module App.Main exposing (..)

wrap : forall c. (Float -> Float)^c -> (Float -> Float)^c
let wrap f = f

apply : forall c. (Float -> Float)^c -> Float
let apply f = wrap f 2
";
    let f = fixture_of(&[("src/App/Main.fl", text)]);
    let ide = f.ide();
    assert!(
        ide.analysis.diagnostics.iter().all(Diagnostic::unnecessary),
        "{:?}",
        ide.analysis.diagnostics
    );
    let file = f.file("App.Main");
    let help = ide
        .signature_help(file, f.at("App.Main", "2", 0))
        .expect("captured result is another function stage");
    assert_eq!(help.params.len(), 2);
    assert_eq!(help.active, 1);
    let (start, end) = help.params[1];
    assert_eq!(&help.label[start as usize..end as usize], "Float");
    let call = f.at("App.Main", "wrap f 2", 0);
    assert_eq!(
        ide.semantic_tokens(file)
            .iter()
            .find(|token| token.0 == call)
            .map(|token| TOKEN_TYPES[token.2 as usize]),
        Some("function")
    );
}

#[test]
fn type_definition_and_inlay_hints_come_from_the_checker() {
    let f = fixture_of(&[("src/App/Shapes.fl", SHAPES), ("src/App/Main.fl", MAIN)]);
    let ide = f.ide();
    let main = f.file("App.Main");
    let location = ide
        .type_definition(main, at("shape with") + 1)
        .expect("type definition");
    assert_eq!(location.target, Target::File(f.file("App.Shapes")));
    let hints: Vec<String> = ide.inlay_hints(main).into_iter().map(|(_, l)| l).collect();
    assert_eq!(
        hints,
        [": Float", " : List Float", " : List Float"],
        "{hints:?}"
    );
}

#[test]
fn inlay_hints_show_what_has_no_signature_in_short_form() {
    let source = "module App.Hints exposing (..)\n\
                  class Named a =\n  name : a -> String\n\
                  instance Named Int =\n  let name _ = \"int\"\n\
                  outer : Int -> Int\n\
                  let outer n =\n  let double x = x * 2\n  double n\n";
    let f = fixture_of(&[("src/App/Hints.fl", source)]);
    let ide = f.ide();
    let hints: Vec<String> = (ide.inlay_hints(f.file("App.Hints")).into_iter())
        .map(|(_, l)| l)
        .collect();
    assert_eq!(hints, [": Int -> String", ": Int -> Int"], "{hints:?}");
}

#[test]
fn semantic_tokens_classify_names_and_folding_spans_blocks() {
    let f = fixture_of(&[("src/App/Shapes.fl", SHAPES), ("src/App/Main.fl", MAIN)]);
    let ide = f.ide();
    let main = f.file("App.Main");
    let tokens = ide.semantic_tokens(main);
    let kind_at = |offset: u32| {
        tokens
            .iter()
            .find(|t| t.0 == offset)
            .map(|t| TOKEN_TYPES[t.2 as usize])
    };
    assert_eq!(kind_at(at("add3 1")), Some("function"));
    assert_eq!(kind_at(at("List.map")), Some("namespace"));
    assert_eq!(kind_at(at("Circle r")), Some("enumMember"));
    assert_eq!(kind_at(at("Shape ->")), Some("type"));
    assert_eq!(kind_at(at("r * base") + 4), Some("variable"));
    let folds = ide.folding_ranges(main);
    let matched = at("match shape");
    assert!(folds.iter().any(|(s, _)| *s == matched), "{folds:?}");
}

#[test]
fn the_mode_of_a_foreign_binding_is_a_keyword() {
    let text = "module App.Main exposing (double, now)

double : Float -> Float
foreign pure double from \"./double.js\" \"double\"

now : Unit -> Float
foreign now from global \"Date.now\"
";
    let f = fixture_of(&[("src/App/Main.fl", text)]);
    let tokens = f.ide().semantic_tokens(f.file("App.Main"));
    let kind_at = |needle: &str| {
        let at = u32::try_from(text.find(needle).expect("occurs")).expect("small");
        tokens
            .iter()
            .find(|t| t.0 == at)
            .map(|t| TOKEN_TYPES[t.2 as usize])
    };
    assert_eq!(kind_at("pure"), Some("keyword"));
    assert_eq!(kind_at("now from"), Some("function"));
    assert_eq!(kind_at("global"), Some("keyword"));
    assert_eq!(kind_at("double from"), Some("function"));
}

#[test]
fn ui_is_a_head_and_view_parameters_keep_their_roles() {
    let text = "module App.Main exposing (badge)

import Ui exposing (Ui, plugin ui)

badge : String -> Ui
let badge render = ui { text render }
";
    let f = fixture_of(&[("src/App/Main.fl", text)]);
    let tokens = f.ide().semantic_tokens(f.file("App.Main"));
    let kind_at = |needle: &str| {
        let at = u32::try_from(text.find(needle).expect("occurs")).expect("small");
        tokens
            .iter()
            .find(|t| t.0 == at)
            .map(|t| TOKEN_TYPES[t.2 as usize])
    };
    assert_eq!(kind_at("ui {"), Some("macro"));
    assert_eq!(kind_at("render ="), Some("parameter"));
    assert_eq!(kind_at("render }"), Some("variable"));
}

#[test]
fn proof_is_a_keyword_there_only_and_a_proof_folds() {
    let text = "module App.Main exposing (proof)

let proof = 1

proof stays (x : Bool)
where equal x x =
  refl
";
    let f = fixture_of(&[("src/App/Main.fl", text)]);
    let ide = f.ide();
    let main = f.file("App.Main");
    let tokens = ide.semantic_tokens(main);
    let at = |needle: &str| u32::try_from(text.find(needle).expect("occurs")).expect("small");
    let kind_at = |offset: u32| {
        (tokens.iter())
            .find(|t| t.0 == offset)
            .map(|t| TOKEN_TYPES[t.2 as usize])
    };
    assert_eq!(kind_at(at("proof stays")), Some("keyword"));
    assert_ne!(kind_at(at("proof = 1")), Some("keyword"));
    let folds = ide.folding_ranges(main);
    assert!(
        folds.iter().any(|(s, _)| *s == at("proof stays")),
        "{folds:?}"
    );
}

#[test]
fn inlay_hints_show_what_each_function_of_a_left_pipe_gives() {
    let source = "module App.Hints exposing (..)\n\
                  import List\nleading : List Int -> String\n\
                  let leading xs =\n  show\n    <| List.length\n    <| List.filter (fun x -> x > 1)\n    <| xs\n\
                  trailing : List Int -> String\n\
                  let trailing xs =\n  show <|\n    List.length <|\n      xs\n\
                  short : List Int -> Int\n\
                  let short xs = List.length <| xs\n";
    let f = fixture_of(&[("src/App/Hints.fl", source)]);
    let ide = f.ide();
    let hints: Vec<(u32, String)> = ide.inlay_hints(f.file("App.Hints"));
    let shown: Vec<(&str, &str)> = (hints.iter())
        .map(|(at, label)| {
            let line = source[..*at as usize].rsplit('\n').next().expect("a line");
            (line.trim(), label.as_str())
        })
        .collect();
    assert_eq!(
        shown,
        [
            ("show", " : String"),
            ("<| List.length", " : Int"),
            ("<| List.filter (fun x -> x > 1)", " : List Int"),
            ("show <|", " : String"),
            ("List.length <|", " : Int"),
        ],
        "{hints:?}"
    );
}

#[test]
fn signature_help_reads_a_left_pipe_as_the_call() {
    let text = "module App.Main exposing (..)\n\
                add3 : Float -> Float -> Float -> Float\n\
                let add3 a b c = a + b + c\n\
                last : Float\n\
                let last = add3 1 2 <| 3\n\
                whole : Float -> Float -> Float\n\
                let whole = add3 <| 1\n";
    let f = fixture_of(&[("src/App/Main.fl", text)]);
    let ide = f.ide();
    let file = f.file("App.Main");
    let help = (ide.signature_help(file, f.at("App.Main", "3\n", 0))).expect("help");
    assert_eq!(help.label, "add3 : Float -> Float -> Float -> Float");
    assert_eq!(help.active, 2);
    let help = (ide.signature_help(file, f.at("App.Main", "1\n", 0))).expect("help");
    assert_eq!(help.active, 0);
}

#[test]
fn signature_help_hover_and_tokens_preserve_named_parameters() {
    let text = "module App.Main exposing (..)\n\
                contains : (needle : String) -> (haystack : String) -> Bool\n\
                let contains needle haystack = needle == haystack\n\
                render : Show a => (value : a) -> String\n\
                let render x = show x\n\
                check_it : Bool\n\
                let check_it = contains \"a\" \"b\"\n\
                shown : String\n\
                let shown = render 42\n";
    let f = fixture_of(&[("src/App/Main.fl", text)]);
    let ide = f.ide();
    let file = f.file("App.Main");

    let help = ide
        .signature_help(file, f.at("App.Main", "\"b\"", 0))
        .expect("named signature help");
    assert_eq!(
        help.label,
        "contains : (needle : String) -> (haystack : String) -> Bool"
    );
    assert_eq!(help.active, 1);
    assert_eq!(help.params.len(), 2);
    let (s0, e0) = help.params[0];
    let (s1, e1) = help.params[1];
    assert_eq!(&help.label[s0 as usize..e0 as usize], "(needle : String)");
    assert_eq!(&help.label[s1 as usize..e1 as usize], "(haystack : String)");

    let constrained = ide
        .signature_help(file, f.at("App.Main", "42", 0))
        .expect("constrained named signature help");
    assert_eq!(constrained.params.len(), 1);
    let (sc, ec) = constrained.params[0];
    assert_eq!(
        &constrained.label[sc as usize..ec as usize],
        "(value : Int)"
    );

    let call = f.at("App.Main", "contains \"a\"", 0);
    let hover = ide.hover(file, call).expect("hover on named-param call");
    assert!(
        hover
            .0
            .contains("(needle : String) -> (haystack : String) -> Bool"),
        "unexpected hover: {}",
        hover.0
    );

    let needle_at = f.at("App.Main", "needle :", 0);
    let haystack_at = f.at("App.Main", "haystack :", 0);
    let tokens = ide.semantic_tokens(file);
    assert_eq!(
        tokens
            .iter()
            .find(|t| t.0 == needle_at)
            .map(|t| TOKEN_TYPES[t.2 as usize]),
        Some("parameter")
    );
    assert_eq!(
        tokens
            .iter()
            .find(|t| t.0 == haystack_at)
            .map(|t| TOKEN_TYPES[t.2 as usize]),
        Some("parameter")
    );
}
