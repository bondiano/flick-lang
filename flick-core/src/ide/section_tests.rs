//! A placeholder in the editor: its hover shows its type, which parameter
//! of its owner it is and the `fun` the owner stands for; its references and
//! highlights are the uses of that parameter, a nested owner's aside; it
//! cannot be renamed, and it is a parameter among the semantic tokens.

use super::highlights::HighlightKind;
use super::tests::{Fixture, fixture_of};

const MAIN: &str = "module App.Main exposing (..)

type alias Box = { width : Int; height : Int }

later : Int -> Int -> Int
let later = (_2 - _1)

areas : List Box -> List Int
let areas boxes = List.map (_1.width * _1.height + List.length (List.map (_1 * 2) [1])) boxes
";

fn main() -> Fixture {
    fixture_of(&[("src/App/Main.fl", MAIN)])
}

#[test]
fn the_hover_of_a_placeholder_shows_its_parameter_and_the_function() {
    let f = main();
    let file = f.file("App.Main");
    let at = f.at("App.Main", "_2", 0);
    let (markdown, range) = f.ide().hover(file, at).expect("a hover");
    assert_eq!(range, (at, at + 2));
    assert!(markdown.contains("_2 : Int"), "{markdown}");
    assert!(markdown.contains("parameter 2 of 2"), "{markdown}");
    assert!(
        markdown.contains("(_2 - _1) : Int -> Int -> Int"),
        "{markdown}"
    );
    assert!(markdown.contains("// fun a b -> b - a"), "{markdown}");
}

#[test]
fn the_uses_of_a_placeholder_are_its_parameter_in_its_owner() {
    let f = main();
    let file = f.file("App.Main");
    let width = f.at("App.Main", "_1.width", 0);
    let height = f.at("App.Main", "_1.height", 0);
    let nested = f.at("App.Main", "_1 * 2", 0);
    let ide = f.ide();
    let uses = ide.placeholder_uses(file, width).expect("uses");
    assert_eq!(uses, [(width, width + 2), (height, height + 2)]);
    // the nested section's `_1` is its own parameter
    assert_eq!(
        ide.placeholder_uses(file, nested).expect("uses"),
        [(nested, nested + 2)]
    );
    let highlights = ide.document_highlights(file, height);
    assert_eq!(highlights.len(), 2, "{highlights:?}");
    assert!(highlights.iter().all(|h| h.kind == HighlightKind::Read));
}

#[test]
fn a_placeholder_is_not_renamed_and_is_a_parameter_token() {
    let f = main();
    let file = f.file("App.Main");
    let at = f.at("App.Main", "_1)", 0);
    let ide = f.ide();
    let refused = ide.renamable(file, at).expect_err("no rename");
    assert!(
        refused.contains("write its section as a function"),
        "{refused}"
    );
    let parameter = u32::try_from(
        (super::tokens::TOKEN_TYPES.iter())
            .position(|t| *t == "parameter")
            .expect("a parameter type"),
    )
    .expect("small");
    let tokens = ide.semantic_tokens(file);
    assert!(tokens.contains(&(at, at + 2, parameter)), "{tokens:?}");
}

const MORE: &str = "module App.Main exposing (..)

tenth : Float -> Float
let tenth = (10.0 /)

scaled : Int -> List Int -> List Int
let scaled k xs = List.map (_1 * k) xs

later : List (Int, Int) -> List Int
let later pairs = List.map (fun (a, b) -> a - b) pairs

pick : List Int -> List Int
let pick xs = List.map2 (_2 - _1) xs xs

doubled : List Int -> List Int
let doubled xs = List.map (fun x -> x * 2) xs
";

fn more() -> Fixture {
    fixture_of(&[("src/App/Main.fl", MORE)])
}

#[test]
fn the_operator_of_a_section_says_which_operand_it_gives() {
    let f = more();
    let file = f.file("App.Main");
    let at = f.at("App.Main", "/)", 0);
    let (markdown, range) = f.ide().hover(file, at).expect("a hover");
    assert_eq!(range, (at, at + 1));
    assert!(markdown.contains("(10.0 /) : Float -> Float"), "{markdown}");
    assert!(markdown.contains("// fun x -> 10.0 / x"), "{markdown}");
    assert!(markdown.contains("its left operand, `10.0`"), "{markdown}");
}

#[test]
fn a_placeholder_hover_names_what_the_section_captures() {
    let f = more();
    let at = f.at("App.Main", "_1 * k", 0);
    let (markdown, _) = f.ide().hover(f.file("App.Main"), at).expect("a hover");
    assert!(markdown.contains("captures k"), "{markdown}");
}

#[test]
fn a_shortened_function_shows_its_form_rule_and_costs() {
    let f = more();
    let at = f.at("App.Main", "fun x -> x * 2", 0);
    let (markdown, range) = f.ide().hover(f.file("App.Main"), at).expect("a hover");
    assert_eq!(range, (at, at + 3));
    assert!(markdown.contains("(* 2)"), "{markdown}");
    assert!(markdown.contains("8 → 4 tokens"), "{markdown}");
    assert!(markdown.contains("desugaring-equivalent"), "{markdown}");
    assert!(
        markdown.contains("canonical.operator-section"),
        "{markdown}"
    );
}

#[test]
fn a_numbered_section_passed_on_gets_its_type_and_its_operator_a_token() {
    let f = more();
    let file = f.file("App.Main");
    let ide = f.ide();
    let end = f.at("App.Main", "(_2 - _1)", 0) + 9;
    let hints = ide.inlay_hints(file);
    assert!(
        hints.contains(&(end, " : Int -> Int -> Int".to_owned())),
        "{hints:?}"
    );
    // a section that is a whole value has the let's hint, not its own
    let tenth = f.at("App.Main", "(10.0 /)", 0) + 8;
    assert!(!hints.iter().any(|(at, _)| *at == tenth), "{hints:?}");
    let operator = u32::try_from(
        (super::tokens::TOKEN_TYPES.iter())
            .position(|t| *t == "operator")
            .expect("an operator type"),
    )
    .expect("small");
    let slash = f.at("App.Main", "/)", 0);
    assert!(
        ide.semantic_tokens(file)
            .contains(&(slash, slash + 1, operator))
    );
}

#[test]
fn backslash_lambda_hover_covers_only_the_introducer() {
    let text = r"module App.Main exposing (..)

square : Int -> Int
let square = \x -> x * x
";
    let f = fixture_of(&[("src/App/Main.fl", text)]);
    let file = f.file("App.Main");
    let at = f.at("App.Main", r"\x", 0);
    let (markdown, range) = f.ide().hover(file, at).expect("a hover");
    assert_eq!(range, (at, at + 1));
    assert!(markdown.contains(r"\… -> … : Int -> Int"), "{markdown}");
}

#[test]
fn a_hover_names_the_instance_and_why_a_fun_stays_long() {
    let text = "module App.Main exposing (..)

type Color = Red | Green
  deriving Eq

same : List Color -> List Bool
let same xs = List.map (== Red) xs

pairs : List (Int, Int) -> List Int
let pairs ps = List.map (fun (a, b) -> a - b) ps
";
    let f = fixture_of(&[("src/App/Main.fl", text)]);
    let file = f.file("App.Main");
    let ide = f.ide();
    let op = f.at("App.Main", "== Red", 0);
    let (markdown, _) = ide.hover(file, op).expect("a hover");
    assert!(
        markdown.contains("uses the instance `Eq Color`"),
        "{markdown}"
    );
    let fun = f.at("App.Main", "fun (a, b)", 0);
    let (markdown, _) = ide.hover(file, fun).expect("a hover");
    assert!(markdown.contains("a parameter is a pattern"), "{markdown}");
}

#[test]
fn hover_explains_why_numbered_and_complex_funs_keep_named_parameters() {
    let text = "module App.Main exposing (..)

type alias Model = { a : Int; name : String }

swap : Int -> Int -> Int
let swap = fun a b -> b - a

update_a : Model -> Model
let update_a = fun m -> { ...m; a = 1 }

branch : Bool -> Int
let branch = fun b -> if b then 1 else 0

compound : Int -> Int
let compound = fun x -> x * 2 + 1
";
    let f = fixture_of(&[("src/App/Main.fl", text)]);
    let file = f.file("App.Main");
    let ide = f.ide();

    let (swap_md, _) = ide
        .hover(file, f.at("App.Main", "fun a b", 0))
        .expect("swap hover");
    assert!(
        swap_md.contains("numbered placeholders"),
        "expected numbered placeholder explanation, got: {swap_md}"
    );

    for needle in ["fun m ->", "fun b ->", "fun x ->"] {
        let (md, _) = ide.hover(file, f.at("App.Main", needle, 0)).expect(needle);
        assert!(
            md.contains("control flow, a record, or a compound expression"),
            "{needle}: {md}"
        );
    }
}
