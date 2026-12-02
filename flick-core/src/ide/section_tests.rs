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
