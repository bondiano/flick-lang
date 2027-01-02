//! Completions while writing an import, including incomplete paths and lists.

use super::tests::fixture_of;
use super::{Completion, CompletionKind};

const PARSER: &str = "module App.Parser exposing (Token(..), Parser(..), parse)

type Token = Word | Digit
type Parser = Parser String

/// Read a token.
parse : String -> Token
let parse s = hidden s

hidden : String -> Token
let hidden s = Word
";

fn complete(import: &str) -> Vec<Completion> {
    let main =
        format!("module App.Main exposing (..)\n\nimport {import}\nimport List\n\nlet local = 1\n");
    let at = main.find('|').expect("cursor");
    let dotted = main[..at].ends_with('.');
    let offset = u32::try_from(at - usize::from(dotted)).expect("short source");
    // Load the other project files even when Main's import is incomplete.
    let f = fixture_of(&[
        ("src/App/Parser.fl", PARSER),
        (
            "src/App/Lexer.fl",
            "module App.Lexer exposing (lex)\nlet lex = 1\n",
        ),
        ("src/App/Main.fl", &main.replace('|', "")),
        (
            "src/Root.fl",
            "module Root exposing (..)\nimport App.Parser\nimport App.Lexer\nimport App.Main\n",
        ),
    ]);
    f.ide().complete(f.file("App.Main"), offset, dotted)
}

fn labels(import: &str) -> Vec<String> {
    let mut names: Vec<_> = complete(import).into_iter().map(|c| c.label).collect();
    names.sort();
    names
}

#[test]
fn module_paths_offer_only_the_missing_suffix() {
    for path in ["App.|", "App.|Pa"] {
        assert_eq!(labels(path), ["Lexer", "Parser"]);
    }
    for path in ["|", "|Ap"] {
        let items = complete(path);
        assert!(items.iter().all(|c| c.kind == CompletionKind::Module));
        assert!(items.iter().any(|c| c.label == "App.Parser"));
        assert!(!items.iter().any(|c| c.label == "App.Main"));
    }
    assert!(complete("Unknown.|").is_empty());
}

#[test]
fn exposing_offers_documented_names_without_call_arguments() {
    let items = complete("App.Parser exposing (|)");
    let parse = items.iter().find(|c| c.label == "parse").expect("parse");
    assert_eq!(parse.documentation.as_deref(), Some("Read a token."));
    assert!(parse.snippet.is_none() && parse.edits.is_empty());
    let mut names: Vec<_> = items.iter().map(|c| c.label.as_str()).collect();
    names.sort_unstable();
    assert_eq!(names, ["Digit", "Parser", "Token", "Word", "parse"]);
    assert!(
        items
            .iter()
            .any(|c| c.label == "Parser" && c.kind == CompletionKind::Type)
    );
}

#[test]
fn exposing_respects_the_current_entry_and_other_exposed_names() {
    for import in [
        "App.Parser as P exposing (Token(..), Parser, |parse)",
        "App.{Lexer, Parser exposing (Token(..), Parser, |)}",
        "App.Parser exposing (Token(..), Parser, |",
    ] {
        assert_eq!(labels(import), ["parse"], "{import}");
    }
    assert!(complete("App.Unknown exposing (|)").is_empty());
    assert!(complete("App.Main exposing (|)").is_empty());
    assert!(complete("App.Parser exposing (Token(|))").is_empty());
    assert!(complete("App.Parser exposing (.., |)").is_empty());
}
