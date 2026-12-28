//! A module of the project with the path of an official one: editors keep
//! the two apart and show the paths sources write.

use super::tests::fixture_of;
use super::{Symbol, Target};
use crate::diagnostics::Diagnostic;
#[cfg(feature = "native-project")]
use crate::diagnostics::apply_fixes;
use crate::types;

const DURATION: &str = "module Duration exposing (Duration(..), text)

type Duration = Mine String

/// The text of the project's duration.
text : Duration -> String
let text d = match d with
  | Mine s -> s
";

const MAIN: &str = "module App.Main exposing (own, official)

import Duration exposing (Duration(..))
import std.Duration as Time

own : String
let own = Duration.text (Mine \"a\")

official : Time.Duration
let official = Time.zero

let both = (Mine \"b\", Time.zero)
";

#[test]
fn editors_keep_modules_of_one_path_apart() {
    let f = fixture_of(&[("src/Duration.fl", DURATION), ("src/App/Main.fl", MAIN)]);
    let ide = f.ide();
    let found = &ide.analysis.diagnostics;
    assert!(found.iter().all(Diagnostic::unnecessary), "{found:?}");
    let main = f.file("App.Main");
    let at = |needle| f.at("App.Main", needle, 0);
    let module = |offset| ide.symbol_at(main, offset).map(|(symbol, _)| symbol);
    let own = Symbol::Module(types::own_id("Duration"));
    let official = Symbol::Module("Duration".into());
    assert_eq!(module(at("Duration exposing") + 1), Some(own.clone()));
    assert_eq!(module(at("Duration.text") + 1), Some(own.clone()));
    assert_eq!(module(at("Duration as") + 1), Some(official.clone()));
    assert_eq!(module(at("Time.zero") + 1), Some(official));

    let (markdown, _) = ide.hover(main, at("text (Mine") + 1).expect("hover");
    assert!(markdown.contains("the project's duration"), "{markdown}");
    let duration = f.file("Duration");
    let header = ide.symbol_at(duration, f.at("Duration", "Duration exposing", 0));
    assert_eq!(header.map(|(symbol, _)| symbol), Some(own));
    let zero = module(at("zero") + 1).expect("a value");
    let target = ide.definition(&zero).expect("its definition").target;
    assert_eq!(target, Target::Builtin("Duration".into()));

    let labels = |offset| -> Vec<String> {
        let items = ide.complete(main, offset, true).into_iter();
        items.map(|c| c.label).collect()
    };
    let (ours, theirs) = (labels(at(".text (Mine")), labels(at(".zero")));
    let has = |labels: &[String], name: &str| labels.iter().any(|l| l == name);
    assert!(has(&ours, "text") && !has(&ours, "zero"), "{ours:?}");
    assert!(has(&theirs, "zero") && !has(&theirs, "text"), "{theirs:?}");

    let mut shown: Vec<String> = (0..u32::try_from(MAIN.len()).expect("a short text"))
        .filter_map(|offset| Some(ide.hover(main, offset)?.0))
        .collect();
    shown.extend(ide.inlay_hints(main).into_iter().map(|(_, label)| label));
    assert!(!shown.iter().any(|s| s.contains("__")), "{shown:#?}");
}

/// The project's `zero` is a type away from the official one it wraps.
#[test]
fn a_hover_shows_the_official_value_inside_the_module_of_its_path() {
    let wrapper = "module Duration exposing (zero)

import std.Duration as Time

zero : String
let zero = if Time.zero == Time.zero then \"none\" else \"some\"
";
    let f = fixture_of(&[("src/Duration.fl", wrapper)]);
    let shown = |needle: &str, by| {
        let at = f.at("Duration", needle, 0) + by;
        (f.ide().hover(f.file("Duration"), at).expect("hover")).0
    };
    let (own, official) = (shown("zero : String", 0), shown("Time.zero ==", 5));
    assert!(own.contains("String"), "{own}");
    assert!(
        official.contains("Duration") && !official.contains("String"),
        "{official}"
    );
}

#[cfg(feature = "native-project")]
#[test]
fn moving_a_module_leaves_the_official_one_of_its_path() {
    let f = fixture_of(&[("src/Duration.fl", DURATION), ("src/App/Main.fl", MAIN)]);
    let main = f.file("App.Main");
    let ide = f.ide();
    let mut edits = (ide.module_rename_edits(&[("Duration", "Span")])).expect("a plain move");
    edits.retain(|e| e.span.file == main);
    let expected =
        (MAIN.replace("import Duration", "import Span")).replace("= Duration.text", "= Span.text");
    assert_eq!(apply_fixes(MAIN, vec![&edits]), expected);
}
