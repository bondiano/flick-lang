//! `use p <- e` to an editor: `use` a keyword only there, its patterns
//! names of the rest of the block, as the parameters of `fun`.

use super::Target;
use super::tests::fixture_of;
use super::tokens::{FUNCTION, KEYWORD};

const SOURCE: &str = "module App.P exposing (greet)\n\nwith_name : (String -> String) -> String\nlet with_name f = f \"Ada\"\n\ngreet : Unit -> String\nlet greet () =\n  use name <- with_name\n  let use = 1\n  \"Hello, \" ++ name ++ show use\n";

fn at(needle: &str) -> u32 {
    u32::try_from(SOURCE.find(needle).expect("occurs")).expect("small")
}

#[test]
fn use_is_a_keyword_only_at_the_head_of_its_statement() {
    let f = fixture_of(&[("src/App/P.fl", SOURCE)]);
    let ide = f.ide();
    let file = f.file("App.P");
    assert!(
        ide.analysis.diagnostics.is_empty(),
        "{:?}",
        ide.analysis.diagnostics
    );
    let tokens = ide.semantic_tokens(file);
    let kind_at = |start: u32| tokens.iter().find(|t| t.0 == start).map(|t| t.2);
    assert_eq!(kind_at(at("use name")), Some(KEYWORD));
    assert_ne!(kind_at(at("use = 1")), Some(KEYWORD));
    assert_ne!(kind_at(at("with_name\n  let")), Some(KEYWORD));
    assert!(matches!(
        kind_at(at("with_name\n  let")),
        Some(FUNCTION) | None
    ));
}

#[test]
fn the_patterns_of_use_are_names_of_the_rest_of_its_block() {
    let f = fixture_of(&[("src/App/P.fl", SOURCE)]);
    let ide = f.ide();
    let file = f.file("App.P");
    let binder = at("name <-");
    let used = at("++ name") + 3;
    let (hover, _) = ide.hover(file, used).expect("hover on the use");
    assert!(hover.contains("name : String"), "{hover}");
    let (symbol, _) = ide.symbol_at(file, used).expect("a symbol");
    let definition = ide.definition(&symbol).expect("its binder");
    assert_eq!(definition.target, Target::File(file));
    assert_eq!(definition.start, binder);
    // the rest of the block sees the pattern, the value of `use` does not
    let m = ide.analysis.by_file(file).expect("the module");
    let names = |offset: u32| -> Vec<String> {
        super::locals::in_scope(&m.tree, offset, SOURCE)
            .into_iter()
            .map(|(name, _)| name)
            .collect()
    };
    assert!(
        names(used).contains(&"name".to_owned()),
        "{:?}",
        names(used)
    );
    assert!(!names(at("with_name\n  let")).contains(&"name".to_owned()));
    let completions = ide.complete(file, used + 2, false);
    assert!(
        completions.iter().any(|c| c.label == "name"),
        "{:?}",
        completions.iter().map(|c| &c.label).collect::<Vec<_>>()
    );
}
