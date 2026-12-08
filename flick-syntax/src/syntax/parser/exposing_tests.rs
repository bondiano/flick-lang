//! The items of an `exposing` list.

use super::*;
use crate::source::SourceMap;

fn parse_str(src: &str) -> Parse {
    let mut map = SourceMap::default();
    let file = map.add("t.fl", src);
    parse(src, file)
}

#[test]
fn an_export_list_names_a_definition_that_spells_a_keyword() {
    let parsed = parse_str("module M exposing (none, with)");
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let header = parsed.tree.nodes().next().expect("a header");
    let exposing = header
        .nodes()
        .find(|n| n.kind == K::Exposing)
        .expect("a list");
    let items: Vec<_> = exposing
        .nodes()
        .flat_map(Node::tokens)
        .map(|t| t.kind)
        .collect();
    assert_eq!(items, [K::Ident, K::Ident]);
    // a keyword that goes on is not taken for a name
    let wrong = parse_str("module M exposing (a, let x = 1");
    let found: Vec<_> = wrong.diagnostics.iter().map(|d| d.code).collect();
    assert_eq!(found, [codes::S007]);
}

#[test]
fn a_module_header_exposes_an_imported_module() {
    let parsed = parse_str("module M exposing (identity, module List, module App.Users)");
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let header = parsed.tree.nodes().next().expect("a header");
    let exposing = header
        .nodes()
        .find(|n| n.kind == K::Exposing)
        .expect("a list");
    let paths: Vec<Vec<K>> = exposing
        .nodes()
        .map(|item| {
            (item.tokens().iter())
                .map(|t| t.kind)
                .filter(|k| !k.is_trivia())
                .collect()
        })
        .collect();
    assert_eq!(
        paths,
        [
            vec![K::Ident],
            vec![K::ModuleKw, K::Con],
            vec![K::ModuleKw, K::Con, K::Dot, K::Con],
        ]
    );
    let path = exposing.nodes().nth(2).and_then(|i| i.nodes().next());
    assert_eq!(path.map(|p| p.kind), Some(K::ModulePath));
    // `module` alone names a definition that spells the keyword, as before
    let named = parse_str("module M exposing (module)");
    assert!(named.diagnostics.is_empty(), "{:?}", named.diagnostics);
    // an import names what it brings, never a module to re-export
    let imported = parse_str("import M exposing (module List)");
    let found: Vec<_> = imported.diagnostics.iter().map(|d| d.code).collect();
    assert_eq!(found, [codes::S007]);
}
