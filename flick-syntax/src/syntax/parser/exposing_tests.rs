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

#[test]
fn grouped_imports_parse_single_and_multiline_and_reject_invalid_forms() {
    let ok = parse_str(
        "module M exposing (x)\n\nimport Conduit.Server.{\n  Accounts,\n  Sub.Articles,\n  Session as Auth exposing (Session, InSession),\n}\n\nlet x = 1\n",
    );
    assert!(ok.diagnostics.is_empty(), "{:?}", ok.diagnostics);
    let decl = ok
        .tree
        .nodes()
        .find(|n| n.kind == K::ImportDecl)
        .expect("import decl");
    let group = decl
        .nodes()
        .find(|n| n.kind == K::ImportGroup)
        .expect("import group");
    let items: Vec<_> = group.nodes().filter(|n| n.kind == K::ImportItem).collect();
    assert_eq!(items.len(), 3);

    for bad in [
        "import Prefix.{}",
        "import Prefix.{A.{B, C}}",
        "import Prefix.{A, B} as P",
        "import Prefix.{A, B} exposing (x)",
    ] {
        let parsed = parse_str(bad);
        assert!(
            parsed.diagnostics.iter().any(|d| d.code == codes::S007),
            "{bad}: {:?}",
            parsed.diagnostics
        );
    }
}

#[test]
fn an_import_may_name_the_package_of_its_module() {
    let src = "module M exposing (x)\n\nimport std.Duration as Time\nimport ui.Reactivity.{Atom}\n";
    let ok = parse_str(src);
    assert!(ok.diagnostics.is_empty(), "{:?}", ok.diagnostics);
    let paths: Vec<String> = (ok.tree.nodes().filter(|n| n.kind == K::ImportDecl))
        .filter_map(|n| n.nodes().find(|n| n.kind == K::ModulePath))
        .map(|n| n.text(src).trim().to_owned())
        .collect();
    assert_eq!(paths, ["std.Duration", "ui.Reactivity"]);

    let src = "import my-lib.Duration as D\nimport type-utils.Json.{Sub}\nimport lib-2.Trie\nimport base-64bit.B\n";
    let hyphens = parse_str(src);
    assert!(hyphens.diagnostics.is_empty(), "{:?}", hyphens.diagnostics);
    let paths: Vec<String> = (hyphens.tree.nodes().filter(|n| n.kind == K::ImportDecl))
        .filter_map(|n| n.nodes().find(|n| n.kind == K::ModulePath))
        .map(|n| n.text(src).trim().to_owned())
        .collect();
    assert_eq!(
        paths,
        [
            "my-lib.Duration",
            "type-utils.Json",
            "lib-2.Trie",
            "base-64bit.B"
        ]
    );

    for bad in [
        "import std",
        "import std.duration",
        "import a.b.C",
        "import my - lib.C",
        "import my -lib.C",
        "import my- lib.C",
        "import my-.C",
        "import -my.C",
        "module my-lib.M exposing (x)",
        "module std.M exposing (x)",
    ] {
        let parsed = parse_str(bad);
        let found = parsed.diagnostics.iter().any(|d| d.code == codes::S007);
        assert!(found, "{bad}: {:?}", parsed.diagnostics);
    }
}
