//! A module exposed as `module M`: its importers see the qualifier `M` in
//! navigation and completion, as through an import of `M`.

use super::tests::fixture_of;
use super::{CompletionKind, Symbol};
use crate::diagnostics::Diagnostic;

const GAUGE: &str = "module Gauge exposing (read)

/// One more than its argument.
read : Int -> Int
let read n = n + 1
";

const KIT: &str = "module App.Kit exposing (module Gauge)

import Gauge
";

const MAIN: &str = "module App.Main exposing (value)

import App.Kit

value : Int
let value = Gauge.read 1
";

#[test]
fn a_reexported_module_is_a_qualifier_of_the_importer() {
    let f = fixture_of(&[
        ("src/Gauge.fl", GAUGE),
        ("src/App/Kit.fl", KIT),
        ("src/App/Main.fl", MAIN),
    ]);
    let ide = f.ide();
    assert!(
        ide.analysis.diagnostics.iter().all(Diagnostic::unnecessary),
        "{:?}",
        ide.analysis.diagnostics
    );
    let main = f.file("App.Main");
    let read = f.at("App.Main", "read 1", 0);
    let (markdown, _) = ide.hover(main, read + 1).expect("hover on read");
    assert!(
        markdown.contains("One more than its argument."),
        "{markdown}"
    );
    let gauge = f.at("App.Main", "Gauge.", 0);
    let (symbol, _) = ide.symbol_at(main, gauge + 1).expect("qualifier");
    assert_eq!(symbol, Symbol::Module("Gauge".into()));
    // the path in the re-exporter's list names the module too
    let kit = f.file("App.Kit");
    let item = f.at("App.Kit", "Gauge)", 0);
    let (symbol, _) = ide.symbol_at(kit, item + 1).expect("exposed module");
    assert_eq!(symbol, Symbol::Module("Gauge".into()));
    let labels = |offset, member| -> Vec<(String, CompletionKind)> {
        (ide.complete(main, offset, member).into_iter())
            .map(|c| (c.label, c.kind))
            .collect()
    };
    // as the server sees it: the text up to the dot, the member cut out
    let members = labels(gauge + 5, true);
    assert!(
        members.contains(&("read".into(), CompletionKind::Value)),
        "{members:?}"
    );
    let names = labels(gauge, false);
    assert!(
        names.contains(&("Gauge".into(), CompletionKind::Module)),
        "{names:?}"
    );
}
