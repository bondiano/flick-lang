use std::collections::BTreeMap;

use super::{Input, go_sources, go_sources_release};
use crate::build::builtin_modules;
use crate::build::go::bindings;
use crate::codegen::Known;
use crate::ir::tests::lower_text;
use crate::ir::{Module, lang_items};

#[test]
fn go_sources_compiles_library_without_main_and_reports_unsupported() {
    let text = "module Lib.Math exposing (base, add_base, wrap)\n\n\
         type Box a = Box a\n\n\
         base : Int\nlet base = 40\n\n\
         add_base : Int -> Int\nlet add_base n = n + base\n\n\
         wrap : a -> Box a\nlet wrap x = Box x\n";
    let ir = lower_text("Lib.Math", text).expect("lowers");
    let builtins: Vec<&Module> = builtin_modules().iter().collect();
    let items = lang_items();
    let lang = Known::of(&items);
    let input = Input {
        own: &[&ir],
        builtins: &builtins,
        entry: "",
        suites: &[],
        test: false,
        paths: &BTreeMap::new(),
        lines: &[],
        sources: &[],
        foreign: &BTreeMap::new(),
        bindings: bindings(),
        lang: &lang,
    };
    for out in [go_sources(&input), go_sources_release(&input)] {
        assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
        assert!(
            !out.files.iter().any(|(p, _)| p == "main.go"),
            "sources-only library must not emit main.go"
        );
        let init_go = out
            .files
            .iter()
            .find_map(|(p, text)| (p == "init.go").then_some(text))
            .expect("init.go emitted");
        assert!(init_go.contains("func flickInit()"), "{init_go}");
        assert!(
            !init_go.contains("import \"flick.app/flickrt\""),
            "init.go without zones must not import flickrt unused:\n{init_go}"
        );
        assert!(
            out.files.iter().any(|(p, _)| p == "m_Lib_Math.go"),
            "module file emitted"
        );
    }

    // Unsupported constructs inside a library module are reported even without `main`.
    let bad = "module Lib.Bad exposing (now)\n\n\
         now : Unit ->{IO} Float\n\
         foreign now from global \"Date.now\"\n";
    let bad_ir = lower_text("Lib.Bad", bad).expect("lowers");
    let bad_out = go_sources(&Input {
        own: &[&bad_ir],
        builtins: &builtins,
        entry: "",
        suites: &[],
        test: false,
        paths: &BTreeMap::new(),
        lines: &[],
        sources: &[],
        foreign: &BTreeMap::new(),
        bindings: bindings(),
        lang: &lang,
    });
    assert!(
        !bad_out.diagnostics.is_empty(),
        "expected unsupported diagnostic for library foreign global"
    );
}
