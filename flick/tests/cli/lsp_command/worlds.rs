//! One server, two projects whose `std` differ: each project's analysis
//! builds in the `std` it declares, not the one the server met first.

use super::*;
use crate::std_trust::copy_std;

const MAIN: &str = "module App.Main exposing (answer)

import Std.Extra

answer : Int
let answer = Std.Extra.answer
";

const EXTRA: &str = "module Std.Extra exposing (answer)\n\nanswer : Int\nlet answer = 42\n";

fn manifest() -> String {
    format!(
        "schema-version = 1\n\n[project]\nkind = \"lib\"\n\n[dependencies]\nstd = \"{}\"\n",
        env!("CARGO_PKG_VERSION")
    )
}

#[test]
fn each_project_builds_in_the_std_it_declares() {
    let manifest = manifest();
    // `other` is a checkout of the compiler whose `std` has one module more,
    // and its project uses that `std` for the release
    let root = project(
        "lsp_two_std",
        &[
            ("this/flick.toml", &manifest),
            ("this/src/App/Main.fl", MAIN),
            ("other/flick-core/Cargo.toml", ""),
            ("other/.cargo/config.toml", ""),
            ("other/app/flick.toml", &manifest),
            ("other/app/src/App/Main.fl", MAIN),
        ],
    );
    let std = root.join("other/packages/std");
    copy_std(&std);
    let order = fs::read_to_string(std.join("src/modules.txt")).expect("the order");
    fs::write(std.join("src/modules.txt"), format!("{order}Std.Extra\n")).expect("the order");
    fs::write(std.join("src/Std/Extra.fl"), EXTRA).expect("the module");

    let this = root.join("this/src/App/Main.fl");
    let other = root.join("other/app/src/App/Main.fl");
    let open = |lsp: &mut Lsp, path: &Path| {
        lsp.notify(
            "textDocument/didOpen",
            &json!({ "textDocument": { "uri": uri(path), "languageId": "flick", "version": 1, "text": MAIN } }),
        );
        lsp.diagnostics(&uri(path))
    };
    // without `FLICK_STD_PATH`, which would stand for every project's `std`
    let mut lsp = Lsp::start_with_env(&root, &[("FLICK_STD_PATH", Path::new(""))]);
    let missing = open(&mut lsp, &this);
    assert!(!missing.is_empty(), "this `std` has no `Std.Extra`");
    let found = open(&mut lsp, &other);
    assert_eq!(found, Vec::<Value>::new());
    // and the first project's `std` is still its own
    lsp.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": uri(&this), "version": 2 },
            "contentChanges": [{ "text": format!("{MAIN}\n") }]
        }),
    );
    assert_eq!(lsp.diagnostics(&uri(&this)).len(), missing.len());
    lsp.close();
}
