//! The `@inline` hints of a build reach its backend: on the values of the
//! program the request carries, and on the summaries of the interfaces it
//! ships, with a private function's hint kept out of them.

use std::{env, fs, process};

use flick_backend::{Backend, BackendId, BackendPin, DeclaredInputs, Limits, validate_request};
use flick_backend_js::Javascript;
use flick_core::iface;
use flick_core::project;
use flick_core::source::SourceMap;
use flick_ir::{Expr, ExprKind, InlineHint, ItemKind, Module, Program};

use super::Prepared;
use super::tests::plan_for;
use crate::backends::options::ResolvedOptions;
use crate::sources::FsHost;

const LIB: &str = "module Lib exposing (inc, keep, plain)\n\n\
    @inline\ninc : Int -> Int\nlet inc x = x + 1\n\n\
    @inline never\nkeep : Int -> Int\nlet keep x = hidden x\n\n\
    plain : Int -> Int\nlet plain x = x - 1\n\n\
    @inline always\nhidden : Int -> Int\nlet hidden x = x * x\n";

const FACADE: &str = "module Facade exposing (inc)\n\nimport Lib exposing (inc)\n";

const MAIN: &str = "module Main exposing (answer, main)\n\n\
    import Facade as F\nimport Lib\n\n\
    answer : Int -> Int\nlet answer x = F.inc (Lib.keep (Lib.plain x))\n\n\
    main : Unit -> Unit\nlet main () = ()\n";

fn hint_of(module: &Module, name: &str) -> Option<InlineHint> {
    let found = module.items.iter().find_map(|item| match &item.kind {
        ItemKind::Value {
            name: n, inline, ..
        } if n == name => Some(*inline),
        _ => None,
    });
    found.unwrap_or_else(|| panic!("no value `{name}`"))
}

/// The modules and names of the top-level values `module` refers to.
fn globals(module: &Module) -> Vec<(String, String)> {
    fn walk(e: &Expr, out: &mut Vec<(String, String)>) {
        if let ExprKind::Global { module, name, .. } = &e.kind {
            out.push((module.clone(), name.clone()));
        }
        e.each_child(&mut |c| walk(c, out));
    }
    let mut out = Vec::new();
    for item in &module.items {
        item.each_body(&mut |body| walk(body, &mut out));
    }
    out
}

#[test]
fn the_request_carries_each_hint_on_its_value_and_in_its_interface() {
    let root = env::temp_dir().join(format!("flick-inline-request-{}", process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root).expect("directory");
    for (name, text) in [("Lib", LIB), ("Facade", FACADE), ("Main", MAIN)] {
        fs::write(root.join(format!("{name}.fl")), text).expect("source");
    }
    let host = FsHost::new();
    let mut sources = SourceMap::default();
    let (diagnostics, compilation) =
        project::compile(&host, &mut sources, None, &[root.join("Main.fl")]);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let plan = plan_for("js", ResolvedOptions::js(false, false, false, false, false));
    let pin = BackendPin {
        identity: BackendId {
            id: "test/inline".into(),
            version: "1.0.0".into(),
        },
        sha256: flick_backend::sha256(b"test component"),
    };
    let descriptor = Javascript.describe();
    let prepared = Prepared::new(
        &host,
        &mut sources,
        None,
        &compilation,
        &plan,
        pin,
        &descriptor,
    );
    assert!(
        prepared.diagnostics.is_empty(),
        "{:?}",
        prepared.diagnostics
    );
    let mut inputs = DeclaredInputs::new(&prepared.request.inputs, |id| {
        prepared.bytes.get(id).cloned()
    })
    .expect("declared inputs");
    let program = validate_request(&prepared.request, &mut inputs, Limits::default())
        .expect("a valid request");
    assert_eq!(
        Program::from_cbor(&prepared.request.program),
        Ok(program.clone())
    );
    let module = |name: &str| {
        let found = program.modules.iter().find(|m| m.name == name);
        found.unwrap_or_else(|| panic!("no module `{name}`"))
    };
    let lib = module("Lib");
    assert_eq!(hint_of(lib, "inc"), Some(InlineHint::Prefer));
    assert_eq!(hint_of(lib, "keep"), Some(InlineHint::Never));
    assert_eq!(hint_of(lib, "plain"), None);
    assert_eq!(hint_of(lib, "hidden"), Some(InlineHint::Always));
    // a call through an alias and a re-export names the function where it is defined
    let calls = globals(module("Main"));
    assert!(
        calls.contains(&("Lib".to_owned(), "inc".to_owned())),
        "{calls:?}"
    );
    assert!(calls.iter().all(|(m, _)| m != "Facade"), "{calls:?}");
    assert!(module("Facade").items.is_empty());

    let interface = |name: &str| {
        let path = format!("{name}.iface");
        let shipped = prepared.shared.iter().find(|a| a.path == path);
        let text = &shipped.unwrap_or_else(|| panic!("no {path}")).contents;
        iface::read(text, name).expect("a valid interface")
    };
    let values = interface("Lib").abi.expect("summaries").values;
    let summary = |name: &str| values.iter().find(|s| s.name == name).map(|s| s.inline);
    assert_eq!(summary("inc"), Some(Some(InlineHint::Prefer)));
    assert_eq!(summary("keep"), Some(Some(InlineHint::Never)));
    assert_eq!(summary("plain"), Some(None));
    assert_eq!(summary("hidden"), None);
    // a re-export is the defining module's value: its interface summarizes it
    let facade = interface("Facade").abi.expect("summaries").values;
    assert!(facade.is_empty(), "{facade:?}");
    let _ = fs::remove_dir_all(&root);
}
