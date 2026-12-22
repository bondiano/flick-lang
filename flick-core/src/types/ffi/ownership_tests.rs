//! Unit tests for foreign storage copy plans and direct-ABI borrow/transfer
//! guards (`#1283`).

use crate::diagnostics::{Code, Severity, codes};
use crate::resolve::{self, Module};
use crate::source::SourceMap;
use crate::types::{
    ForeignBackendSpec, Limits, Options, StaticContext, Thresholds, Typing, Watched,
};
use crate::{syntax, types};

fn check_with(source: &str, backend: &ForeignBackendSpec) -> (Vec<(Code, String)>, Typing) {
    let mut sources = SourceMap::default();
    let file = sources.add("probe.fl", source);
    let parse = syntax::parse(source, file);
    assert!(parse.diagnostics.is_empty(), "{:?}", parse.diagnostics);
    let syntax = resolve::module_syntax(&parse.tree, source, file);
    let module = Module {
        name: "Probe",
        file,
        text: source,
        tree: &parse.tree,
        syntax: &syntax,
        generated: resolve::NO_GENERATED,
    };
    let builtins = types::builtins();
    let lookup = |name: &str| builtins.iter().find(|i| i.module == name).cloned();
    let (mut iface, mut diags) = resolve::resolve(&module, &lookup);
    let local = |m: &str| m == "Probe";
    let options = Options {
        local: &local,
        limits: Limits::default(),
        no_let_assert: false,
        thresholds: Thresholds::default(),
        watched: Watched::none(),
        stages_by_class: false,
        foreign_backend: backend,
        validate_foreign_metadata: true,
        native_overrides: None,
        plugin_attributes: &[],
    };
    let (checked, typing) = types::check_typed_with_static_context(
        &module,
        &lookup,
        builtins,
        options,
        &mut iface,
        StaticContext {
            skip_ir_types: true,
            ..StaticContext::default()
        },
    );
    diags.extend(checked);
    let errors = diags
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| (d.code, d.message))
        .collect();
    (errors, typing)
}

#[test]
fn js_copy_plan_isolates_records_and_readonly_borrows_while_allowing_declared_mut_borrow() {
    let source = r#"module Probe exposing (..)

type alias Snapshot = { id : Int; count : Int }
type alias Counter = { id : Int; mut count : Int }

mutate_snapshot : Snapshot ->{IO} Int
foreign mutate_snapshot from "./host.mjs" "mutateSnapshot"

read_local : Local s Counter ->{IO} Int
foreign read_local from "./host.mjs" "readLocal"
  retention call
  reviewed "./host.mjs@1.0.0"

bump_local : Local s Counter ->{IO, mut s} Int
foreign bump_local from "./host.mjs" "bumpLocal"
  retention call
  reviewed "./host.mjs@1.0.0"

take_owned : Owned Counter ->{IO} Int
foreign take_owned from "./host.mjs" "takeOwned"
  owned 0
  reviewed "./host.mjs@1.0.0"
"#;
    let (errors, typing) = check_with(source, &ForeignBackendSpec::js());
    assert!(errors.is_empty(), "expected clean check, got: {errors:?}");

    let copies_for = |needle: &str| {
        let pos = u32::try_from(source.find(needle).expect("decl in source")).expect("u32 offset");
        typing
            .foreigns
            .iter()
            .find(|((start, end), _)| *start <= pos && pos <= *end)
            .map(|(_, info)| info.adapter.copies.args.clone())
            .expect("foreign info recorded")
    };
    assert_eq!(
        copies_for("foreign mutate_snapshot"),
        vec![true],
        "ordinary record must copy across untrusted boundary"
    );
    assert_eq!(
        copies_for("foreign read_local"),
        vec![true],
        "read-only Local borrow (no `mut s`) must copy across boundary"
    );
    assert_eq!(
        copies_for("foreign bump_local"),
        vec![false],
        "explicit mutable Local borrow (`mut s` + `retention call` + `reviewed`) passes by reference"
    );
    assert_eq!(
        copies_for("foreign take_owned"),
        vec![false],
        "explicit Owned transfer (`owned 0` + `reviewed`) passes without copying"
    );
}

#[cfg(not(target_arch = "wasm32"))]
#[test]
fn direct_go_and_vm_value_abi_refuse_borrowed_and_owned_storage_handles() {
    let source = r#"module Probe exposing (..)

type alias Counter = { id : Int; mut count : Int }

borrow_go : Local s Counter ->{IO, mut s} Int
foreign borrow_go from "example.com/host" "Borrow"
  retention call
  reviewed "example.com/host@1.0.0"

take_go : Owned Counter ->{IO} Int
foreign take_go from "example.com/host" "Take"
  owned 0
  reviewed "example.com/host@1.0.0"
"#;
    for backend in [ForeignBackendSpec::go(), ForeignBackendSpec::vm()] {
        let name = backend.backend_id.clone();
        let (errors, _) = check_with(source, &backend);
        let f013: Vec<_> = errors
            .iter()
            .filter(|(code, _)| *code == codes::F013)
            .collect();
        assert_eq!(
            f013.len(),
            2,
            "{name} must refuse both Local and Owned on direct value ABI: {errors:?}"
        );
    }
}
