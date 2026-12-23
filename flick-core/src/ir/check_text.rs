//! Single-module typecheck and lowering harness for compiler unit tests.

#[cfg(not(target_arch = "wasm32"))]
use std::ptr;

use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::iface::Interface;
use crate::ir;
use crate::plugin::derive::builtin_expansion;
use crate::resolve::{self, Module};
use crate::source::SourceMap;
#[cfg(not(target_arch = "wasm32"))]
use crate::test_ui;
use crate::types::{ForeignBackendSpec, Watched};
use crate::{syntax, types};

/// Checks one self-contained module and lowers it.
pub(crate) fn lower_text(name: &str, text: &str) -> Result<ir::Module, Vec<Diagnostic>> {
    check_text(name, text).map(|(ir, _)| ir)
}

/// [`lower_text`] with the module's interface.
pub(crate) fn check_text(
    name: &str,
    text: &str,
) -> Result<(ir::Module, Interface), Vec<Diagnostic>> {
    check_text_with(name, text, types::builtins())
}

/// [`check_text`] against the built-in modules `builtins`.
pub(crate) fn check_text_with(
    name: &str,
    text: &str,
    builtins: &[Interface],
) -> Result<(ir::Module, Interface), Vec<Diagnostic>> {
    check_text_at(name, text, builtins, types::Thresholds::default())
}

/// [`check_text_with`] under the lint `thresholds`.
pub(crate) fn check_text_at(
    name: &str,
    text: &str,
    builtins: &[Interface],
    thresholds: types::Thresholds,
) -> Result<(ir::Module, Interface), Vec<Diagnostic>> {
    #[cfg(not(target_arch = "wasm32"))]
    if test_ui::has_ui_blocks(text) {
        return test_ui::compile_single_module(name, text);
    }
    let mut sources = SourceMap::default();
    let file = sources.add(format!("{name}.fl"), text);
    let parse = syntax::parse(text, file);
    let mut syntax = resolve::module_syntax(&parse.tree, text, file);
    // a file on its own imports `std`'s prelude, as a run without a project does
    let prelude = types::std_prelude().filter(|_| builtins.iter().any(|b| b.module == "Std.Base"));
    if prelude.is_some() {
        syntax.import_implicitly(types::STD_PRELUDE, file);
    }
    let module_name = syntax.header.as_ref().map_or(name, |h| h.name.as_str());
    let (expansion, derived) = builtin_expansion(text, file, &parse.tree, module_name, &syntax);
    assert!(derived.is_empty(), "{derived:?}");
    let module = Module {
        name: module_name,
        file,
        text: expansion.as_ref().map_or(text, |e| &e.text),
        tree: expansion.as_ref().map_or(&parse.tree, |e| &e.tree),
        syntax: &syntax,
        generated: expansion.as_ref().map_or(resolve::NO_GENERATED, |e| e.len),
    };
    #[cfg(not(target_arch = "wasm32"))]
    let ui_ifaces: &[Interface] = if ptr::eq(builtins, types::builtins()) {
        test_ui::interfaces()
    } else {
        &[]
    };
    #[cfg(target_arch = "wasm32")]
    let ui_ifaces: &[Interface] = &[];
    let builtin = |name: &str| {
        builtins
            .iter()
            .chain(prelude)
            .chain(ui_ifaces)
            .find(|i| i.module == name)
            .cloned()
    };
    let (mut interface, mut diagnostics) = resolve::resolve(&module, &builtin);
    // An unloaded import (such as a package source module outside `builtins`)
    // leaves `Found::Unknown` names unrecorded in `typing.names` so cascading
    // diagnostics stay quiet; report `FLICK-R002` as the project loader does so
    // lowering never runs on an incompletely resolved module.
    for import in &syntax.imports {
        if builtin(&import.module).is_none() {
            diagnostics.push(Diagnostic::error(
                codes::R002,
                format!("cannot find module `{}`", import.module),
                import.span,
            ));
        }
    }
    let local = |n: &str| n == module_name;
    let options = types::Options {
        local: &local,
        limits: types::Limits::default(),
        no_let_assert: false,
        thresholds,
        watched: Watched::none(),
        stages_by_class: false,
        foreign_backend: ForeignBackendSpec::default_js(),
        validate_foreign_metadata: true,
        native_overrides: None,
        plugin_attributes: &[],
    };
    let (more, typing) = types::check_typed(&module, &builtin, builtins, options, &mut interface);
    diagnostics.extend(parse.diagnostics);
    diagnostics.extend(more);
    // lowering needs a module without errors; a lint does not stop it
    diagnostics.retain(|d| d.severity == Severity::Error);
    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    let mut lowered = ir::lower(&module, &typing)?;
    ir::fill_exports(&mut lowered, &interface);
    Ok((lowered, interface))
}

#[test]
fn unloaded_open_import_reports_r002_instead_of_panicking_in_lower() {
    let src = "module App.Main exposing (lookup)

import MissingModule exposing (Last(..))

lookup : List Int -> Option Int
let lookup xs =
  match xs with
  | [] -> None
  | [x, ..._] -> Some x
";
    let errors = check_text("App.Main", src).expect_err("unloaded import cannot lower");
    assert!(
        errors
            .iter()
            .any(|d| d.code == codes::R002 && d.message.contains("MissingModule")),
        "expected FLICK-R002 for unloaded MissingModule, got: {errors:?}"
    );
}
