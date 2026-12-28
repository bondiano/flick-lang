//! Whole-program Flick VM lowering for the browser playground (`#2541`).
//!
//! Reuses [`Session::emitted_mut`], [`memory_lower::lower_compilation_for_vm_run`],
//! and `ciborium::into_writer` (sharing monomorphization with `repl/compile.rs`)
//! to produce a compact CBOR `memory::Program` without downloading LLVM or
//! invoking the JS backend component.

use flick_core::diagnostics::Diagnostic;
use flick_core::ir::memory::{
    Block, Exit, HostServiceIntrinsic as Host, Instruction, Intrinsic, Name as MemoryName,
    Operation, Program,
};
use flick_core::ir::{Binding, ItemKind};
use flick_core::project::Analysis;
use flick_core::repl::memory_lower;
use flick_core::source::SourceMap;
use serde_json::{Value, json};

use crate::session_support::{has_errors, path};

struct Reply<'a> {
    ok: bool,
    module: Option<&'a str>,
    entry: Option<&'a str>,
    root: Option<(&'a str, &'a str)>,
    mode: &'a str,
    unsupported_reason: Option<&'a str>,
}

fn encode_reply(r: &Reply<'_>, diagnostics: &Value) -> String {
    json!({
        "ok": r.ok,
        "module": r.module,
        "entry": r.entry,
        "rootModule": r.root.map(|(m, _)| m),
        "rootName": r.root.map(|(_, n)| n),
        "mode": r.mode,
        "diagnostics": diagnostics,
        "unsupportedReason": r.unsupported_reason,
    })
    .to_string()
}

fn unsupported(module: &str, mode: &str, diags: &Value, reason: &str) -> (String, Option<Vec<u8>>) {
    let text = encode_reply(
        &Reply {
            ok: false,
            module: Some(module),
            entry: Some(mode),
            root: None,
            mode,
            unsupported_reason: Some(reason),
        },
        diags,
    );
    (text, None)
}

fn is_ui_module(name: &str) -> bool {
    name == "Ui"
        || name.starts_with("Ui.")
        || name == "Atom"
        || name == "Action"
        || name == "Form"
        || name == "Reactivity"
        || name.starts_with("Reactivity.")
}

fn is_js_only_module(name: &str) -> bool {
    name == "Js" || name.starts_with("Js.") || name == "JsError"
}

fn detect_source_unsupported(analysis: &Analysis) -> Option<String> {
    for module in &analysis.compilation.modules {
        let user_module = module.package.is_none() || module.package.as_deref() == Some("project");
        if !user_module {
            continue;
        }
        for imp in &module.imports {
            if is_ui_module(imp) {
                return Some(format!(
                    "DOM/UI module `{imp}` requires the JavaScript browser engine. Switch Engine to JS to run interactive UI previews."
                ));
            }
            if is_js_only_module(imp) {
                return Some(format!(
                    "JS-only module `{imp}` is not supported on the Flick VM. Switch Engine to JS."
                ));
            }
        }
        if !module.ir.preambles.is_empty() {
            return Some(
                "Inline JS foreign preamble is not supported on the Flick VM. Switch Engine to JS."
                    .to_owned(),
            );
        }
        for item in &module.ir.items {
            if let ItemKind::Foreign(foreign) = &item.kind {
                match &foreign.binding {
                    Binding::Inline(_) => {
                        return Some(format!(
                            "Inline JS foreign `{}` is not supported on the Flick VM. Switch Engine to JS.",
                            foreign.name
                        ));
                    }
                    Binding::Global { name } => {
                        return Some(format!(
                            "JS global foreign `{}` (`{name}`) is not supported on the Flick VM. Switch Engine to JS.",
                            foreign.name
                        ));
                    }
                    Binding::Module { from, .. }
                        if !from.starts_with("flick:")
                            || from.starts_with("flick:ui")
                            || from == "flick:rt" =>
                    {
                        return Some(format!(
                            "JS-only foreign `{}` from `{from}` is not supported on the Flick VM. Switch Engine to JS.",
                            foreign.name
                        ));
                    }
                    Binding::Module { .. } => {}
                }
            }
        }
    }
    None
}

fn detect_lowered_unsupported_block(block: &Block) -> Option<String> {
    for inst in &block.instructions {
        let Instruction::Let { value, .. } = inst else {
            continue;
        };
        match value {
            Operation::ForeignCall { spec, .. } => {
                if spec
                    .from
                    .as_deref()
                    .is_some_and(|from| from.starts_with("flick:ui") || from.contains("/ui"))
                {
                    return Some(format!(
                        "DOM/UI binding `{}.{}` requires the JavaScript browser engine. Switch Engine to JS.",
                        spec.module, spec.name
                    ));
                }
                return Some(format!(
                    "Host foreign binding `{}.{}` is not supported on the browser Flick VM. Switch Engine to JS.",
                    spec.module, spec.name
                ));
            }
            Operation::Intrinsic {
                kind: Intrinsic::HostService(host),
                ..
            } => match host {
                Host::HttpBind
                | Host::HttpAccept
                | Host::HttpClose
                | Host::HttpRespond
                | Host::HttpHandler
                | Host::HttpRouteMatch => {
                    return Some(
                        "HTTP server listening (`Http.Server`) is not available in the browser Flick VM."
                            .to_owned(),
                    );
                }
                Host::GraphicsOpen
                | Host::GraphicsReady
                | Host::GraphicsClose
                | Host::GraphicsInfo
                | Host::GraphicsQueue
                | Host::GraphicsClear
                | Host::GraphicsBufferCreate
                | Host::GraphicsBufferDestroy
                | Host::GraphicsBufferWrite
                | Host::GraphicsBufferCopy
                | Host::GraphicsBufferRead
                | Host::GraphicsTextureCreate
                | Host::GraphicsTextureDestroy
                | Host::GraphicsTextureWrite
                | Host::GraphicsTextureRead
                | Host::GraphicsBufferToTexture
                | Host::GraphicsTextureToBuffer
                | Host::GraphicsTextureViewCreate
                | Host::GraphicsTextureViewDestroy
                | Host::GraphicsSamplerCreate
                | Host::GraphicsSamplerDestroy
                | Host::GraphicsReadbackPoll
                | Host::GraphicsReadbackCancel
                | Host::GraphicsShaderModuleCreate
                | Host::GraphicsShaderModuleDestroy
                | Host::GraphicsBindGroupLayoutCreate
                | Host::GraphicsBindGroupLayoutDestroy
                | Host::GraphicsPipelineLayoutCreate
                | Host::GraphicsPipelineLayoutDestroy
                | Host::GraphicsBindGroupCreate
                | Host::GraphicsBindGroupDestroy
                | Host::GraphicsRenderPipelineCreate
                | Host::GraphicsRenderPipelineDestroy
                | Host::GraphicsQueueSubmit
                | Host::GraphicsSubmissionPoll
                | Host::GraphicsQueueLastSubmission
                | Host::WindowOpen
                | Host::WindowReady
                | Host::WindowClose
                | Host::WindowSurfaceFormat
                | Host::WindowAcquire
                | Host::WindowFinish
                | Host::WindowAbandon
                | Host::InputPoll => {
                    return Some(
                        "Native VM graphics/window services are not available in the browser Flick VM."
                            .to_owned(),
                    );
                }
                _ => {}
            },
            _ => {}
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        return detect_lowered_unsupported_block(then_)
            .or_else(|| detect_lowered_unsupported_block(else_));
    }
    None
}

fn detect_lowered_unsupported(program: &Program) -> Option<String> {
    program
        .functions
        .values()
        .find_map(|func| detect_lowered_unsupported_block(&func.body))
}

/// Lowers `analysis` for whole-program browser Flick VM execution and returns
/// `(reply_json, optional_cbor_blob)`.
pub(crate) fn build_vm_json(
    profile: &str,
    mode: &str,
    analysis: &Analysis,
    sources: &SourceMap,
    encode_diags: impl FnOnce(&SourceMap, &[Diagnostic]) -> Value,
) -> (String, Option<Vec<u8>>) {
    let run_mode = if mode == "tests" { "tests" } else { "main" };
    let diags = encode_diags(sources, &analysis.diagnostics);
    let empty = |module: Option<&str>| {
        encode_reply(
            &Reply {
                ok: false,
                module,
                entry: None,
                root: None,
                mode: run_mode,
                unsupported_reason: None,
            },
            &diags,
        )
    };
    if has_errors(&analysis.diagnostics) {
        return (empty(None), None);
    }
    let Some(own) = analysis
        .compilation
        .modules
        .iter()
        .find(|m| m.path == path())
    else {
        return (empty(None), None);
    };
    if !own.interface.exports_value(run_mode) {
        return (empty(Some(&own.name)), None);
    }
    if let Some(reason) = detect_source_unsupported(analysis) {
        return unsupported(&own.name, run_mode, &diags, &reason);
    }

    let entry = MemoryName::new(&own.name, run_mode);
    let lowered = match memory_lower::lower_compilation_for_vm_run(
        &analysis.compilation,
        &[entry],
        profile == "release",
        false,
    ) {
        Ok(lowered) => lowered,
        Err(err) => {
            return unsupported(
                &own.name,
                run_mode,
                &diags,
                &format!("Cannot lower for Flick VM: {err}"),
            );
        }
    };
    if let Some(reason) = detect_lowered_unsupported(&lowered.program) {
        return unsupported(&own.name, run_mode, &diags, &reason);
    }

    let mut buf = Vec::new();
    if let Err(err) = ciborium::into_writer(&lowered.program, &mut buf) {
        return unsupported(
            &own.name,
            run_mode,
            &diags,
            &format!("Failed to encode Flick VM CBOR payload: {err}"),
        );
    }

    let root = lowered
        .root
        .as_ref()
        .map(|r| (r.module.as_str(), r.name.as_str()));
    let text = encode_reply(
        &Reply {
            ok: true,
            module: Some(&own.name),
            entry: Some(run_mode),
            root,
            mode: run_mode,
            unsupported_reason: None,
        },
        &diags,
    );
    (text, Some(buf))
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use flick_core::ir::memory::{Program, validate_program};
    use serde_json::Value;

    use crate::Session;

    fn json(text: &str) -> Value {
        serde_json::from_str(text).expect("valid JSON")
    }

    #[test]
    fn build_vm_lowers_console_program_to_valid_cbor_and_clears_blob_after_take() {
        let mut session = Session::new();
        let src = "module Main exposing (main)\n\nimport Host\nimport Platform\n\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line \"hello vm\"\n";
        assert_eq!(json(&session.update(src)), serde_json::json!([]));

        let built = json(&session.build_vm("debug", "main"));
        assert_eq!(built["ok"], true, "{built}");
        assert_eq!(built["module"], "Main");
        assert_eq!(built["entry"], "main");
        assert_eq!(built["rootModule"], "Host");
        assert_eq!(built["rootName"], "live");
        assert_eq!(built["mode"], "main");
        assert_eq!(built["diagnostics"], serde_json::json!([]));
        assert_eq!(built["unsupportedReason"], Value::Null);

        let blob = session.take_prepared_vm_blob();
        assert!(!blob.is_empty());
        assert!(
            session.take_prepared_vm_blob().is_empty(),
            "second take_prepared_vm_blob must be empty"
        );
        let mut slice = blob.as_slice();
        let decoded: Program = ciborium::from_reader(&mut slice).expect("valid CBOR Program");
        validate_program(&decoded).expect("valid memory IR");
    }

    #[test]
    fn build_vm_lowers_closed_handler_2530_and_test_suite() {
        let mut session = Session::new();
        let handler_src = r"module Main exposing (main)

import Host
import Platform

effect Policy =
  control adjust : Int -> Int

score : Int -> Int -> Int
let score n seed =
  try
    let mut i = 0
    let mut x = seed
    while i < n do
      x = Policy.adjust ((x * 173 + 13849) % 65521)
      i = i + 1
    x
  with
  | Policy.adjust x -> resume (if x < 16384 then x + 23 else x - 7)

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (show (score 100 12345))
";
        assert_eq!(json(&session.update(handler_src)), serde_json::json!([]));
        let built = json(&session.build_vm("release", "main"));
        assert_eq!(built["ok"], true, "{built}");
        assert!(!session.take_prepared_vm_blob().is_empty());

        let test_src = r#"module Main exposing (main)

import Test exposing (expect, to)
import Host
import Platform

suite "math" {
  test "adds" {
    expect (1 + 2) |> to.equal 3
  }
}

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line "ok"
"#;
        assert_eq!(json(&session.update(test_src)), serde_json::json!([]));
        let test_built = json(&session.build_vm("debug", "tests"));
        assert_eq!(test_built["ok"], true, "{test_built}");
        assert_eq!(test_built["entry"], "tests");
        assert_eq!(test_built["mode"], "tests");
        assert!(!session.take_prepared_vm_blob().is_empty());
    }

    #[test]
    fn build_vm_refuses_dom_ui_and_js_only_foreigns_before_execution() {
        let mut session = Session::new();
        session.register_test_ui();
        session.select_packages(vec!["std".to_owned(), "ui".to_owned()]);
        let ui_src = r#"module Main exposing (main)

import Atom
import Ui exposing (plugin ui)
import Ui.Dom
import Host
import App

main : Unit ->{IO, Host.Clock, Host.Console, Host.Random, Async; AppError} Unit
let main () =
  match Ui.Dom.container "app" with
  | None -> App.fail "missing"
  | Some root -> provide Atom.layer {
    ignore (Ui.Dom.mount root (fun _ -> ()) (ui { div { class_name = "x" } (text "hi") }))
  }
"#;
        assert_eq!(json(&session.update(ui_src)), serde_json::json!([]));
        let ui_built = json(&session.build_vm("debug", "main"));
        assert_eq!(ui_built["ok"], false, "{ui_built}");
        assert!(
            ui_built["unsupportedReason"]
                .as_str()
                .is_some_and(|r| r.contains("DOM/UI") && r.contains("JS")),
            "{ui_built}"
        );
        assert!(session.take_prepared_vm_blob().is_empty());

        let mut js_session = Session::new();
        let foreign_src = r#"module Main exposing (main)

import Host
import Platform

cos_js : Float -> Float
foreign pure cos_js from global "Math.cos"

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (show (cos_js 0.0))
"#;
        assert_eq!(json(&js_session.update(foreign_src)), serde_json::json!([]));
        let js_built = json(&js_session.build_vm("debug", "main"));
        assert_eq!(js_built["ok"], false, "{js_built}");
        assert!(
            js_built["unsupportedReason"]
                .as_str()
                .is_some_and(|r| r.contains("JS") && r.contains("cos_js")),
            "{js_built}"
        );
        assert!(js_session.take_prepared_vm_blob().is_empty());

        let mut js_pkg_session = Session::new();
        js_pkg_session.select_packages(vec!["std".to_owned(), "js".to_owned()]);
        let js_mod_src = r#"module Main exposing (main)

import Js.Array
import Host
import Platform

main : Unit ->{Alloc, Host.Console} Unit
let main () =
  let _ = Js.Array.from_list [1, 2, 3]
  Platform.stdout_line "ok"
"#;
        assert_eq!(
            json(&js_pkg_session.update(js_mod_src)),
            serde_json::json!([])
        );
        let js_mod_built = json(&js_pkg_session.build_vm("debug", "main"));
        assert_eq!(js_mod_built["ok"], false, "{js_mod_built}");
        assert!(
            js_mod_built["unsupportedReason"]
                .as_str()
                .is_some_and(|r| r.contains("Js.Array")),
            "{js_mod_built}"
        );
    }

    #[test]
    fn build_vm_reports_diagnostics_with_utf16_spans_and_missing_entry() {
        let mut session = Session::new();
        let bad = "module Main exposing (main)\n\n// 😀\nmain : Int\nlet main = \"oops\"\n";
        let _ = session.update(bad);
        let built = json(&session.build_vm("debug", "main"));
        assert_eq!(built["ok"], false, "{built}");
        assert_eq!(built["unsupportedReason"], Value::Null);
        assert!(
            built["diagnostics"]
                .as_array()
                .is_some_and(|d| !d.is_empty()),
            "{built}"
        );

        let no_main = "module Main exposing (x)\n\nx : Int\nlet x = 1\n";
        assert_eq!(json(&session.update(no_main)), serde_json::json!([]));
        let missing = json(&session.build_vm("debug", "main"));
        assert_eq!(missing["ok"], false, "{missing}");
        assert_eq!(missing["module"], "Main");
        assert_eq!(missing["entry"], Value::Null);
        assert_eq!(missing["unsupportedReason"], Value::Null);
    }
}
