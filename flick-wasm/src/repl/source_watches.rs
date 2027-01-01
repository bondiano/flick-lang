//! The browser REPL's source pane and its watches: a save of the pane's
//! module `Scratch` that checks is the next accepted revision, and the
//! session's watches are checked together against it for a fresh VM to run.

use std::path::Path;

use flick_core::diagnostics::{Diagnostic, Severity};
use flick_core::ir::memory::Name as MemoryName;
use flick_core::project::module_path;
use flick_core::repl::{
    BufferDiagnostic, SaveRefusal, SavedBuffer, TypePrintContext, VIEW_MODULE, WatchViews,
};
use serde_json::{Value, json};
use wasm_bindgen::prelude::*;

use super::ReplSession;
use super::compile::{
    internal_error_json, lower_vm_payload, memory_name_json, type_descriptor_json,
};

/// The pane's module file; its header must name `Scratch`.
const SCRATCH: &str = "/repl/Scratch.fl";
/// Where the files of the page are.
const ROOT: &str = "/repl";

#[wasm_bindgen]
impl ReplSession {
    /// Saves `text` as the pane's module. `{ ok, revision, module,
    /// diagnostics, incompatible }`: `ok` when it checked and became
    /// `revision`; otherwise `revision` is the one that stays accepted, and
    /// `incompatible` holds the reload report when the save checks but breaks
    /// committed phrases. Each diagnostic has a 0-based `[line, column]`
    /// `start` and `end`, columns in UTF-16 units.
    pub fn save_source(&mut self, text: &str) -> String {
        save_json(&self.session.save_buffer(Path::new(SCRATCH), text))
    }

    /// Saves `text` as the module `name` of a program that a page runs under
    /// the debugger. The JSON of [`Self::save_source`].
    pub fn save_program(&mut self, name: &str, text: &str) -> String {
        let path = Path::new(ROOT).join(module_path(name));
        save_json(&self.session.save_buffer(&path, text))
    }

    /// Saves `text` as the pane's module with a full reload, as `:reload!`
    /// does: the session starts again, with no phrases, at the next revision,
    /// and the caller replays what it keeps. The JSON of [`Self::save_source`];
    /// a save that does not check leaves the session as it was.
    pub fn reload_source(&mut self, text: &str) -> String {
        let mut fresh = self.fresh_session();
        fresh.set_project_revision(self.session.project_revision());
        let saved = fresh.save_buffer(Path::new(SCRATCH), text);
        if saved.is_ok() {
            self.reset();
            self.session = fresh;
        }
        save_json(&saved)
    }

    /// Checks the watch expressions of the JSON array `exprs_json` against
    /// the accepted revision. `{ revision, vm, watches }`: `vm` holds one
    /// program for every watch that can run, and each watch is `{ ok: true,
    /// entry, signature, type_descriptor }` or `{ ok: false, message }`.
    pub fn prepare_watches(&mut self, exprs_json: &str) -> String {
        let exprs: Vec<String> = match serde_json::from_str(exprs_json) {
            Ok(exprs) => exprs,
            Err(err) => {
                return internal_error_json(format!("invalid watch list: {err}")).to_string();
            }
        };
        let revision = self.session.project_revision().as_u64();
        let mut watches = vec![Value::Null; exprs.len()];
        let mut pending: Vec<usize> = (0..exprs.len()).collect();
        // checked together; when that fails, each error goes to its watch
        // and the others are checked together again
        let views = loop {
            if pending.is_empty() {
                break None;
            }
            let together: Vec<&str> = pending.iter().map(|&at| exprs[at].as_str()).collect();
            if let Some(views) = self.session.check_watch_views(&together) {
                break Some(views);
            }
            let before = pending.len();
            pending.retain(|&at| match self.session.check_view(&exprs[at], None) {
                Ok(_) => true,
                Err(diagnostics) => {
                    watches[at] = failed(&first_error(&diagnostics));
                    false
                }
            });
            if pending.len() == before {
                for &at in &pending {
                    watches[at] = failed("the watches do not check together");
                }
                break None;
            }
        };
        let vm = views.map_or(Ok(Value::Null), |views| {
            self.place_watches(&views, &pending, &exprs, &mut watches)
        });
        match vm {
            Ok(vm) => json!({ "revision": revision, "vm": vm, "watches": watches }).to_string(),
            Err(message) => internal_error_json(message).to_string(),
        }
    }
}

impl ReplSession {
    /// Fills the slots `pending` of `watches` from `views` and lowers the
    /// watches that can run into one program.
    fn place_watches(
        &self,
        views: &WatchViews,
        pending: &[usize],
        exprs: &[String],
        watches: &mut [Value],
    ) -> Result<Value, String> {
        let context = TypePrintContext::from_compilation(&views.compilation, VIEW_MODULE);
        let mut entries = Vec::new();
        for (watch, &at) in views.watches.iter().zip(pending) {
            if let Some(reason) = self.session.watch_view_refusal(views, watch) {
                watches[at] = failed(&format!("cannot watch `{}`: {reason}", exprs[at]));
                continue;
            }
            let entry = MemoryName::new(VIEW_MODULE, &watch.name);
            watches[at] = json!({
                "ok": true,
                "entry": memory_name_json(&entry),
                "signature": watch.signature,
                "type_descriptor": (watch.value_type.as_ref())
                    .map(|ty| type_descriptor_json(ty, None, &context)),
            });
            entries.push(entry);
        }
        if entries.is_empty() {
            return Ok(Value::Null);
        }
        let (program, root) = lower_vm_payload(&views.compilation, &entries)
            .map_err(|err| format!("VM lowering failed: {err}"))?;
        Ok(json!({
            "memory_ir_cbor_b64": program,
            "root": root.as_ref().map(memory_name_json),
        }))
    }
}

fn save_json(saved: &Result<SavedBuffer, SaveRefusal>) -> String {
    let (revision, module, diagnostics, incompatible) = match saved {
        Ok(saved) => (
            saved.revision,
            Some(&saved.module),
            &saved.diagnostics[..],
            None,
        ),
        Err(SaveRefusal::Errors(checked)) => {
            (checked.revision, None, &checked.diagnostics[..], None)
        }
        Err(SaveRefusal::Incompatible { revision, report }) => {
            (*revision, None, &[][..], Some(report))
        }
    };
    json!({
        "ok": saved.is_ok(),
        "revision": revision.as_u64(),
        "module": module,
        "diagnostics": diagnostics.iter().map(buffer_diagnostic_json).collect::<Vec<_>>(),
        "incompatible": incompatible,
    })
    .to_string()
}

fn failed(message: &str) -> Value {
    json!({ "ok": false, "message": message })
}

fn first_error(diagnostics: &[Diagnostic]) -> String {
    let error = (diagnostics.iter())
        .find(|d| d.severity == Severity::Error)
        .or_else(|| diagnostics.first());
    error.map_or_else(
        || "the watch does not check".to_owned(),
        |d| format!("{}: {}", d.code, d.message),
    )
}

fn buffer_diagnostic_json(diagnostic: &BufferDiagnostic) -> Value {
    json!({
        "code": diagnostic.code,
        "severity": match diagnostic.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Note => "info",
        },
        "message": diagnostic.message,
        "file": diagnostic.file,
        "start": [diagnostic.start.0, diagnostic.start.1],
        "end": [diagnostic.end.0, diagnostic.end.1],
    })
}
