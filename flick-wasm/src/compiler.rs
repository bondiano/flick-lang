//! What a session builds and answers for the editor of the playground: the
//! request to the JavaScript backend and the check of its reply, the modules
//! for Wasm and for the VM, hovers and completions.

use std::collections::BTreeMap;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ide::Ide;
use flick_core::types::EvalBudget;
use serde_json::Value;
use wasm_bindgen::prelude::*;

use crate::component::{self, ComponentReply, PrepareReply};
use crate::session_support::{Emitted, has_errors, kind};
use crate::utf16::byte_offset;
use crate::{Session, ide, vm_build};

#[wasm_bindgen]
impl Session {
    /// Prepares a `flick:backend@0.1.0` `BuildRequest` and packed binary blob
    /// for the pinned official `flick/js` component.
    ///
    /// Returns either `{ "status": "done", "emitted": <Emitted> }` when the
    /// frontend already failed, or `{ "status": "ready", "pin", "request",
    /// "program_range", "input_ranges" }` to dispatch with [`Self::take_prepared_blob`]
    /// to the isolated backend worker.
    pub fn prepare_emit(&self, profile: &str, include_declarations: bool) -> String {
        let mut emitted = self.emitted_mut();
        let Emitted {
            analysis, sources, ..
        } = &mut *emitted;
        match component::prepare(profile, include_declarations, analysis, sources) {
            Ok(prepared) => {
                let mut wire_request = prepared.request.clone();
                let program_len = wire_request.program.len();
                let total_input_len: usize = prepared.inputs.values().map(Vec::len).sum();
                let mut blob = Vec::with_capacity(program_len + total_input_len);
                blob.extend_from_slice(&wire_request.program);
                wire_request.program.clear();
                let mut input_ranges = BTreeMap::new();
                for (id, bytes) in &prepared.inputs {
                    let offset = blob.len();
                    blob.extend_from_slice(bytes);
                    input_ranges.insert(id.clone(), [offset, bytes.len()]);
                }
                let reply = PrepareReply::Ready {
                    pin: prepared.request.backend.clone(),
                    request: Box::new(wire_request),
                    program_range: [0, program_len],
                    input_ranges,
                };
                *self.prepared_blob.borrow_mut() = Some(blob);
                *self.prepared.borrow_mut() = Some(Box::new(prepared));
                serde_json::to_string(&reply).expect("prepare reply serializes")
            }
            Err((diagnostics, dts_diagnostics)) => {
                *self.prepared.borrow_mut() = None;
                *self.prepared_blob.borrow_mut() = None;
                let mut out = Self::empty_output();
                out["diagnostics"] = self.diagnostics(sources, &diagnostics);
                out["dts_diagnostics"] = self.diagnostics(sources, &dts_diagnostics);
                serde_json::to_string(&PrepareReply::Done { emitted: out })
                    .expect("prepare error reply serializes")
            }
        }
    }

    /// Returns and clears the packed binary `program` + declared inputs blob
    /// from the most recent `"ready"` [`Self::prepare_emit`] call.
    pub fn take_prepared_blob(&self) -> Vec<u8> {
        self.prepared_blob.borrow_mut().take().unwrap_or_default()
    }

    /// Prepares a `flick:backend@0.1.0` `BuildRequest` and packed binary blob
    /// for the pinned official `flick/native` (`wasm32`) backend carrying a
    /// validated `#2526` `TypedMemoryProgram` projection (`#2538`).
    pub fn prepare_wasm_export(&self, profile: &str) -> String {
        let mut emitted = self.emitted_mut();
        let Emitted {
            analysis, sources, ..
        } = &mut *emitted;
        let (reply_json, state) =
            component::prepare_wasm_export_json(profile, analysis, sources, |s, d| {
                self.diagnostics(s, d)
            });
        let (prepared, blob) = match state {
            Some((p, b)) => (Some(Box::new(p)), Some(b)),
            None => (None, None),
        };
        *self.prepared_wasm.borrow_mut() = prepared;
        *self.prepared_wasm_blob.borrow_mut() = blob;
        reply_json
    }

    /// Returns and clears the packed binary blob from the most recent `"ready"`
    /// [`Self::prepare_wasm_export`] call.
    pub fn take_prepared_wasm_blob(&self) -> Vec<u8> {
        self.prepared_wasm_blob
            .borrow_mut()
            .take()
            .unwrap_or_default()
    }

    /// Lowers the current module for whole-program Flick VM execution (`#2541`).
    pub fn build_vm(&mut self, profile: &str, mode: &str) -> String {
        self.prepared_vm_blob = None;
        let (reply_json, blob) = {
            let emitted = self.emitted_mut();
            vm_build::build_vm_json(
                profile,
                mode,
                &emitted.analysis,
                &emitted.sources,
                |s, d| self.diagnostics(s, d),
            )
        };
        self.prepared_vm_blob = blob;
        reply_json
    }

    /// Returns and clears the CBOR `memory::Program` blob from [`Self::build_vm`].
    pub fn take_prepared_vm_blob(&mut self) -> Vec<u8> {
        self.prepared_vm_blob.take().unwrap_or_default()
    }

    /// Validates a narrow binary/IR `flick:backend@0.1.0` reply returned by the
    /// isolated browser Wasm export worker (`#2538`).
    pub fn finish_wasm_export_with_bytes(
        &self,
        profile: &str,
        result_json: &str,
        artifact_blob: &[u8],
    ) -> String {
        let prepared = self.prepared_wasm.borrow_mut().take();
        *self.prepared_wasm_blob.borrow_mut() = None;
        let emitted = self.emitted_mut();
        component::finish_wasm_export_json(
            prepared.as_deref(),
            profile,
            result_json,
            artifact_blob,
            |d| self.diagnostics(&emitted.sources, d),
        )
    }

    /// Validates the `flick:backend@0.1.0` `BuildResult` (or error diagnostics)
    /// returned by the isolated backend worker, slicing artifact bytes from
    /// `artifact_blob` when `artifact_ranges` is present, and builds the
    /// playground `Emitted` JSON payload with UTF-16 editor positions.
    pub fn finish_emit_with_bytes(
        &self,
        profile: &str,
        include_declarations: bool,
        result_json: &str,
        artifact_blob: &[u8],
    ) -> String {
        let prepared = self.prepared.borrow_mut().take();
        *self.prepared_blob.borrow_mut() = None;
        let emitted = self.emitted_mut();
        let sources = &emitted.sources;
        let analysis = &emitted.analysis;
        let Some(prepared) = prepared else {
            let mut out = Self::empty_output();
            let diag = Diagnostic::new(
                codes::P013,
                Severity::Error,
                "finish_emit called without a matching prepare_emit",
            );
            out["diagnostics"] = self.diagnostics(sources, &[diag]);
            out["dts_diagnostics"] = Value::Array(Vec::new());
            return out.to_string();
        };
        if prepared.profile != profile || prepared.include_declarations != include_declarations {
            let mut out = Self::empty_output();
            let diag = Diagnostic::new(
                codes::P013,
                Severity::Error,
                "finish_emit profile or declaration options differ from prepare_emit",
            );
            out["diagnostics"] = self.diagnostics(sources, &[diag]);
            out["dts_diagnostics"] = Value::Array(Vec::new());
            return out.to_string();
        }
        let reply = match ComponentReply::from_json_str(result_json) {
            Ok(reply) => reply,
            Err(error) => ComponentReply::TransportError {
                message: format!("invalid backend worker reply JSON: {error}"),
            },
        };
        let (artifacts, diagnostics) = component::finish(&prepared, reply, artifact_blob);
        let mut out = if has_errors(&diagnostics) {
            Self::empty_output()
        } else {
            Self::output(artifacts, include_declarations, analysis)
        };
        out["diagnostics"] = self.diagnostics(sources, &diagnostics);
        out["dts_diagnostics"] = self.diagnostics(sources, &prepared.dts_diagnostics);
        out.to_string()
    }

    /// Validates the `flick:backend@0.1.0` `BuildResult` (or error diagnostics)
    /// returned by the isolated backend worker and builds the playground
    /// `Emitted` JSON payload with UTF-16 editor positions.
    pub fn finish_emit(
        &self,
        profile: &str,
        include_declarations: bool,
        result_json: &str,
    ) -> String {
        self.finish_emit_with_bytes(profile, include_declarations, result_json, &[])
    }

    /// `{ "js", "dts", "files", "entry", "diagnostics", "dts_diagnostics" }`
    /// for the last analysed module as `flick build --profile <profile>
    /// --declarations` writes it. On native targets, drives the exact same
    /// `prepare_emit` -> `flick/js` component contract -> `finish_emit` path.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn emit(&self, profile: &str) -> String {
        self.emit_via_component(profile, false)
    }

    /// The normal emit plus declaration files for resolving re-exported signatures.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn emit_declarations(&self, profile: &str) -> String {
        self.emit_via_component(profile, true)
    }

    /// `{ "text", "from", "to" }`: what hovering at the UTF-16 offset `at`
    /// shows, as Markdown, and the range it is about; `null` for nothing.
    pub fn hover(&self, at: u32) -> String {
        self.hover_with_budget(at, EvalBudget::INTERACTIVE.steps)
    }

    /// [`Session::hover`] with an explicit interactive reduction step budget.
    pub fn hover_with_budget(&self, at: u32, max_steps: u32) -> String {
        let Some(file) = self.file() else {
            return "null".to_owned();
        };
        let ide = Ide {
            analysis: &self.analysis,
            sources: &self.sources,
        };
        let budget = EvalBudget {
            steps: max_steps,
            ..EvalBudget::INTERACTIVE
        };
        ide.hover_with_options(file, byte_offset(&self.text, at), budget, None)
            .ok()
            .flatten()
            .map_or_else(
                || "null".to_owned(),
                |(text, (start, end))| ide::hover_json(&self.text, &text, start, end),
            )
    }

    /// A JSON array of `{ "label", "kind", "detail" }`: what may stand at the
    /// UTF-16 offset `at`; `dotted` when a `.` was just typed.
    pub fn complete(&self, at: u32, dotted: bool) -> String {
        let Some(file) = self.file() else {
            return "[]".to_owned();
        };
        let ide = Ide {
            analysis: &self.analysis,
            sources: &self.sources,
        };
        let items: Vec<ide::CompletionObj> = ide
            .complete(file, byte_offset(&self.text, at), dotted)
            .into_iter()
            .map(|c| ide::CompletionObj {
                label: c.label,
                kind: kind(c.kind),
                detail: c.detail,
            })
            .collect();
        serde_json::to_string(&items).unwrap_or_default()
    }
}
