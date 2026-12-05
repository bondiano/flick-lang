//! `wasm-bindgen` REPL session binding over [`flick_core::repl::Session`].
//!
//! Compiles phrases incrementally as synthetic modules (`Repl.P<n>`) against
//! earlier phrases, returning either diagnostics (with safe-fix metadata) or
//! both lowered counted memory IR (for `flick-vm-wasm`) and an emitted `rt`
//! JavaScript ESM chunk (for the browser JS worker engine). Also exposes input
//! completeness classification, `:t`/`:k`/`:i`/`:browse`/`:doc` with clickable
//! `:doc` link spans, `:fix` previews, pending-phrase IDE queries, `drop_last`,
//! and `reset`.

mod compile;
mod debug;
mod js_emit;
#[cfg(test)]
mod measure_tests;
#[cfg(test)]
mod persistent_spread_tests;
#[cfg(test)]
mod phrase_kinds_tests;
mod queries;
mod session_state;
#[cfg(test)]
mod session_state_tests;
#[cfg(test)]
mod tests;

use std::collections::BTreeSet;
use std::slice;

use flick_core::diagnostics::Diagnostic;
use flick_core::ir::memory::Name as MemoryName;
use flick_core::project::Compilation;
use flick_core::repl::{
    LetBang, PhraseCompleteness, Session as CoreSession, classify_phrase, continuation_indent,
};
use flick_core::types::show_signature;
use serde_json::{Value, json};
use wasm_bindgen::prelude::*;

use crate::utf16::byte_offset;

use compile::{
    AcceptedMeta, VmPayload, build_accepted_response, diagnostics_json, doc_links_json,
    fix_plan_json, handler_style_json, internal_error_json, js_chunk_json, lower_vm_payload,
    memory_name_json,
};
use js_emit::{PhraseEmitKind, emit_js_phrase};

/// Persistent browser REPL session over [`flick_core::repl::Session`].
#[wasm_bindgen]
pub struct ReplSession {
    session: CoreSession,
    /// Committed JS phrase module paths in commit order (`(module, path)`).
    js_phrase_paths: Vec<(String, String)>,
    /// Built-in modules already emitted for the JS session (cleared on `reset`).
    js_emitted_builtins: BTreeSet<String>,
    /// Monotonic chunk counter so re-submitted phrases get distinct ES module paths.
    chunk_seq: u64,
}

impl Default for ReplSession {
    fn default() -> Self {
        Self::new()
    }
}

#[wasm_bindgen]
impl ReplSession {
    /// Creates an empty REPL session targeting the shared VM/browser prelude.
    #[wasm_bindgen(constructor)]
    #[must_use]
    pub fn new() -> Self {
        Self {
            session: CoreSession::with_target("vm"),
            js_phrase_paths: Vec::new(),
            js_emitted_builtins: BTreeSet::new(),
            chunk_seq: 0,
        }
    }

    /// Resets the session to its initial empty state, discarding all committed
    /// phrases, bindings, and emitted JS builtin tracking.
    pub fn reset(&mut self) {
        self.session = CoreSession::with_target("vm");
        self.js_phrase_paths.clear();
        self.js_emitted_builtins.clear();
        self.chunk_seq = 0;
    }

    /// Drops the most recently committed phrase (or `:handle`/`:provide`/`:bg`
    /// command), returning `true` when a phrase was removed and `false` when
    /// the session was already empty.
    pub fn drop_last(&mut self) -> bool {
        if !self.session.rollback_last() {
            return false;
        }
        self.js_phrase_paths.pop();
        true
    }

    /// Number of committed phrases currently live in this session.
    #[must_use]
    pub fn phrase_count(&self) -> u32 {
        u32::try_from(self.session.phrases().len()).unwrap_or(u32::MAX)
    }

    /// Classifies `input` for multi-line editing:
    /// `{ "status": "complete" | "incomplete", "indent": String }`.
    #[must_use]
    pub fn classify(&self, input: &str) -> String {
        let status = match classify_phrase(input) {
            PhraseCompleteness::Complete => "complete",
            PhraseCompleteness::Incomplete => "incomplete",
        };
        let indent = continuation_indent(input, input.len());
        json!({
            "status": status,
            "indent": indent,
        })
        .to_string()
    }

    /// Computes leading continuation indentation when Enter is pressed at
    /// UTF-16 offset `at` inside `input`.
    #[must_use]
    pub fn continuation_indent(&self, input: &str, at: u32) -> String {
        let byte = byte_offset(input, at) as usize;
        continuation_indent(input, byte)
    }

    /// Submits one Flick phrase (declaration, expression, or `let!`) against
    /// earlier phrases.
    ///
    /// Returns either `{ "ok": false, "diagnostics": [...], "fix": ... }` or
    /// `{ "ok": true, "phrase": {...}, "diagnostics": [...], "vm": {...}, "js": {...} }`.
    pub fn submit(&mut self, input: &str) -> String {
        let phrase_index = self.session.phrases().len() + 1;
        let accepted = match self.session.enter(input) {
            Ok(accepted) => accepted,
            Err(diagnostics) => {
                let events = diagnostics_json(&self.session, &diagnostics);
                let fix = self.session.plan_last_fix().map(|p| fix_plan_json(&p));
                return json!({
                    "ok": false,
                    "diagnostics": events,
                    "fix": fix,
                })
                .to_string();
            }
        };

        let (meta, own_value_entries, warnings, compilation) =
            AcceptedMeta::extract(accepted, phrase_index);

        if let Some(lost) = self
            .session
            .check_uses_lost_binding(&compilation, &meta.module)
        {
            self.session.rollback_last();
            return internal_error_json(lost.diagnostic_message()).to_string();
        }

        let (vm_entries, vm_entry, show_entry) = plan_vm_entries(
            &meta.module,
            meta.expression,
            meta.show_fn.as_deref(),
            meta.let_bang.as_ref(),
            own_value_entries,
        );
        let (memory_ir_cbor_b64, root_layer) = match lower_vm_payload(&compilation, &vm_entries) {
            Ok(pair) => pair,
            Err(err) => {
                self.session.rollback_last();
                return internal_error_json(format!("VM lowering failed: {err}")).to_string();
            }
        };

        let (emit_kind, js_entry, binders) = if let Some(plan) = meta.let_bang.as_ref() {
            (
                PhraseEmitKind::LetBang,
                Some(plan.rhs_binding.as_str()),
                plan.binders.as_slice(),
            )
        } else if meta.expression {
            (PhraseEmitKind::Expression, Some("it"), &[][..])
        } else {
            (PhraseEmitKind::Declaration, None, &[][..])
        };
        let js_chunk = match self.emit_and_record_js(
            &compilation,
            &meta.module,
            emit_kind,
            meta.is_task,
            js_entry,
            binders,
        ) {
            Ok(chunk) => chunk,
            Err(err) => {
                self.session.rollback_last();
                return internal_error_json(format!("JS emit failed: {err}")).to_string();
            }
        };

        build_accepted_response(
            &self.session,
            &meta,
            &warnings,
            &VmPayload {
                entries: &vm_entries,
                entry: vm_entry.as_ref(),
                show_entry: show_entry.as_ref(),
                root_layer: root_layer.as_ref(),
                memory_ir_cbor_b64: memory_ir_cbor_b64.as_deref(),
            },
            &js_chunk,
        )
        .to_string()
    }

    /// Submits `:handle <expr>` and returns either diagnostics or compiled VM
    /// and JS payloads plus handled effects and handler calling convention.
    pub fn submit_handle(&mut self, expr: &str) -> String {
        let accepted = match self.session.enter_handle(expr) {
            Ok(accepted) => accepted,
            Err(diagnostics) => return self.inspect_error(&diagnostics),
        };
        let module = accepted.phrase.module.clone();
        let global_name = accepted.global_name;
        let handled_effects = accepted.handled_effects;
        let style = accepted.style;
        let warnings = accepted.diagnostics;
        let compilation = accepted.compilation;
        self.finish_command_phrase(
            "handle",
            &module,
            &global_name,
            false,
            &compilation,
            &warnings,
            &json!({
                "handled_effects": handled_effects,
                "style": handler_style_json(style),
            }),
        )
    }

    /// Submits `:provide <expr>` and returns either diagnostics or compiled VM
    /// and JS payloads plus provided services.
    pub fn submit_provide(&mut self, expr: &str) -> String {
        let accepted = match self.session.enter_provide(expr) {
            Ok(accepted) => accepted,
            Err(diagnostics) => return self.inspect_error(&diagnostics),
        };
        let module = accepted.phrase.module.clone();
        let global_name = accepted.global_name;
        let provided_services = accepted.provided_services;
        let warnings = accepted.diagnostics;
        let compilation = accepted.compilation;
        self.finish_command_phrase(
            "provide",
            &module,
            &global_name,
            false,
            &compilation,
            &warnings,
            &json!({
                "provided_services": provided_services,
            }),
        )
    }

    /// Submits `:bg <expr>` and returns either diagnostics or compiled VM and
    /// JS payloads plus task type/effect metadata.
    pub fn submit_bg(&mut self, expr: &str) -> String {
        let accepted = match self.session.enter_bg(expr) {
            Ok(accepted) => accepted,
            Err(diagnostics) => return self.inspect_error(&diagnostics),
        };
        let module = accepted.phrase.module.clone();
        let global_name = accepted.global_name;
        let effects = accepted.effects;
        let ok_type = accepted.ok_type.as_ref().map(show_signature);
        let err_type = accepted.err_type.as_ref().map(show_signature);
        let warnings = accepted.diagnostics;
        let compilation = accepted.compilation;
        self.finish_command_phrase(
            "bg",
            &module,
            &global_name,
            true,
            &compilation,
            &warnings,
            &json!({
                "effects": effects,
                "ok_type": ok_type,
                "err_type": err_type,
            }),
        )
    }
}

impl ReplSession {
    pub(super) fn inspect_ok(&self, text: &str) -> String {
        let links = doc_links_json(text, &self.session.doc_links_for(text));
        json!({
            "ok": true,
            "text": text,
            "links": links,
        })
        .to_string()
    }

    pub(super) fn inspect_error(&self, diagnostics: &[Diagnostic]) -> String {
        json!({
            "ok": false,
            "diagnostics": diagnostics_json(&self.session, diagnostics),
        })
        .to_string()
    }

    fn emit_and_record_js(
        &mut self,
        compilation: &Compilation,
        module: &str,
        kind: PhraseEmitKind,
        is_task: bool,
        entry: Option<&str>,
        binders: &[String],
    ) -> Result<js_emit::EmittedJsChunk, String> {
        let next_seq = self.chunk_seq + 1;
        let js_chunk = emit_js_phrase(
            compilation,
            module,
            kind,
            is_task,
            entry,
            binders,
            &self.js_phrase_paths,
            next_seq,
            &self.js_emitted_builtins,
        )?;
        self.chunk_seq = next_seq;
        self.js_phrase_paths
            .push((js_chunk.module.clone(), js_chunk.path.clone()));
        for builtin_name in &js_chunk.emitted_builtin_names {
            self.js_emitted_builtins.insert(builtin_name.clone());
        }
        Ok(js_chunk)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "session command compilation payload"
    )]
    fn finish_command_phrase(
        &mut self,
        command: &str,
        module: &str,
        global_name: &str,
        is_task: bool,
        compilation: &Compilation,
        warnings: &[Diagnostic],
        meta: &Value,
    ) -> String {
        let entry = MemoryName::new(module, global_name);
        let (memory_ir_cbor_b64, root_layer) =
            match lower_vm_payload(compilation, slice::from_ref(&entry)) {
                Ok(pair) => pair,
                Err(err) => {
                    self.session.rollback_last();
                    return internal_error_json(format!("VM lowering failed: {err}")).to_string();
                }
            };
        let js_chunk = match self.emit_and_record_js(
            compilation,
            module,
            PhraseEmitKind::SessionCommand,
            is_task,
            Some(global_name),
            &[],
        ) {
            Ok(chunk) => chunk,
            Err(err) => {
                self.session.rollback_last();
                return internal_error_json(format!("JS emit failed: {err}")).to_string();
            }
        };
        let warning_events = diagnostics_json(&self.session, warnings);
        json!({
            "ok": true,
            "command": command,
            "phrase": {
                "index": self.session.phrases().len(),
                "module": module,
                "global_name": global_name,
                "meta": meta,
            },
            "diagnostics": warning_events,
            "vm": {
                "module": module,
                "entries": [memory_name_json(&entry)],
                "entry": memory_name_json(&entry),
                "root": root_layer.as_ref().map(memory_name_json),
                "memory_ir_cbor_b64": memory_ir_cbor_b64,
            },
            "js": js_chunk_json(&js_chunk),
        })
        .to_string()
    }
}

fn plan_vm_entries(
    module: &str,
    expression: bool,
    show_fn: Option<&str>,
    let_bang: Option<&LetBang>,
    own_value_entries: Vec<MemoryName>,
) -> (Vec<MemoryName>, Option<MemoryName>, Option<MemoryName>) {
    if let Some(plan) = let_bang {
        let rhs = MemoryName::new(module, &plan.rhs_binding);
        let mut entries = vec![rhs.clone()];
        for binder in &plan.binders {
            entries.push(MemoryName::new(module, binder));
        }
        (entries, Some(rhs), None)
    } else if expression {
        let entry = MemoryName::new(module, "it");
        let show = show_fn.map(|n| MemoryName::new(module, n));
        let mut entries = vec![entry.clone()];
        if let Some(show_name) = show.as_ref() {
            entries.push(show_name.clone());
        }
        (entries, Some(entry), show)
    } else {
        (own_value_entries, None, None)
    }
}
