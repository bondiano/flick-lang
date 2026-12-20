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
#[cfg(test)]
mod engine_tests;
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
mod source_watches;
#[cfg(test)]
mod source_watches_tests;
#[cfg(test)]
mod tests;
mod wire_value;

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
    fix_plan_json, handler_style_json, internal_error_json, js_outcome_fields, lower_vm_payload,
    memory_name_json,
};
use js_emit::{PhraseEmitKind, PreparedJs, prepare_js_phrase};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum EngineMode {
    Vm,
    Js,
    Both,
}

impl EngineMode {
    pub(super) fn parse(engine: &str) -> Result<Self, String> {
        match engine {
            "vm" => Ok(Self::Vm),
            "js" => Ok(Self::Js),
            "both" => Ok(Self::Both),
            _ => Err(format!(
                "invalid REPL engine `{engine}`: expected \"vm\", \"js\", or \"both\""
            )),
        }
    }

    pub(super) fn default_for_target() -> Self {
        #[cfg(target_arch = "wasm32")]
        {
            Self::Vm
        }
        #[cfg(not(target_arch = "wasm32"))]
        {
            Self::Both
        }
    }

    pub(super) const fn needs_vm(self) -> bool {
        matches!(self, Self::Vm | Self::Both)
    }

    pub(super) const fn needs_js(self) -> bool {
        matches!(self, Self::Js | Self::Both)
    }
}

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
    /// Monotonic counter for non-committing `:time` / `:alloc` JS chunks so
    /// repeated measurements never collide in the browser `linkCache`.
    measure_seq: u32,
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
        let mut session = CoreSession::with_target("vm");
        session.use_package_picker();
        Self {
            session,
            js_phrase_paths: Vec::new(),
            js_emitted_builtins: BTreeSet::new(),
            chunk_seq: 0,
            measure_seq: 0,
        }
    }

    /// Records built-in module names that were actually emitted by the JS
    /// backend and evaluated into the browser runtime (ignoring malformed JSON).
    pub fn confirm_js_builtins(&mut self, names_json: &str) {
        if let Ok(names) = serde_json::from_str::<Vec<String>>(names_json) {
            for name in names {
                self.js_emitted_builtins.insert(name);
            }
        }
    }

    /// Resets the session to its initial empty state, discarding all committed
    /// phrases, bindings, and emitted JS builtin tracking; its packages stay.
    pub fn reset(&mut self) {
        self.session = self.fresh_session();
        self.js_phrase_paths.clear();
        self.js_emitted_builtins.clear();
        self.chunk_seq = 0;
    }

    /// Drops the most recently committed phrase (or `:handle`/`:provide`/`:bg`
    /// command), returning `true` when a phrase was removed and `false` when
    /// the session was already empty.
    pub fn drop_last(&mut self) -> bool {
        let last_module = self.session.phrases().last().map(|p| p.module.clone());
        if !self.session.rollback_last() {
            return false;
        }
        if self
            .js_phrase_paths
            .last()
            .is_some_and(|(m, _)| Some(m) == last_module.as_ref())
        {
            self.js_phrase_paths.pop();
        }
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
    /// earlier phrases for the target's default engine (`"both"` on native,
    /// `"vm"` on `wasm32`).
    pub fn submit(&mut self, input: &str) -> String {
        self.submit_inner(input, EngineMode::default_for_target())
    }

    /// Submits one Flick phrase targeting the selected engine (`"vm" | "js" | "both"`).
    pub fn submit_with_engine(&mut self, input: &str, engine: &str) -> String {
        match EngineMode::parse(engine) {
            Ok(mode) => self.submit_inner(input, mode),
            Err(err) => internal_error_json(err).to_string(),
        }
    }

    /// Submits `:handle <expr>` for the target's default engine.
    pub fn submit_handle(&mut self, expr: &str) -> String {
        self.submit_handle_inner(expr, EngineMode::default_for_target())
    }

    /// Submits `:handle <expr>` for the selected engine (`"vm" | "js" | "both"`).
    pub fn submit_handle_with_engine(&mut self, expr: &str, engine: &str) -> String {
        match EngineMode::parse(engine) {
            Ok(mode) => self.submit_handle_inner(expr, mode),
            Err(err) => internal_error_json(err).to_string(),
        }
    }

    /// Submits `:provide <expr>` for the target's default engine.
    pub fn submit_provide(&mut self, expr: &str) -> String {
        self.submit_provide_inner(expr, EngineMode::default_for_target())
    }

    /// Submits `:provide <expr>` for the selected engine (`"vm" | "js" | "both"`).
    pub fn submit_provide_with_engine(&mut self, expr: &str, engine: &str) -> String {
        match EngineMode::parse(engine) {
            Ok(mode) => self.submit_provide_inner(expr, mode),
            Err(err) => internal_error_json(err).to_string(),
        }
    }

    /// Submits `:bg <expr>` for the target's default engine.
    pub fn submit_bg(&mut self, expr: &str) -> String {
        self.submit_bg_inner(expr, EngineMode::default_for_target())
    }

    /// Submits `:bg <expr>` for the selected engine (`"vm" | "js" | "both"`).
    pub fn submit_bg_with_engine(&mut self, expr: &str, engine: &str) -> String {
        match EngineMode::parse(engine) {
            Ok(mode) => self.submit_bg_inner(expr, mode),
            Err(err) => internal_error_json(err).to_string(),
        }
    }
}

impl ReplSession {
    fn submit_inner(&mut self, input: &str, mode: EngineMode) -> String {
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
        let vm_state = if mode.needs_vm() {
            match lower_vm_payload(&compilation, &vm_entries) {
                Ok(pair) => Some(pair),
                Err(err) => {
                    self.session.rollback_last();
                    return internal_error_json(format!("VM lowering failed: {err}")).to_string();
                }
            }
        } else {
            None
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
        let js_prepared = if mode.needs_js() {
            match self.emit_and_record_js(
                &compilation,
                phrase_index,
                &meta.module,
                emit_kind,
                meta.is_task,
                js_entry,
                meta.show_fn.as_deref(),
                binders,
            ) {
                Ok(prepared) => Some(prepared),
                Err(err) => {
                    self.session.rollback_last();
                    return internal_error_json(format!("JS emit failed: {err}")).to_string();
                }
            }
        } else {
            None
        };

        let vm_payload = vm_state.as_ref().map(|(cbor, root)| VmPayload {
            entries: &vm_entries,
            entry: vm_entry.as_ref(),
            show_entry: show_entry.as_ref(),
            root_layer: root.as_ref(),
            memory_ir_cbor_b64: cbor.as_deref(),
        });
        build_accepted_response(
            &self.session,
            &meta,
            &warnings,
            vm_payload.as_ref(),
            js_prepared.as_ref(),
        )
        .to_string()
    }

    fn submit_handle_inner(&mut self, expr: &str, mode: EngineMode) -> String {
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
            mode,
        )
    }

    fn submit_provide_inner(&mut self, expr: &str, mode: EngineMode) -> String {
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
            mode,
        )
    }

    fn submit_bg_inner(&mut self, expr: &str, mode: EngineMode) -> String {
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
            mode,
        )
    }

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

    #[expect(clippy::too_many_arguments, reason = "REPL JS emit helper")]
    fn emit_and_record_js(
        &mut self,
        compilation: &Compilation,
        phrase_index: usize,
        module: &str,
        kind: PhraseEmitKind,
        is_task: bool,
        entry: Option<&str>,
        show_entry: Option<&str>,
        binders: &[String],
    ) -> Result<PreparedJs, String> {
        let next_seq = self.chunk_seq + 1;
        let phrase_id = u32::try_from(phrase_index).unwrap_or(u32::MAX);
        let prepared = prepare_js_phrase(
            compilation,
            phrase_id,
            module,
            kind,
            is_task,
            entry,
            show_entry,
            binders,
            &self.js_phrase_paths,
            next_seq,
            &self.js_emitted_builtins,
        )?;
        self.chunk_seq = next_seq;
        match &prepared {
            #[cfg(not(target_arch = "wasm32"))]
            PreparedJs::Chunk(chunk) => {
                self.js_phrase_paths
                    .push((chunk.module.clone(), chunk.path.clone()));
                for builtin_name in &chunk.emitted_builtin_names {
                    self.js_emitted_builtins.insert(builtin_name.clone());
                }
            }
            #[cfg(target_arch = "wasm32")]
            PreparedJs::Request { module, path, .. } => {
                self.js_phrase_paths.push((module.clone(), path.clone()));
            }
        }
        Ok(prepared)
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
        mode: EngineMode,
    ) -> String {
        let phrase_index = self.session.phrases().len();
        let entry = MemoryName::new(module, global_name);
        let vm_json = if mode.needs_vm() {
            let (memory_ir_cbor_b64, root_layer) =
                match lower_vm_payload(compilation, slice::from_ref(&entry)) {
                    Ok(pair) => pair,
                    Err(err) => {
                        self.session.rollback_last();
                        return internal_error_json(format!("VM lowering failed: {err}"))
                            .to_string();
                    }
                };
            json!({
                "module": module,
                "entries": [memory_name_json(&entry)],
                "entry": memory_name_json(&entry),
                "root": root_layer.as_ref().map(memory_name_json),
                "memory_ir_cbor_b64": memory_ir_cbor_b64,
            })
        } else {
            Value::Null
        };
        let js_prepared = if mode.needs_js() {
            match self.emit_and_record_js(
                compilation,
                phrase_index,
                module,
                PhraseEmitKind::SessionCommand,
                is_task,
                Some(global_name),
                None,
                &[],
            ) {
                Ok(prepared) => Some(prepared),
                Err(err) => {
                    self.session.rollback_last();
                    return internal_error_json(format!("JS emit failed: {err}")).to_string();
                }
            }
        } else {
            None
        };
        let (js_json, js_request_json) = js_outcome_fields(js_prepared.as_ref());
        let warning_events = diagnostics_json(&self.session, warnings);
        json!({
            "ok": true,
            "command": command,
            "phrase": {
                "index": phrase_index,
                "module": module,
                "global_name": global_name,
                "meta": meta,
            },
            "diagnostics": warning_events,
            "vm": vm_json,
            "js": js_json,
            "js_request": js_request_json,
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
