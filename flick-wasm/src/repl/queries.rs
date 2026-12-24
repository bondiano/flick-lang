//! Inspection commands (`:t`, `:k`, `:i`, `:browse`, `:doc`, `:fix`) and
//! pending-phrase IDE queries (`complete`, `hover`, `signature_help`,
//! `semantic_tokens`) on [`ReplSession`].

use std::slice;

#[cfg(not(target_arch = "wasm32"))]
use flick_core::build;
use flick_core::ir;
use flick_core::ir::memory::Name as MemoryName;
use flick_core::project::Compiled;
use flick_core::repl::{
    PrintOptions, REPL_TOKEN_TYPES, SearchLimit, format_doc_sections, lower_compilation,
};
use flick_core::types::show_signature;
use serde::Serialize;
use serde_json::{Value, json};
use wasm_bindgen::prelude::*;

use crate::ide::{
    CompletionObj, SemanticToken, hover_json, semantic_tokens_json, signature_help_json,
};
use crate::utf16::{Utf16Cursor, byte_offset};

use super::compile::{
    AcceptedMeta, diagnostics_json, doc_links_json, encode_memory_ir_cbor_b64, fix_plan_json,
    internal_error_json, js_outcome_fields, lower_vm_payload, memory_name_json,
};
use super::debug::fail_message;
use super::js_emit::{PhraseEmitKind, prepare_js_phrase};
use super::{EngineMode, ReplSession};

#[wasm_bindgen]
impl ReplSession {
    /// `:t <expr>` — returns `{ "ok": true, "text", "links" }` with text
    /// byte-identical to `flick repl`, or `{ "ok": false, "diagnostics" }`.
    pub fn type_of(&mut self, expr: &str) -> String {
        match self.session.type_of_expr(expr) {
            Ok(ty) => self.inspect_ok(&show_signature(&ty)),
            Err(diagnostics) => self.inspect_error(&diagnostics),
        }
    }

    /// `:k <type>` — returns `{ "ok": true, "text", "links" }` with text
    /// byte-identical to `flick repl`, or `{ "ok": false, "diagnostics" }`.
    pub fn kind_of(&mut self, ty: &str) -> String {
        match self.session.kind_report(ty) {
            Ok(text) => self.inspect_ok(&text),
            Err(diagnostics) => self.inspect_error(&diagnostics),
        }
    }

    /// `:i <name>` — returns `{ "ok": true, "text", "links" }` with text
    /// byte-identical to `flick repl`, or `{ "ok": false, "diagnostics" }`.
    pub fn info_of(&mut self, name: &str) -> String {
        match self.session.info_of(name) {
            Ok(text) => self.inspect_ok(&text),
            Err(diagnostics) => self.inspect_error(&diagnostics),
        }
    }

    /// `:browse [Module]` — returns `{ "ok": true, "text", "links" }` with text
    /// byte-identical to `flick repl`, or `{ "ok": false, "diagnostics" }`.
    pub fn browse(&mut self, module: &str) -> String {
        match self.session.browse_module(module) {
            Ok(text) => self.inspect_ok(&text),
            Err(diagnostics) => self.inspect_error(&diagnostics),
        }
    }

    /// `:ls [prefix]` — returns `{ "ok": true, "text", "links" }` listing
    /// visible names in scope, narrowed by optional module or name prefix.
    #[must_use]
    pub fn list_scope(&self, query: &str) -> String {
        let text = self.session.list_scope(query);
        self.inspect_ok(&text)
    }

    /// `:search [--all] <query>` — searches functions by type signature or
    /// name, returning `{ "ok": true, "text", "links" }` or diagnostics.
    pub fn search(&mut self, query: &str, all: bool) -> String {
        let limit = if all {
            SearchLimit::All
        } else {
            SearchLimit::Default
        };
        match self.session.search_formatted(query, limit) {
            Ok(text) => self.inspect_ok(&text),
            Err(diagnostics) => self.inspect_error(&diagnostics),
        }
    }

    /// Non-committing `:ir [--opt] [--all] <phrase>` view against the live
    /// session without mutating session state.
    pub fn view_ir(&mut self, expr: &str, opt: bool, all: bool) -> String {
        #[cfg(target_arch = "wasm32")]
        if opt {
            return fail_message(":ir --opt is not available in the browser REPL");
        }
        let checked = match self.session.check_view(expr, None) {
            Ok(checked) => checked,
            Err(diagnostics) => return self.inspect_error(&diagnostics),
        };
        let modules = &checked.compilation.modules;
        let print_one = |module: &Compiled| {
            #[cfg(not(target_arch = "wasm32"))]
            if opt {
                return ir::print(&build::optimized(modules, module, false));
            }
            let _ = opt;
            ir::print(&module.ir)
        };
        let Some(view_module) = modules.iter().find(|m| m.name == checked.module) else {
            return fail_message(&format!(
                "internal error: missing view module `{}`",
                checked.module
            ));
        };
        let phrase_ir = print_one(view_module);
        let session_modules: Vec<_> = modules
            .iter()
            .filter(|m| m.name != checked.module)
            .collect();
        let text = if session_modules.is_empty() {
            phrase_ir
        } else if all {
            let mut out = String::new();
            for module in session_modules {
                out.push_str(&print_one(module));
                out.push('\n');
            }
            out.push_str(&phrase_ir);
            out
        } else {
            let folded_lines: usize = session_modules
                .iter()
                .map(|m| print_one(m).lines().count())
                .sum();
            let noun = if folded_lines == 1 { "line" } else { "lines" };
            format!("… {folded_lines} {noun} of session code\n{phrase_ir}")
        };
        let text_json = serde_json::to_string(&text).unwrap_or_default();
        format!(r#"{{"ok":true,"text":{text_json},"links":[]}}"#)
    }

    /// `:doc <name>` — returns `{ "ok": true, "text", "links", "sections" }`
    /// with `text` byte-identical to `flick repl --color never` and structured
    /// Markdown `sections` for rich web rendering, or `{ "ok": false, "diagnostics" }`.
    pub fn doc_of(&mut self, name: &str, width: Option<u32>) -> String {
        #[derive(Serialize)]
        struct SectionObj {
            header: String,
            links: Value,
            markdown: Option<String>,
        }
        #[derive(Serialize)]
        struct DocObj {
            ok: bool,
            text: String,
            links: Value,
            sections: Vec<SectionObj>,
        }
        let mut options = PrintOptions::plain();
        if let Some(cols) = width {
            options = options.with_width(cols as usize);
        }
        match self.session.doc_sections(name) {
            Ok(sections) => {
                let text = format_doc_sections(&sections, &options);
                let links = doc_links_json(&text, &self.session.doc_links_for(&text));
                let sections_out: Vec<SectionObj> = sections
                    .into_iter()
                    .map(|section| {
                        let header_links = doc_links_json(
                            &section.header,
                            &self.session.doc_links_for(&section.header),
                        );
                        SectionObj {
                            header: section.header,
                            links: header_links,
                            markdown: section.markdown,
                        }
                    })
                    .collect();
                serde_json::to_string(&DocObj {
                    ok: true,
                    text,
                    links,
                    sections: sections_out,
                })
                .unwrap_or_default()
            }
            Err(diagnostics) => self.inspect_error(&diagnostics),
        }
    }

    /// Non-committing `:bc` compilation: checks and lowers `expr` against the
    /// live session under the `vm` target without mutating session state.
    pub fn compile_bytecode_view(&mut self, expr: &str, release: bool) -> String {
        #[derive(Serialize)]
        struct BcViewObj {
            ok: bool,
            module: String,
            expression: bool,
            is_task: bool,
            signature: Option<String>,
            signature_links: Value,
            entry: Value,
            root: Option<Value>,
            memory_ir_cbor_b64: String,
        }
        let checked = match self.session.check_view(expr, None) {
            Ok(checked) => checked,
            Err(diagnostics) => return self.inspect_error(&diagnostics),
        };
        let Some(last_name) = checked.entry_names.last() else {
            return fail_message("phrase defines no value binding to disassemble");
        };
        let entries: Vec<MemoryName> = checked
            .entry_names
            .iter()
            .map(|name| MemoryName::new(&checked.module, name))
            .collect();
        let entry = MemoryName::new(&checked.module, last_name);
        let lowered = match lower_compilation(&checked.compilation, &entries, release) {
            Ok(lowered) => lowered,
            Err(err) => return fail_message(&err.to_string()),
        };
        let cbor_b64 = match encode_memory_ir_cbor_b64(&lowered.program) {
            Ok(encoded) => encoded,
            Err(err) => return fail_message(&err),
        };
        let sig_links = checked.signature.as_deref().map_or_else(
            || Value::Array(Vec::new()),
            |sig| doc_links_json(sig, &self.session.doc_links_for(sig)),
        );
        serde_json::to_string(&BcViewObj {
            ok: true,
            module: checked.module,
            expression: checked.expression,
            is_task: checked.is_task,
            signature: checked.signature,
            signature_links: sig_links,
            entry: memory_name_json(&entry),
            root: lowered.root.as_ref().map(memory_name_json),
            memory_ir_cbor_b64: cbor_b64,
        })
        .unwrap_or_default()
    }

    /// Non-committing compilation for `:alloc` and `:time`: checks and compiles
    /// `expr` for the default target(s), then rolls back the phrase so session
    /// state and `it` are never mutated.
    pub fn compile_measure(&mut self, expr: &str) -> String {
        self.compile_measure_inner(expr, EngineMode::default_for_target())
    }

    /// Non-committing compilation for `:alloc` and `:time` selecting the active
    /// target (`"vm" | "js" | "both"`), rolling back the phrase immediately.
    pub fn compile_measure_with_engine(&mut self, expr: &str, engine: &str) -> String {
        match EngineMode::parse(engine) {
            Ok(mode) => self.compile_measure_inner(expr, mode),
            Err(err) => internal_error_json(err).to_string(),
        }
    }

    /// Returns the `:fix` plan for the most recent failed phrase as JSON, or
    /// `null` when there is no pending failed phrase.
    #[must_use]
    pub fn preview_fix(&self) -> String {
        self.session
            .plan_last_fix()
            .map_or(Value::Null, |plan| fix_plan_json(&plan))
            .to_string()
    }

    /// Completes identifiers, fields, earlier phrase declarations, `let!`, or
    /// REPL `:` commands at UTF-16 offset `at` inside the pending `input`.
    #[must_use]
    pub fn complete(&self, input: &str, at: u32, dotted: bool) -> String {
        let items: Vec<CompletionObj> = self
            .session
            .complete_pending(input, byte_offset(input, at), dotted)
            .into_iter()
            .map(|item| CompletionObj {
                label: item.label,
                kind: item.kind,
                detail: item.detail,
            })
            .collect();
        serde_json::to_string(&items).unwrap_or_default()
    }

    /// `{ "text", "from", "to" }` for hovering at UTF-16 offset `at` inside the
    /// pending `input`, or `null` when nothing resolves there.
    #[must_use]
    pub fn hover(&self, input: &str, at: u32) -> String {
        self.session
            .hover_pending(input, byte_offset(input, at))
            .map_or_else(
                || "null".to_owned(),
                |(text, (start, end))| hover_json(input, &text, start, end),
            )
    }

    /// `{ "label", "params": [{ "from", "to" }], "active" }` for the call at
    /// UTF-16 offset `at` inside the pending `input`, or `null`.
    #[must_use]
    pub fn signature_help(&self, input: &str, at: u32) -> String {
        self.session
            .signature_help_pending(input, byte_offset(input, at))
            .map_or_else(
                || "null".to_owned(),
                |help| signature_help_json(help.label, help.params, help.active),
            )
    }

    /// `{ "types": [String], "tokens": [{ "from", "to", "type" }] }` for the
    /// pending `input` against the live session environment, with UTF-16
    /// offsets and coverage for REPL `:` commands and `let!`.
    #[must_use]
    pub fn semantic_tokens(&self, input: &str) -> String {
        let mut cursor = Utf16Cursor::new(input);
        let tokens: Vec<SemanticToken> = self
            .session
            .semantic_tokens_pending(input)
            .into_iter()
            .map(|(start, end, kind)| SemanticToken {
                from: cursor.offset(start),
                to: cursor.offset(end),
                kind,
            })
            .collect();
        semantic_tokens_json(&REPL_TOKEN_TYPES, tokens)
    }
}

impl ReplSession {
    fn compile_measure_inner(&mut self, expr: &str, mode: EngineMode) -> String {
        let phrase_index = self.session.phrases().len() + 1;
        let accepted = match self.session.enter(expr) {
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

        let (meta, _own_value_entries, _warnings, compilation) =
            AcceptedMeta::extract(accepted, phrase_index);

        if let Some(lost) = self
            .session
            .check_uses_lost_binding(&compilation, &meta.module)
        {
            self.session.rollback_last();
            return internal_error_json(lost.diagnostic_message()).to_string();
        }

        if !meta.expression || meta.let_bang.is_some() {
            self.session.rollback_last();
            return fail_message("measurement commands require an expression, not a declaration");
        }

        let entry = MemoryName::new(&meta.module, "it");
        let vm_json = if mode.needs_vm() {
            let (memory_ir_cbor_b64, root_layer) =
                match lower_vm_payload(&compilation, slice::from_ref(&entry)) {
                    Ok(pair) => pair,
                    Err(err) => {
                        self.session.rollback_last();
                        return fail_message(&format!("VM lowering failed: {err}"));
                    }
                };
            json!({
                "module": meta.module,
                "entry": memory_name_json(&entry),
                "root": root_layer.as_ref().map(memory_name_json),
                "memory_ir_cbor_b64": memory_ir_cbor_b64,
            })
        } else {
            Value::Null
        };

        let js_prepared = if mode.needs_js() {
            self.measure_seq = self.measure_seq.wrapping_add(1);
            let next_seq = u64::from(0x8000_0000_u32.wrapping_add(self.measure_seq));
            let phrase_id = u32::try_from(phrase_index).unwrap_or(u32::MAX);
            match prepare_js_phrase(
                &compilation,
                phrase_id,
                &meta.module,
                PhraseEmitKind::Expression,
                meta.is_task,
                Some("it"),
                meta.show_fn.as_deref(),
                &[],
                &self.js_phrase_paths,
                next_seq,
                &self.js_emitted_builtins,
            ) {
                Ok(prepared) => Some(prepared),
                Err(err) => {
                    self.session.rollback_last();
                    return fail_message(&format!("JS emit failed: {err}"));
                }
            }
        } else {
            None
        };
        let (js_json, js_request_json) = js_outcome_fields(js_prepared.as_ref());

        let type_links = meta.display_type.as_deref().map_or_else(
            || Value::Array(Vec::new()),
            |ty| doc_links_json(ty, &self.session.doc_links_for(ty)),
        );
        self.session.rollback_last();

        json!({
            "ok": true,
            "phrase": {
                "module": meta.module,
                "is_task": meta.is_task,
                "display_type": meta.display_type,
                "err_type": meta.err_type,
                "type_descriptor": meta.type_descriptor,
                "type_links": type_links,
            },
            "vm": vm_json,
            "js": js_json,
            "js_request": js_request_json,
        })
        .to_string()
    }
}
