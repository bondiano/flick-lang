//! Inspection commands (`:t`, `:k`, `:i`, `:browse`, `:doc`, `:fix`) and
//! pending-phrase IDE queries (`complete`, `hover`, `signature_help`,
//! `semantic_tokens`) on [`ReplSession`].

use std::slice;

use flick_core::build;
use flick_core::ir;
use flick_core::ir::memory::Name as MemoryName;
use flick_core::project::Compiled;
use flick_core::repl::{
    PrintOptions, PrintableValue, REPL_TOKEN_TYPES, SearchLimit, format_doc_sections,
    format_value_with_type, lower_compilation,
};
use flick_core::types::show_signature;
use serde::Deserialize;
use serde_json::{Value, json};
use wasm_bindgen::prelude::*;

use crate::utf16::{byte_offset, utf16_offset};

use super::ReplSession;
use super::compile::{
    AcceptedMeta, diagnostics_json, doc_links_json, encode_memory_ir_cbor_b64, fix_plan_json,
    internal_error_json, js_chunk_json, lower_vm_payload, memory_name_json,
};
use super::js_emit::{PhraseEmitKind, emit_js_phrase};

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
        match self.session.kind_of_type(ty) {
            Ok(kind) => self.inspect_ok(&kind.to_string()),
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
        let checked = match self.session.check_view(expr, None) {
            Ok(checked) => checked,
            Err(diagnostics) => return self.inspect_error(&diagnostics),
        };
        let modules = &checked.compilation.modules;
        let print_one = |module: &Compiled| {
            if opt {
                ir::print(&build::optimized(modules, module, false))
            } else {
                ir::print(&module.ir)
            }
        };
        let Some(view_module) = modules.iter().find(|m| m.name == checked.module) else {
            return json!({
                "ok": false,
                "message": format!("internal error: missing view module `{}`", checked.module),
            })
            .to_string();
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
        json!({
            "ok": true,
            "text": text,
            "links": [],
        })
        .to_string()
    }

    /// `:doc <name>` — returns `{ "ok": true, "text", "links", "sections" }`
    /// with `text` byte-identical to `flick repl --color never` and structured
    /// Markdown `sections` for rich web rendering, or `{ "ok": false, "diagnostics" }`.
    pub fn doc_of(&mut self, name: &str, width: Option<u32>) -> String {
        let mut options = PrintOptions::plain();
        if let Some(cols) = width {
            options = options.with_width(cols as usize);
        }
        match self.session.doc_sections(name) {
            Ok(sections) => {
                let text = format_doc_sections(&sections, &options);
                let links = doc_links_json(&text, &self.session.doc_links_for(&text));
                let sections_json: Vec<Value> = sections
                    .into_iter()
                    .map(|section| {
                        let header_links = doc_links_json(
                            &section.header,
                            &self.session.doc_links_for(&section.header),
                        );
                        json!({
                            "header": section.header,
                            "links": header_links,
                            "markdown": section.markdown,
                        })
                    })
                    .collect();
                json!({
                    "ok": true,
                    "text": text,
                    "links": links,
                    "sections": sections_json,
                })
                .to_string()
            }
            Err(diagnostics) => self.inspect_error(&diagnostics),
        }
    }

    /// Non-committing `:bc` compilation: checks and lowers `expr` against the
    /// live session under the `vm` target without mutating session state.
    pub fn compile_bytecode_view(&mut self, expr: &str, release: bool) -> String {
        let checked = match self.session.check_view(expr, None) {
            Ok(checked) => checked,
            Err(diagnostics) => return self.inspect_error(&diagnostics),
        };
        let Some(last_name) = checked.entry_names.last() else {
            return json!({
                "ok": false,
                "message": "phrase defines no value binding to disassemble",
            })
            .to_string();
        };
        let entries: Vec<MemoryName> = checked
            .entry_names
            .iter()
            .map(|name| MemoryName::new(&checked.module, name))
            .collect();
        let entry = MemoryName::new(&checked.module, last_name);
        let lowered = match lower_compilation(&checked.compilation, &entries, release) {
            Ok(lowered) => lowered,
            Err(err) => {
                return json!({
                    "ok": false,
                    "message": err,
                })
                .to_string();
            }
        };
        let cbor_b64 = match encode_memory_ir_cbor_b64(&lowered.program) {
            Ok(encoded) => encoded,
            Err(err) => {
                return json!({
                    "ok": false,
                    "message": err,
                })
                .to_string();
            }
        };
        let sig_links = checked.signature.as_deref().map_or_else(
            || Value::Array(Vec::new()),
            |sig| doc_links_json(sig, &self.session.doc_links_for(sig)),
        );
        json!({
            "ok": true,
            "module": checked.module,
            "expression": checked.expression,
            "is_task": checked.is_task,
            "signature": checked.signature,
            "signature_links": sig_links,
            "entry": memory_name_json(&entry),
            "root": lowered.root.as_ref().map(memory_name_json),
            "memory_ir_cbor_b64": cbor_b64,
        })
        .to_string()
    }

    /// Non-committing compilation for `:alloc` and `:time`: checks, lowers VM
    /// memory IR, and emits an ephemeral JS chunk for `expr`, then rolls back
    /// the phrase so session state and `it` are never mutated.
    pub fn compile_measure(&mut self, expr: &str) -> String {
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
            return json!({
                "ok": false,
                "message": "measurement commands require an expression, not a declaration",
            })
            .to_string();
        }

        let entry = MemoryName::new(&meta.module, "it");
        let (memory_ir_cbor_b64, root_layer) =
            match lower_vm_payload(&compilation, slice::from_ref(&entry)) {
                Ok(pair) => pair,
                Err(err) => {
                    self.session.rollback_last();
                    return json!({
                        "ok": false,
                        "message": format!("VM lowering failed: {err}"),
                    })
                    .to_string();
                }
            };

        let next_seq = self.chunk_seq + 1;
        let js_chunk = match emit_js_phrase(
            &compilation,
            &meta.module,
            PhraseEmitKind::Expression,
            meta.is_task,
            Some("it"),
            &[],
            &self.js_phrase_paths,
            next_seq,
            &self.js_emitted_builtins,
        ) {
            Ok(chunk) => {
                self.chunk_seq = next_seq;
                chunk
            }
            Err(err) => {
                self.session.rollback_last();
                return json!({
                    "ok": false,
                    "message": format!("JS emit failed: {err}"),
                })
                .to_string();
            }
        };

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
            "vm": {
                "module": meta.module,
                "entry": memory_name_json(&entry),
                "root": root_layer.as_ref().map(memory_name_json),
                "memory_ir_cbor_b64": memory_ir_cbor_b64,
            },
            "js": js_chunk_json(&js_chunk),
        })
        .to_string()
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
        let items: Vec<Value> = self
            .session
            .complete_pending(input, byte_offset(input, at), dotted)
            .into_iter()
            .map(|item| {
                json!({
                    "label": item.label,
                    "kind": item.kind,
                    "detail": item.detail,
                })
            })
            .collect();
        Value::Array(items).to_string()
    }

    /// `{ "text", "from", "to" }` for hovering at UTF-16 offset `at` inside the
    /// pending `input`, or `null` when nothing resolves there.
    #[must_use]
    pub fn hover(&self, input: &str, at: u32) -> String {
        self.session
            .hover_pending(input, byte_offset(input, at))
            .map_or(Value::Null, |(text, (start, end))| {
                json!({
                    "text": text,
                    "from": utf16_offset(input, start),
                    "to": utf16_offset(input, end),
                })
            })
            .to_string()
    }

    /// `{ "label", "params": [{ "from", "to" }], "active" }` for the call at
    /// UTF-16 offset `at` inside the pending `input`, or `null`.
    #[must_use]
    pub fn signature_help(&self, input: &str, at: u32) -> String {
        self.session
            .signature_help_pending(input, byte_offset(input, at))
            .map_or(Value::Null, |help| {
                let params: Vec<Value> = help
                    .params
                    .into_iter()
                    .map(|(start, end)| json!({ "from": start, "to": end }))
                    .collect();
                json!({
                    "label": help.label,
                    "params": params,
                    "active": help.active,
                })
            })
            .to_string()
    }

    /// `{ "types": [String], "tokens": [{ "from", "to", "type" }] }` for the
    /// pending `input` against the live session environment, with UTF-16
    /// offsets and coverage for REPL `:` commands and `let!`.
    #[must_use]
    pub fn semantic_tokens(&self, input: &str) -> String {
        let tokens: Vec<Value> = self
            .session
            .semantic_tokens_pending(input)
            .into_iter()
            .map(|(start, end, kind)| {
                json!({
                    "from": utf16_offset(input, start),
                    "to": utf16_offset(input, end),
                    "type": kind,
                })
            })
            .collect();
        json!({
            "types": REPL_TOKEN_TYPES,
            "tokens": tokens,
        })
        .to_string()
    }
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum WireValueJson {
    Unit,
    Bool {
        value: bool,
    },
    Number {
        text: String,
    },
    String {
        value: String,
    },
    List {
        items: Vec<WireValueJson>,
        #[serde(default)]
        truncated: usize,
    },
    Tuple {
        items: Vec<WireValueJson>,
    },
    Record {
        fields: Vec<(String, WireValueJson)>,
        #[serde(default)]
        truncated: usize,
    },
    Constructor {
        name: String,
        fields: Vec<WireValueJson>,
    },
    Function,
    Task,
    Ref {
        inner: Box<WireValueJson>,
    },
    Opaque {
        type_name: String,
    },
    Shown {
        text: String,
    },
    Cycle,
    Ellipsis,
}

impl WireValueJson {
    fn into_printable(self) -> PrintableValue {
        match self {
            Self::Unit => PrintableValue::Unit,
            Self::Bool { value } => PrintableValue::Bool(value),
            Self::Number { text } => PrintableValue::Number(text),
            Self::String { value } => PrintableValue::String(value),
            Self::List { items, truncated } => PrintableValue::List {
                items: items.into_iter().map(Self::into_printable).collect(),
                truncated,
            },
            Self::Tuple { items } => {
                PrintableValue::Tuple(items.into_iter().map(Self::into_printable).collect())
            }
            Self::Record { fields, truncated } => PrintableValue::Record {
                fields: fields
                    .into_iter()
                    .map(|(k, v)| (k, v.into_printable()))
                    .collect(),
                truncated,
            },
            Self::Constructor { name, fields } => PrintableValue::Constructor {
                name,
                fields: fields.into_iter().map(Self::into_printable).collect(),
            },
            Self::Function => PrintableValue::Function,
            Self::Task => PrintableValue::Task,
            Self::Ref { inner } => PrintableValue::Ref(Box::new(inner.into_printable())),
            Self::Opaque { type_name } => PrintableValue::Opaque(type_name),
            Self::Shown { text } => PrintableValue::Shown(text),
            Self::Cycle => PrintableValue::Cycle,
            Self::Ellipsis => PrintableValue::Ellipsis,
        }
    }
}

/// Formats a protocol `WireValue` JSON tree (produced by either `flick-vm-wasm`
/// or the browser `rt` JS worker) using `flick-core`'s exact `flick-pretty`
/// `value : Type` printer so both engines produce byte-identical output.
#[wasm_bindgen]
#[allow(clippy::needless_pass_by_value)]
pub fn format_repl_value(
    wire_value_json: &str,
    display_type: Option<String>,
    width: Option<u32>,
) -> Result<String, JsValue> {
    let wire: WireValueJson = serde_json::from_str(wire_value_json)
        .map_err(|err| JsValue::from_str(&format!("invalid WireValue JSON: {err}")))?;
    let printable = wire.into_printable();
    let mut options = PrintOptions::plain();
    if let Some(cols) = width {
        options = options.with_width(cols as usize);
    }
    Ok(format_value_with_type(
        &printable,
        display_type.as_deref(),
        &options,
    ))
}
