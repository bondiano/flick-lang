//! Serialization helpers for REPL diagnostics, `:fix` plans, `:doc` link spans,
//! VM memory IR CBOR payloads, and JS chunk metadata.

use flick_core::diagnostics::render::json_events;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::iface::{Decl, Export, Namespace};
use flick_core::ir::memory::{self, Name as MemoryName};
use flick_core::project::Compilation;
use flick_core::repl::{
    Accepted, DocLink, FixPlan, HandlerStyle, LetBang, Session as CoreSession, TypePrintContext,
    collapse_repeated_notes, format_fix_diff, format_fix_report, lower_compilation,
    prepare_builtin,
};
use flick_core::source::SourceMap;
use flick_core::types::{Elem, Row, Type, show_signature, show_type};
use serde_json::{Map, Value, json};
use wasm_bindgen::prelude::*;

use crate::component::base64_encode;
use crate::utf16::{Utf16Cursor, positions_in_sources};

use super::ReplSession;
#[cfg(not(target_arch = "wasm32"))]
use super::js_emit::EmittedJsChunk;
use super::js_emit::PreparedJs;

#[wasm_bindgen]
impl ReplSession {
    /// Lowers built-in module `step` of those every phrase reaches, so the
    /// first phrase answers as fast as later ones; false past the last. They
    /// are shared by every session, whose phrases stay as they were.
    pub fn prepare(step: usize) -> bool {
        prepare_builtin(step)
    }
}

/// Encodes `diagnostics` in `flick check --diagnostics json` event format with
/// UTF-16 `from`, `to`, and `at` offsets against `session.sources()`.
pub(super) fn diagnostics_json(session: &CoreSession, diagnostics: &[Diagnostic]) -> Value {
    let collapsed = collapse_repeated_notes(diagnostics);
    let mut events =
        serde_json::to_value(json_events(session.sources(), &collapsed).collect::<Vec<_>>())
            .expect("REPL diagnostic events serialize");
    positions_in_sources(session.sources(), &mut events);
    events
}

/// Builds a synthetic single-diagnostic error payload for internal lowering or
/// JS emission failures.
pub(super) fn internal_error_json(message: String) -> Value {
    let diag = Diagnostic::new(codes::P013, Severity::Error, message);
    let sources = SourceMap::default();
    let events = serde_json::to_value(json_events(&sources, &[diag]).collect::<Vec<_>>())
        .expect("internal error diagnostic serializes");
    json!({
        "ok": false,
        "diagnostics": events,
        "fix": null,
    })
}

/// Serializes a [`FixPlan`] for `:fix` buttons and diff previews.
pub(super) fn fix_plan_json(plan: &FixPlan) -> Value {
    let diff = plan
        .rewritten
        .as_deref()
        .map(|rewritten| format_fix_diff(&plan.original, rewritten, false));
    let unsafe_fixes: Vec<Value> = plan
        .unsafe_fixes
        .iter()
        .map(|note| json!({ "code": note.code, "message": note.message }))
        .collect();
    json!({
        "original": plan.original,
        "rewritten": plan.rewritten,
        "applied_safe": plan.applied_safe,
        "unsafe_fixes": unsafe_fixes,
        "diff": diff,
        "report": format_fix_report(plan, false),
    })
}

/// Converts UTF-8 byte [`DocLink`] spans in `text` to UTF-16 JSON objects.
pub(super) fn doc_links_json(text: &str, links: &[DocLink]) -> Value {
    let mut cursor = Utf16Cursor::new(text);
    let items: Vec<Value> = links
        .iter()
        .map(|link| {
            json!({
                "from": cursor.offset(link.start),
                "to": cursor.offset(link.end),
                "target": link.target,
                "kind": link.kind.as_str(),
            })
        })
        .collect();
    Value::Array(items)
}

/// Serializes one committed export summary for phrase metadata.
pub(super) fn export_summary_json(export: &Export) -> Value {
    let namespace = match export.entity.namespace {
        Namespace::Value => "value",
        Namespace::Type => "type",
        Namespace::Constructor => "constructor",
    };
    let decl = match export.decl {
        Decl::Let => "let",
        Decl::Foreign => "foreign",
        Decl::Blocked => "blocked",
        Decl::Method => "method",
        Decl::Constructor => "constructor",
        Decl::Adt => "type",
        Decl::Alias => "alias",
        Decl::Opaque => "opaque",
        Decl::Abstract => "abstract",
        Decl::Error => "error",
        Decl::Class => "class",
        Decl::Service => "service",
        Decl::Kind => "kind",
        Decl::KindMember => "kind_member",
        Decl::ModuleType => "module_type",
        Decl::TypeLet => "type_let",
    };
    json!({
        "name": export.entity.name,
        "module": export.entity.module,
        "namespace": namespace,
        "decl": decl,
        "signature": export.scheme.as_ref().map(show_signature),
    })
}

pub(super) fn memory_name_json(name: &MemoryName) -> Value {
    json!({
        "module": name.module,
        "name": name.name,
    })
}

/// Lowers `entries` from `compilation` to counted memory IR and returns
/// `(cbor_b64, root_layer)`. Returns `(None, None)` when `entries` is empty.
pub(super) fn lower_vm_payload(
    compilation: &Compilation,
    entries: &[MemoryName],
) -> Result<(Option<String>, Option<MemoryName>), String> {
    if entries.is_empty() {
        return Ok((None, None));
    }
    let lowered = lower_compilation(compilation, entries, false).map_err(|err| err.to_string())?;
    let cbor_b64 = encode_memory_ir_cbor_b64(&lowered.program)?;
    Ok((Some(cbor_b64), lowered.root))
}

pub(super) fn encode_memory_ir_cbor_b64(program: &memory::Program) -> Result<String, String> {
    let mut buf = Vec::new();
    ciborium::into_writer(program, &mut buf)
        .map_err(|err| format!("failed to serialize memory IR to CBOR: {err}"))?;
    Ok(base64_encode(&buf))
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn js_chunk_json(chunk: &EmittedJsChunk) -> Value {
    json!({
        "module": chunk.module,
        "path": chunk.path,
        "code": chunk.code,
        "imports": chunk.imports,
        "entry_symbol": chunk.entry_symbol,
        "builtins": chunk.builtins,
    })
}

pub(super) fn js_outcome_fields(js: Option<&PreparedJs>) -> (Value, Value) {
    match js {
        None => (Value::Null, Value::Null),
        #[cfg(not(target_arch = "wasm32"))]
        Some(PreparedJs::Chunk(chunk)) => (js_chunk_json(chunk), Value::Null),
        #[cfg(target_arch = "wasm32")]
        Some(PreparedJs::Request { request, .. }) => (Value::Null, request.clone()),
    }
}

pub(super) fn let_bang_vm_json(module: &str, plan: &LetBang) -> Value {
    let rhs = MemoryName::new(module, &plan.rhs_binding);
    let val = MemoryName::new(module, &plan.val_binding);
    let binders: Vec<Value> = plan
        .binders
        .iter()
        .map(|name| memory_name_json(&MemoryName::new(module, name)))
        .collect();
    json!({
        "rhs_entry": memory_name_json(&rhs),
        "val_entry": memory_name_json(&val),
        "binder_entries": binders,
    })
}

pub(super) fn handler_style_json(style: HandlerStyle) -> Value {
    match style {
        HandlerStyle::Thunk { returns_task } => json!({
            "kind": "thunk",
            "returns_task": returns_task,
        }),
        HandlerStyle::Task { returns_task } => json!({
            "kind": "task",
            "returns_task": returns_task,
        }),
    }
}

pub(super) struct AcceptedMeta {
    pub(super) phrase_index: usize,
    pub(super) module: String,
    pub(super) expression: bool,
    pub(super) is_task: bool,
    pub(super) value_type: Option<String>,
    pub(super) ok_type: Option<String>,
    pub(super) err_type: Option<String>,
    pub(super) display_type: Option<String>,
    pub(super) type_descriptor: Option<Value>,
    pub(super) effects: Vec<String>,
    pub(super) show_fn: Option<String>,
    pub(super) names: Vec<Value>,
    pub(super) let_bang: Option<LetBang>,
    pub(super) let_bang_binder_types: Vec<(String, Value)>,
}

impl AcceptedMeta {
    pub(super) fn extract(
        accepted: Accepted<'_>,
        phrase_index: usize,
    ) -> (Self, Vec<MemoryName>, Vec<Diagnostic>, Compilation) {
        let module = accepted.phrase.module.clone();
        let type_ctx = accepted.type_print_context();
        let value_type = accepted.value_type.as_ref().map(show_signature);
        let ok_type = accepted.ok_type.as_ref().map(show_signature);
        let err_type = accepted.err_type.as_ref().map(show_signature);
        let display_ty = if accepted.is_task {
            accepted.ok_type.as_ref().or(accepted.value_type.as_ref())
        } else {
            accepted.value_type.as_ref()
        };
        let display_type = if accepted.is_task {
            ok_type.clone().or_else(|| value_type.clone())
        } else {
            value_type.clone()
        };
        let type_descriptor =
            display_ty.map(|ty| type_descriptor_json(ty, accepted.err_type.as_ref(), &type_ctx));
        let own_value_entries = accepted.phrase.value_globals();
        let let_bang_binder_types = accepted.let_bang.as_ref().map_or_default(|plan| {
            plan.binders
                .iter()
                .filter_map(|binder| {
                    let exp = accepted.phrase.names.iter().find(|e| {
                        e.entity.module == module
                            && e.entity.namespace == Namespace::Value
                            && e.entity.name == *binder
                    })?;
                    let ty = exp.scheme.as_ref()?;
                    Some((binder.clone(), type_descriptor_json(ty, None, &type_ctx)))
                })
                .collect()
        });
        let names = accepted
            .phrase
            .names
            .iter()
            .map(export_summary_json)
            .collect();
        let meta = Self {
            phrase_index,
            module,
            expression: accepted.expression,
            is_task: accepted.is_task,
            value_type,
            ok_type,
            err_type,
            display_type,
            type_descriptor,
            effects: accepted.effects,
            show_fn: accepted.show_fn,
            names,
            let_bang: accepted.let_bang,
            let_bang_binder_types,
        };
        (
            meta,
            own_value_entries,
            accepted.diagnostics,
            accepted.compilation,
        )
    }
}

pub(super) fn type_descriptor_json(
    ty: &Type,
    err_type: Option<&Type>,
    ctx: &TypePrintContext,
) -> Value {
    json!({
        "display": show_type(ty),
        "opaque_name": ctx.opaque_type_name(ty),
        "is_function": matches!(ctx.normalize(ty), Type::Fun { .. }),
        "error_display": err_type.map(show_type),
        "shape": type_to_shape_json(ty, ctx, 0),
    })
}

#[inline(never)]
fn shape_obj(kind: &str, extra: Option<(&str, Value)>) -> Value {
    let mut map = Map::with_capacity(usize::from(extra.is_some()) + 1);
    map.insert("kind".to_owned(), Value::String(kind.to_owned()));
    if let Some((k, v)) = extra {
        map.insert(k.to_owned(), v);
    }
    Value::Object(map)
}

fn type_to_shape_json(ty: &Type, ctx: &TypePrintContext, depth: usize) -> Value {
    if depth >= 16 {
        return shape_obj("dynamic", None);
    }
    if let Some(name) = ctx.opaque_type_name(ty) {
        return shape_obj("opaque", Some(("name", Value::String(name))));
    }
    let norm = ctx.normalize(ty);
    if matches!(norm, Type::Fun { .. }) {
        return shape_obj("function", None);
    }
    if let Some(elem) = ctx.list_elem_type(&norm) {
        return shape_obj(
            "list",
            Some(("elem", type_to_shape_json(&elem, ctx, depth + 1))),
        );
    }
    if let Some(inner) = ctx.ref_inner_type(&norm) {
        return shape_obj(
            "ref",
            Some(("inner", type_to_shape_json(&inner, ctx, depth + 1))),
        );
    }
    if let Some(items) = ctx.tuple_elem_types(&norm) {
        let encoded: Vec<Value> = items
            .iter()
            .map(|t| type_to_shape_json(t, ctx, depth + 1))
            .collect();
        return shape_obj("tuple", Some(("items", Value::Array(encoded))));
    }
    if let Type::Record(row) = &norm {
        let mut fields = Vec::new();
        collect_row_field_shapes(row, ctx, depth + 1, &mut fields);
        return shape_obj("record", Some(("fields", Value::Array(fields))));
    }
    let (head, args) = norm.spine();
    if let Type::Con { name, .. } = head {
        if args.len() == 3 && (name == "Eff" || name == "Task") {
            return shape_obj("task", None);
        }
        let kind = match name.as_str() {
            "Int64" => Some("int64"),
            "UInt64" => Some("uint64"),
            "BigInt" => Some("bigint"),
            "Float" | "Float32" => Some("float"),
            _ => None,
        };
        if let Some(kind) = kind {
            return shape_obj(kind, None);
        }
    }
    shape_obj("dynamic", None)
}

fn collect_row_field_shapes(row: &Row, ctx: &TypePrintContext, depth: usize, out: &mut Vec<Value>) {
    for (elem, ty) in &row.entries {
        if let Elem::Named(name) = elem {
            out.push(Value::Array(vec![
                Value::String(name.clone()),
                type_to_shape_json(ty, ctx, depth),
            ]));
        }
    }
    if let Some(tail) = &row.tail
        && let Type::Row(inner) = ctx.normalize(tail)
    {
        collect_row_field_shapes(&inner, ctx, depth, out);
    }
}

pub(super) struct VmPayload<'a> {
    pub(super) entries: &'a [MemoryName],
    pub(super) entry: Option<&'a MemoryName>,
    pub(super) show_entry: Option<&'a MemoryName>,
    pub(super) root_layer: Option<&'a MemoryName>,
    pub(super) memory_ir_cbor_b64: Option<&'a str>,
}

pub(super) fn build_accepted_response(
    session: &CoreSession,
    meta: &AcceptedMeta,
    warnings: &[Diagnostic],
    vm: Option<&VmPayload<'_>>,
    js: Option<&PreparedJs>,
) -> Value {
    let type_links = meta.display_type.as_deref().map_or_else(
        || Value::Array(Vec::new()),
        |ty| doc_links_json(ty, &session.doc_links_for(ty)),
    );
    let warning_events = diagnostics_json(session, warnings);
    let vm_json = vm.map_or(Value::Null, |vm| {
        let vm_entries_json: Vec<Value> = vm.entries.iter().map(memory_name_json).collect();
        json!({
            "module": meta.module,
            "entries": vm_entries_json,
            "entry": vm.entry.map(memory_name_json),
            "show_entry": vm.show_entry.map(memory_name_json),
            "root": vm.root_layer.map(memory_name_json),
            "memory_ir_cbor_b64": vm.memory_ir_cbor_b64,
            "let_bang": meta.let_bang.as_ref().map(|plan| let_bang_vm_json(&meta.module, plan)),
        })
    });
    let (js_json, js_request_json) = js_outcome_fields(js);

    json!({
        "ok": true,
        "phrase": {
            "index": meta.phrase_index,
            "module": meta.module,
            "expression": meta.expression,
            "is_task": meta.is_task,
            "value_type": meta.value_type,
            "ok_type": meta.ok_type,
            "err_type": meta.err_type,
            "display_type": meta.display_type,
            "type_descriptor": meta.type_descriptor,
            "type_links": type_links,
            "effects": meta.effects,
            "show_fn": meta.show_fn,
            "names": meta.names,
            "let_bang": meta.let_bang.as_ref().map(|plan| json!({
                "rhs_binding": plan.rhs_binding,
                "val_binding": plan.val_binding,
                "binders": plan.binders,
                "binder_types": meta
                    .let_bang_binder_types
                    .iter()
                    .map(|(name, desc)| json!({ "name": name, "type_descriptor": desc }))
                    .collect::<Vec<_>>(),
            })),
        },
        "diagnostics": warning_events,
        "vm": vm_json,
        "js": js_json,
        "js_request": js_request_json,
    })
}
