//! JSON-RPC request handlers and file/region span mapping for `flick-repl/0.1` (`#1023`).

use std::collections::BTreeMap;
use std::fs;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, mpsc};

use flick_core::repl::{SearchLimit, split_fl_declarations};
use serde_json::{Value, json};

use super::PROTOCOL_VERSION;
use super::hub::broadcast;
use crate::lsp::protocol;
use crate::repl::engine::{EngineResponse, ReplEngine, StructuredDiag};

const MAX_OUTPUT_CHUNK_BYTES: usize = 64 * 1024;
pub(super) const ERR_INVALID_PARAMS: i64 = -32602;
pub(super) const ERR_METHOD_NOT_FOUND: i64 = -32601;

pub(crate) struct OriginSpan {
    pub(crate) file: String,
    pub(crate) range: Value,
    pub(crate) full_text: Option<String>,
    pub(crate) base_offset: u32,
}

pub(super) fn handle_describe<E: ReplEngine>(engine: &E) -> Value {
    json!({
        "protocol": PROTOCOL_VERSION,
        "version": env!("CARGO_PKG_VERSION"),
        "backend": engine.backend_name(),
        "backends": engine.list_backends(),
        "capabilities": {
            "eval": true,
            "evalBuffer": true,
            "complete": true,
            "typeAt": true,
            "hover": true,
            "inspect": true,
            "interrupt": true,
            "restart": true,
            "setBackend": true,
            "history": true,
            "shutdown": true,
        }
    })
}

pub(super) fn handle_eval<E: ReplEngine>(
    engine: &mut E,
    params: &Value,
    interrupt: &Arc<AtomicBool>,
    clients: &Arc<Mutex<BTreeMap<u64, mpsc::Sender<Value>>>>,
) -> Result<Value, (i64, String)> {
    let (phrase, origin) = extract_eval_source(params)?;
    broadcast(clients, "state", &json!({ "status": "busy" }));
    interrupt.store(false, Ordering::Release);
    let response = eval_phrase_or_command(engine, &phrase, Arc::clone(interrupt));
    interrupt.store(false, Ordering::Release);
    broadcast(clients, "state", &json!({ "status": "idle" }));
    Ok(format_eval_response(
        engine,
        &phrase,
        origin.as_ref(),
        response,
        clients,
    ))
}

fn eval_phrase_or_command<E: ReplEngine>(
    engine: &mut E,
    phrase: &str,
    interrupt: Arc<AtomicBool>,
) -> EngineResponse {
    let trimmed = phrase.trim();
    if let Some(rest) = trimmed.strip_prefix(":handle ") {
        engine.handle(rest.trim(), interrupt)
    } else if let Some(rest) = trimmed.strip_prefix(":provide ") {
        engine.provide(rest.trim(), interrupt)
    } else {
        engine.eval(trimmed, interrupt)
    }
}

pub(super) fn handle_eval_buffer<E: ReplEngine>(
    engine: &mut E,
    params: &Value,
    interrupt: &Arc<AtomicBool>,
    clients: &Arc<Mutex<BTreeMap<u64, mpsc::Sender<Value>>>>,
) -> Result<Value, (i64, String)> {
    let file = params
        .get("file")
        .and_then(Value::as_str)
        .map(ToOwned::to_owned);
    let text = if let Some(t) = params.get("text").and_then(Value::as_str) {
        t.to_owned()
    } else {
        let Some(path) = file.as_deref() else {
            return Err((
                ERR_INVALID_PARAMS,
                "`evalBuffer` requires `file` or `text`".to_owned(),
            ));
        };
        fs::read_to_string(path).map_err(|err| {
            (
                ERR_INVALID_PARAMS,
                format!("failed to read `{path}`: {err}"),
            )
        })?
    };
    let decls = split_fl_declarations(&text).map_err(|err| (ERR_INVALID_PARAMS, err))?;
    broadcast(clients, "state", &json!({ "status": "busy" }));
    let mut evaluated = 0usize;
    let mut all_diags: Vec<Value> = Vec::new();
    let mut search_from = 0usize;
    let mut all_ok = true;

    for decl in &decls {
        let base_off = text[search_from..]
            .find(decl.as_str())
            .map_or(search_from, |rel| search_from + rel);
        let end_off = base_off + decl.len();
        search_from = end_off;
        let origin = file.as_ref().map(|f| OriginSpan {
            file: f.clone(),
            range: protocol::range(
                &text,
                u32::try_from(base_off).unwrap_or(u32::MAX),
                u32::try_from(end_off).unwrap_or(u32::MAX),
            ),
            full_text: Some(text.clone()),
            base_offset: u32::try_from(base_off).unwrap_or(u32::MAX),
        });
        interrupt.store(false, Ordering::Release);
        let resp = engine.eval(decl, Arc::clone(interrupt));
        interrupt.store(false, Ordering::Release);
        match resp {
            EngineResponse::Output { stdout, .. } => {
                emit_output(clients, &stdout);
                evaluated += 1;
            }
            EngineResponse::Interrupted { stdout } => {
                emit_output(clients, &stdout);
                all_ok = false;
                break;
            }
            EngineResponse::Error { stdout, message }
            | EngineResponse::TypedError { stdout, message }
            | EngineResponse::UnhandledEffect {
                stdout,
                hint: message,
                ..
            } => {
                emit_output(clients, &stdout);
                let diags = collect_diagnostics(engine, decl, origin.as_ref(), &message);
                all_diags.extend(diags);
                all_ok = false;
            }
        }
    }
    broadcast(clients, "state", &json!({ "status": "idle" }));
    if !all_diags.is_empty() {
        broadcast(
            clients,
            "diagnostics",
            &json!({ "file": file, "diagnostics": all_diags }),
        );
    }
    Ok(json!({
        "ok": all_ok,
        "evaluated": evaluated,
        "file": file,
        "diagnostics": all_diags,
    }))
}

pub(super) fn handle_complete<E: ReplEngine>(
    engine: &E,
    params: &Value,
) -> Result<Value, (i64, String)> {
    let text = params
        .get("text")
        .and_then(Value::as_str)
        .ok_or_else(|| (ERR_INVALID_PARAMS, "`complete` requires `text`".to_owned()))?;
    let at = resolve_cursor_offset(text, params);
    let items: Vec<Value> = engine
        .complete_pending(text, at)
        .into_iter()
        .map(|item| {
            json!({
                "label": item.label,
                "kind": item.kind,
                "detail": item.detail,
            })
        })
        .collect();
    Ok(json!({ "items": items }))
}

pub(super) fn handle_type_at<E: ReplEngine>(
    engine: &E,
    params: &Value,
) -> Result<Value, (i64, String)> {
    let file = params.get("file").and_then(Value::as_str);
    let text = if let Some(t) = params.get("text").and_then(Value::as_str) {
        t.to_owned()
    } else {
        let Some(path) = file else {
            return Err((
                ERR_INVALID_PARAMS,
                "`typeAt` requires `text` or `file`".to_owned(),
            ));
        };
        fs::read_to_string(path).map_err(|err| {
            (
                ERR_INVALID_PARAMS,
                format!("failed to read `{path}`: {err}"),
            )
        })?
    };
    let at = resolve_cursor_offset(&text, params);
    match engine.hover_pending(&text, at) {
        Some((contents, (start, end))) => Ok(json!({
            "found": true,
            "contents": contents,
            "range": protocol::range(&text, start, end),
            "file": file,
        })),
        None => Ok(json!({ "found": false, "file": file })),
    }
}

pub(super) fn handle_inspect<E: ReplEngine>(
    engine: &mut E,
    params: &Value,
) -> Result<Value, (i64, String)> {
    let kind = params
        .get("kind")
        .and_then(Value::as_str)
        .ok_or_else(|| (ERR_INVALID_PARAMS, "`inspect` requires `kind`".to_owned()))?;
    let target = params.get("target").and_then(Value::as_str).unwrap_or("");
    let resp = match kind {
        "type" | ":t" | ":type" => engine.type_of(target),
        "kind" | ":k" | ":kind" => engine.kind_of(target),
        "info" | ":i" | ":info" => engine.info_of(target),
        "browse" | ":browse" | ":b" => engine.browse(target),
        "doc" | ":doc" => engine.doc_of(target),
        "search" | ":search" => {
            let limit = if params.get("all").and_then(Value::as_bool).unwrap_or(false) {
                SearchLimit::All
            } else {
                SearchLimit::Default
            };
            engine.search(target, limit)
        }
        other => {
            return Err((
                ERR_INVALID_PARAMS,
                format!("unknown inspect kind `{other}`"),
            ));
        }
    };
    Ok(match resp {
        EngineResponse::Output { stdout, result } => json!({
            "ok": true,
            "output": result.unwrap_or_default(),
            "stdout": stdout,
        }),
        EngineResponse::Error { stdout, message }
        | EngineResponse::TypedError { stdout, message }
        | EngineResponse::UnhandledEffect {
            stdout,
            hint: message,
            ..
        } => json!({ "ok": false, "error": message, "stdout": stdout }),
        EngineResponse::Interrupted { stdout } => {
            json!({ "ok": false, "interrupted": true, "stdout": stdout })
        }
    })
}

pub(super) fn handle_restart<E: ReplEngine>(
    engine: &mut E,
    clients: &Arc<Mutex<BTreeMap<u64, mpsc::Sender<Value>>>>,
) -> Value {
    let resp = engine.restart();
    let lost = engine.lost_binding_names();
    let notices = engine.replay_notices().to_vec();
    let backend = engine.backend_name().to_owned();
    let (ok, summary, error) = unpack_lifecycle_response(resp);
    broadcast(
        clients,
        "state",
        &json!({
            "status": "restarted",
            "backend": backend,
            "lostBindings": lost,
            "summary": summary,
            "notices": notices,
        }),
    );
    json!({
        "ok": ok,
        "backend": backend,
        "summary": summary,
        "lostBindings": lost,
        "notices": notices,
        "error": error,
    })
}

pub(super) fn handle_set_backend<E: ReplEngine>(
    engine: &mut E,
    params: &Value,
    clients: &Arc<Mutex<BTreeMap<u64, mpsc::Sender<Value>>>>,
) -> Result<Value, (i64, String)> {
    let name = params
        .get("backend")
        .or_else(|| params.get("name"))
        .and_then(Value::as_str)
        .ok_or_else(|| {
            (
                ERR_INVALID_PARAMS,
                "`setBackend` requires `backend` name".to_owned(),
            )
        })?;
    let resp = engine.switch_backend(name);
    let lost = engine.lost_binding_names();
    let notices = engine.replay_notices().to_vec();
    let backend = engine.backend_name().to_owned();
    let (ok, summary, error) = unpack_lifecycle_response(resp);
    if ok {
        broadcast(
            clients,
            "state",
            &json!({
                "status": "restarted",
                "backend": backend,
                "lostBindings": lost,
                "summary": summary,
                "notices": notices,
            }),
        );
    }
    Ok(json!({
        "ok": ok,
        "backend": backend,
        "summary": summary,
        "lostBindings": lost,
        "notices": notices,
        "error": error,
    }))
}

fn unpack_lifecycle_response(resp: EngineResponse) -> (bool, String, Option<String>) {
    match resp {
        EngineResponse::Output { result, .. } => (true, result.unwrap_or_default(), None),
        EngineResponse::Error { message, .. }
        | EngineResponse::TypedError { message, .. }
        | EngineResponse::UnhandledEffect { hint: message, .. } => {
            (false, String::new(), Some(message))
        }
        EngineResponse::Interrupted { .. } => {
            (false, String::new(), Some("interrupted".to_owned()))
        }
    }
}

pub(super) fn handle_history<E: ReplEngine>(engine: &E, params: &Value) -> Value {
    let mut entries = engine.session_history();
    if let Some(limit) = params.get("limit").and_then(Value::as_u64) {
        let limit = usize::try_from(limit).unwrap_or(usize::MAX);
        if entries.len() > limit {
            entries = entries.split_off(entries.len() - limit);
        }
    }
    let list: Vec<Value> = entries
        .into_iter()
        .map(|(id, source)| json!({ "id": id, "source": source }))
        .collect();
    json!({ "entries": list })
}

pub(crate) fn extract_eval_source(
    params: &Value,
) -> Result<(String, Option<OriginSpan>), (i64, String)> {
    let file = params.get("file").and_then(Value::as_str);
    let range = params.get("range").filter(|v| v.is_object());
    let text = params.get("text").and_then(Value::as_str);

    if let (Some(file), Some(range)) = (file, range) {
        if let Some(explicit_text) = text {
            return Ok((
                explicit_text.to_owned(),
                Some(OriginSpan {
                    file: file.to_owned(),
                    range: range.clone(),
                    full_text: None,
                    base_offset: 0,
                }),
            ));
        }
        let full = fs::read_to_string(file).map_err(|err| {
            (
                ERR_INVALID_PARAMS,
                format!("failed to read `{file}`: {err}"),
            )
        })?;
        let start = protocol::offset(&full, &range["start"]) as usize;
        let end = protocol::offset(&full, &range["end"]) as usize;
        let clamped_start = start.min(full.len());
        let clamped_end = end.clamp(clamped_start, full.len());
        let slice = full[clamped_start..clamped_end].to_owned();
        return Ok((
            slice,
            Some(OriginSpan {
                file: file.to_owned(),
                range: range.clone(),
                full_text: Some(full),
                base_offset: u32::try_from(clamped_start).unwrap_or(u32::MAX),
            }),
        ));
    }

    if let Some(text) = text {
        let origin = file.map(|f| OriginSpan {
            file: f.to_owned(),
            range: protocol::range(text, 0, u32::try_from(text.len()).unwrap_or(u32::MAX)),
            full_text: Some(text.to_owned()),
            base_offset: 0,
        });
        return Ok((text.to_owned(), origin));
    }

    Err((
        ERR_INVALID_PARAMS,
        "`eval` requires `text` or `{ file, range }`".to_owned(),
    ))
}

fn resolve_cursor_offset(text: &str, params: &Value) -> u32 {
    if let Some(off) = params.get("offset").and_then(Value::as_u64) {
        return u32::try_from(off).unwrap_or(u32::MAX);
    }
    if let Some(pos) = params.get("position").filter(|v| v.is_object()) {
        return protocol::offset(text, pos);
    }
    u32::try_from(text.len()).unwrap_or(u32::MAX)
}

fn emit_output(clients: &Arc<Mutex<BTreeMap<u64, mpsc::Sender<Value>>>>, stdout: &str) {
    if stdout.is_empty() {
        return;
    }
    let truncated = stdout.len() > MAX_OUTPUT_CHUNK_BYTES;
    let slice = if truncated {
        let mut end = MAX_OUTPUT_CHUNK_BYTES;
        while end > 0 && !stdout.is_char_boundary(end) {
            end -= 1;
        }
        &stdout[..end]
    } else {
        stdout
    };
    broadcast(
        clients,
        "output",
        &json!({ "stream": "stdout", "text": slice, "truncated": truncated }),
    );
}

fn format_eval_response<E: ReplEngine>(
    engine: &E,
    phrase: &str,
    origin: Option<&OriginSpan>,
    response: EngineResponse,
    clients: &Arc<Mutex<BTreeMap<u64, mpsc::Sender<Value>>>>,
) -> Value {
    let span_json = origin.map(|o| json!({ "file": o.file, "range": o.range }));
    match response {
        EngineResponse::Output { stdout, result } => {
            emit_output(clients, &stdout);
            let (value, ty) = result.as_deref().map_or((None, None), split_value_and_type);
            let payload = json!({
                "ok": true,
                "display": result,
                "value": value,
                "type": ty,
                "stdout": stdout,
                "span": span_json,
            });
            broadcast(clients, "result", &payload);
            payload
        }
        EngineResponse::Interrupted { stdout } => {
            emit_output(clients, &stdout);
            json!({
                "ok": false,
                "interrupted": true,
                "stdout": stdout,
                "span": span_json,
            })
        }
        EngineResponse::Error { stdout, message }
        | EngineResponse::TypedError { stdout, message }
        | EngineResponse::UnhandledEffect {
            stdout,
            hint: message,
            ..
        } => {
            emit_output(clients, &stdout);
            let diags = collect_diagnostics(engine, phrase, origin, &message);
            let file_opt = origin.map(|o| o.file.as_str());
            broadcast(
                clients,
                "diagnostics",
                &json!({ "file": file_opt, "diagnostics": diags }),
            );
            json!({
                "ok": false,
                "error": message,
                "stdout": stdout,
                "span": span_json,
                "diagnostics": diags,
            })
        }
    }
}

fn split_value_and_type(display: &str) -> (Option<&str>, Option<&str>) {
    display
        .rsplit_once(" : ")
        .map_or((Some(display), None), |(v, t)| (Some(v), Some(t)))
}

fn collect_diagnostics<E: ReplEngine>(
    engine: &E,
    phrase: &str,
    origin: Option<&OriginSpan>,
    fallback_msg: &str,
) -> Vec<Value> {
    let structured = engine.last_diagnostics();
    if structured.is_empty() {
        let range = origin.map_or_else(
            || protocol::range(phrase, 0, u32::try_from(phrase.len()).unwrap_or(u32::MAX)),
            |o| o.range.clone(),
        );
        let line = range["start"]["line"].as_u64().unwrap_or(0) + 1;
        let column = range["start"]["character"].as_u64().unwrap_or(0) + 1;
        return vec![json!({
            "severity": "error",
            "message": fallback_msg,
            "file": origin.map(|o| o.file.as_str()),
            "line": line,
            "column": column,
            "range": range,
        })];
    }
    structured
        .iter()
        .map(|d| map_structured_diag(d, phrase, origin))
        .collect()
}

pub(crate) fn map_structured_diag(
    diag: &StructuredDiag,
    phrase: &str,
    origin: Option<&OriginSpan>,
) -> Value {
    let range = match origin {
        Some(OriginSpan {
            full_text: Some(full),
            base_offset,
            ..
        }) => protocol::range(
            full,
            base_offset.saturating_add(diag.start),
            base_offset.saturating_add(diag.end),
        ),
        Some(OriginSpan {
            full_text: None,
            range: base_range,
            ..
        }) => shift_range(
            &protocol::range(phrase, diag.start, diag.end),
            base_range["start"]["line"].as_u64().unwrap_or(0),
            base_range["start"]["character"].as_u64().unwrap_or(0),
        ),
        None => protocol::range(phrase, diag.start, diag.end),
    };
    let line = range["start"]["line"].as_u64().unwrap_or(0) + 1;
    let column = range["start"]["character"].as_u64().unwrap_or(0) + 1;
    json!({
        "code": diag.code,
        "severity": diag.severity,
        "message": diag.message,
        "file": origin.map(|o| o.file.as_str()),
        "line": line,
        "column": column,
        "range": range,
    })
}

fn shift_range(rel: &Value, base_line: u64, base_char: u64) -> Value {
    let shift_pos = |pos: &Value| {
        let l = pos["line"].as_u64().unwrap_or(0);
        let c = pos["character"].as_u64().unwrap_or(0);
        let new_c = if l == 0 { base_char + c } else { c };
        json!({ "line": base_line + l, "character": new_c })
    };
    json!({
        "start": shift_pos(&rel["start"]),
        "end": shift_pos(&rel["end"]),
    })
}
