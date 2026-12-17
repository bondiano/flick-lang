//! JSON-RPC request handlers and file/region span mapping for `flick-repl/0.1` (`#1023`).

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::{fs, path};

use flick_core::diagnostics::Severity;
use flick_core::repl::{BufferDiagnostic, DependencyQuery, SearchLimit};
use serde_json::{Value, json};

use super::PROTOCOL_VERSION;
use super::handlers_spans::{
    OriginSpan, collect_diagnostics, emit_output, extract_eval_source, format_eval_response,
    resolve_cursor_offset, split_value_and_type,
};
use super::hub::{ERR_INTERNAL, broadcast};
use super::phrase::{extract_top_level_phrases, phrase_at_line};
use crate::lsp::protocol;
use crate::repl::engine::{EngineResponse, ReplEngine, severity_name};

pub(super) const ERR_INVALID_PARAMS: i64 = -32602;
pub(super) const ERR_METHOD_NOT_FOUND: i64 = -32601;

pub(super) fn handle_describe<E: ReplEngine>(engine: &E) -> Value {
    json!({
        "protocol": PROTOCOL_VERSION,
        "version": env!("CARGO_PKG_VERSION"),
        "backend": engine.backend_name(),
        "backends": engine.list_backends(),
        "capabilities": {
            "eval": true,
            "evalBuffer": true,
            "checkBuffer": true,
            "phraseAt": true,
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
    let backend = engine.backend_name().to_owned();
    broadcast(
        clients,
        "state",
        &json!({ "status": "busy", "backend": backend }),
    );
    interrupt.store(false, Ordering::Release);
    let response = eval_phrase_or_command(engine, &phrase, Arc::clone(interrupt));
    interrupt.store(false, Ordering::Release);
    let interrupted = matches!(response, EngineResponse::Interrupted { .. });
    let payload = format_eval_response(engine, &phrase, origin.as_ref(), response, clients);
    broadcast_idle_state(clients, engine.backend_name(), interrupted);
    Ok(payload)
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
    let (file, text) = read_buffer_source(params)?;
    let phrases = extract_top_level_phrases(&text);
    let backend = engine.backend_name().to_owned();
    broadcast(
        clients,
        "state",
        &json!({ "status": "busy", "backend": backend }),
    );
    let mut evaluated = 0usize;
    let mut all_diags: Vec<Value> = Vec::new();
    let mut all_results: Vec<Value> = Vec::new();
    let mut all_ok = true;
    let mut was_interrupted = false;

    for phrase in &phrases {
        let range = protocol::range(&text, phrase.start, phrase.end);
        let origin = file.as_ref().map(|f| OriginSpan {
            file: f.clone(),
            range: range.clone(),
            full_text: Some(text.clone()),
            base_offset: phrase.start,
        });
        let span_json = file.as_ref().map(|f| json!({ "file": f, "range": range }));
        interrupt.store(false, Ordering::Release);
        let resp = eval_phrase_or_command(engine, &phrase.text, Arc::clone(interrupt));
        interrupt.store(false, Ordering::Release);
        match resp {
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
                all_results.push(payload);
                evaluated += 1;
            }
            EngineResponse::Interrupted { stdout } => {
                emit_output(clients, &stdout);
                all_ok = false;
                was_interrupted = true;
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
                let diags = collect_diagnostics(engine, &phrase.text, origin.as_ref(), &message);
                all_diags.extend(diags);
                all_ok = false;
            }
        }
    }
    if !all_diags.is_empty() {
        broadcast(
            clients,
            "diagnostics",
            &json!({ "file": file, "diagnostics": all_diags }),
        );
    }
    broadcast_idle_state(clients, engine.backend_name(), was_interrupted);
    Ok(json!({
        "ok": all_ok,
        "interrupted": was_interrupted,
        "evaluated": evaluated,
        "file": file,
        "results": all_results,
        "diagnostics": all_diags,
    }))
}

/// Checks an unsaved buffer against the accepted project revision without
/// running it; the reply names the buffer version so a client can drop a
/// reply to an older version.
pub(super) fn handle_check_buffer<E: ReplEngine>(
    engine: &mut E,
    params: &Value,
) -> Result<Value, (i64, String)> {
    let file = params.get("file").and_then(Value::as_str);
    let version = params.get("version").and_then(Value::as_i64);
    let text = params.get("text").and_then(Value::as_str);
    let (Some(file), Some(version), Some(text)) = (file, version, text) else {
        return Err((
            ERR_INVALID_PARAMS,
            "`checkBuffer` requires `file`, an integer `version` and `text`".to_owned(),
        ));
    };
    // spelled as project discovery spells its files, symlinks kept
    let path = path::absolute(file)
        .map_err(|err| (ERR_INVALID_PARAMS, format!("bad `file` `{file}`: {err}")))?;
    let checked = engine
        .check_buffer(&path, text)
        .map_err(|err| (ERR_INTERNAL, err))?;
    let ok = !(checked.diagnostics.iter()).any(|d| d.severity == Severity::Error);
    let diagnostics: Vec<Value> = (checked.diagnostics.iter())
        .map(|d| buffer_diagnostic(d, file))
        .collect();
    Ok(json!({
        "ok": ok,
        "file": file,
        "version": version,
        "revision": checked.revision.as_u64(),
        "diagnostics": diagnostics,
    }))
}

fn buffer_diagnostic(d: &BufferDiagnostic, buffer: &str) -> Value {
    let position = |(line, character): (u32, u32)| json!({ "line": line, "character": character });
    json!({
        "code": d.code,
        "severity": severity_name(d.severity),
        "message": d.message,
        "file": d.file.as_deref().unwrap_or(buffer),
        "line": d.start.0 + 1,
        "column": d.start.1 + 1,
        "range": { "start": position(d.start), "end": position(d.end) },
    })
}

fn read_buffer_source(params: &Value) -> Result<(Option<String>, String), (i64, String)> {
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
    Ok((file, text))
}

fn broadcast_idle_state(
    clients: &Arc<Mutex<BTreeMap<u64, mpsc::Sender<Value>>>>,
    backend: &str,
    interrupted: bool,
) {
    let payload = if interrupted {
        json!({ "status": "idle", "backend": backend, "interrupted": true })
    } else {
        json!({ "status": "idle", "backend": backend })
    };
    broadcast(clients, "state", &payload);
}

pub(super) fn handle_phrase_at(params: &Value) -> Result<Value, (i64, String)> {
    let file = params.get("file").and_then(Value::as_str);
    let text = if let Some(t) = params.get("text").and_then(Value::as_str) {
        t.to_owned()
    } else {
        let Some(path) = file else {
            return Err((
                ERR_INVALID_PARAMS,
                "`phraseAt` requires `text` or `file`".to_owned(),
            ));
        };
        fs::read_to_string(path).map_err(|err| {
            (
                ERR_INVALID_PARAMS,
                format!("failed to read `{path}`: {err}"),
            )
        })?
    };
    let line_u64 = params
        .get("line")
        .and_then(Value::as_u64)
        .or_else(|| params.pointer("/position/line").and_then(Value::as_u64))
        .ok_or_else(|| {
            (
                ERR_INVALID_PARAMS,
                "`phraseAt` requires 0-based `line` or `position.line`".to_owned(),
            )
        })?;
    let line = usize::try_from(line_u64).unwrap_or(usize::MAX);
    match phrase_at_line(&text, line) {
        Some(phrase) => Ok(json!({
            "found": true,
            "text": phrase.text,
            "range": phrase.lsp_range(&text),
            "file": file,
        })),
        None => Ok(json!({ "found": false, "file": file })),
    }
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
        "deps" | ":deps" => engine.dependencies(DependencyQuery::Uses, target),
        "dependents" | ":dependents" => engine.dependencies(DependencyQuery::UsedBy, target),
        "impact" | ":impact" => engine.dependencies(DependencyQuery::Impact, target),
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
