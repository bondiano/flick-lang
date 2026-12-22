//! JSON-RPC request handlers and file/region span mapping for `flick-repl/0.1` (`#1023`).

mod inspect;

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::time::Duration;
use std::{fs, path, thread};

use flick_core::diagnostics::Severity;
use flick_core::repl::BufferDiagnostic;
use serde_json::{Value, json};

pub(super) use self::inspect::handle_inspect;
use super::PROTOCOL_VERSION;
use super::commands::eval_phrase_or_command;
use super::handlers_spans::{
    OriginSpan, collect_diagnostics, emit_output, extract_eval_source, format_eval_response,
    resolve_cursor_offset, split_value_and_type,
};
use super::hub::{ERR_INTERNAL, broadcast};
use super::phrase::{extract_top_level_phrases, phrase_at_line};
use crate::lsp::protocol;
use crate::repl::engine::{EngineResponse, ExecutionStartGuard, ReplEngine, severity_name};

pub(super) const ERR_INVALID_PARAMS: i64 = -32602;
pub(super) const ERR_METHOD_NOT_FOUND: i64 = -32601;

pub(super) fn handle_describe<E: ReplEngine>(engine: &E, watch_files: bool) -> Value {
    json!({
        "protocol": PROTOCOL_VERSION,
        "version": env!("CARGO_PKG_VERSION"),
        "backend": engine.backend_name(),
        "backends": engine.list_backends(),
        "activeModule": engine.active_module(),
        "capabilities": {
            "eval": true,
            "evalBuffer": true,
            "stopOnError": true,
            "timeoutMs": true,
            "checkBuffer": true,
            "phraseAt": true,
            "complete": true,
            "signatureHelp": true,
            "typeAt": true,
            "hover": true,
            "inspect": true,
            "interrupt": true,
            "restart": true,
            "setBackend": true,
            "history": true,
            "shutdown": true,
            "watch": true,
            "watchFiles": watch_files,
        }
    })
}

fn request_timeout(params: &Value) -> Result<Option<Duration>, (i64, String)> {
    let Some(ms) = params.get("timeoutMs") else {
        return Ok(None);
    };
    match ms.as_u64() {
        Some(ms @ 1..=86_400_000) => Ok(Some(Duration::from_millis(ms))),
        _ => Err((
            ERR_INVALID_PARAMS,
            "timeoutMs must be between 1 and 86400000".to_owned(),
        )),
    }
}

/// The hub serializes evaluations. Scope the deadline to this phrase, including
/// waiting for the timer to stop before the next request can use the interrupt.
fn evaluate<E: ReplEngine>(
    engine: &mut E,
    phrase: &str,
    interrupt: &Arc<AtomicBool>,
    timeout: Option<Duration>,
) -> (EngineResponse, bool) {
    interrupt.store(false, Ordering::Release);
    let eval = |engine: &mut E| eval_phrase_or_command(engine, phrase, Arc::clone(interrupt));
    let outcome = match timeout {
        None => (eval(engine), false),
        Some(limit) if engine.backend_name() == "vm" => {
            engine.set_timeout(Some(limit));
            let response = eval(engine);
            let expired = engine.timed_out();
            engine.set_timeout(None);
            (response, expired)
        }
        // Component engines run directly on the hub thread. Arm their interrupt
        // only after lowering, as the VM worker does for its own deadlines.
        Some(limit) => thread::scope(|scope| {
            let (start, started) = mpsc::channel();
            let (stop, stopped) = mpsc::channel::<()>();
            let timer = scope.spawn(move || {
                if started.recv().is_ok()
                    && matches!(
                        stopped.recv_timeout(limit),
                        Err(mpsc::RecvTimeoutError::Timeout)
                    )
                {
                    return !interrupt.swap(true, Ordering::AcqRel);
                }
                false
            });
            let guard = ExecutionStartGuard::enter(Some(start));
            let response = eval(engine);
            drop(guard);
            drop(stop);
            let expired = timer.join().unwrap_or(false)
                && matches!(response, EngineResponse::Interrupted { .. });
            (response, expired)
        }),
    };
    interrupt.store(false, Ordering::Release);
    outcome
}

pub(super) fn handle_eval<E: ReplEngine>(
    engine: &mut E,
    params: &Value,
    interrupt: &Arc<AtomicBool>,
    clients: &Arc<Mutex<BTreeMap<u64, mpsc::Sender<Value>>>>,
) -> Result<Value, (i64, String)> {
    let (phrase, origin) = extract_eval_source(params)?;
    let timeout = request_timeout(params)?;
    let backend = engine.backend_name().to_owned();
    broadcast(
        clients,
        "state",
        &json!({ "status": "busy", "backend": backend }),
    );
    let (response, expired) = evaluate(engine, &phrase, interrupt, timeout);
    let interrupted = matches!(response, EngineResponse::Interrupted { .. });
    let mut payload = format_eval_response(engine, &phrase, origin.as_ref(), response, clients);
    if expired {
        payload["timedOut"] = json!(true);
    }
    broadcast_idle_state(clients, engine, interrupted);
    Ok(payload)
}

pub(super) fn handle_eval_buffer<E: ReplEngine>(
    engine: &mut E,
    params: &Value,
    interrupt: &Arc<AtomicBool>,
    clients: &Arc<Mutex<BTreeMap<u64, mpsc::Sender<Value>>>>,
) -> Result<Value, (i64, String)> {
    let (file, text) = read_buffer_source(params)?;
    let timeout = request_timeout(params)?;
    let stop_on_error = params
        .get("stopOnError")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let mut timed_out = false;
    let mut all_stdout = String::new();
    let mut failed_stdout = String::new();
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
        let (resp, expired) = evaluate(engine, &phrase.text, interrupt, timeout);
        timed_out |= expired;
        match resp {
            EngineResponse::Output { stdout, result } => {
                emit_output(clients, &stdout);
                all_stdout.push_str(&stdout);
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
                all_stdout.push_str(&stdout);
                all_ok = false;
                was_interrupted = true;
                failed_stdout.push_str(&stdout);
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
                all_stdout.push_str(&stdout);
                let diags = collect_diagnostics(engine, &phrase.text, origin.as_ref(), &message);
                all_diags.extend(diags);
                failed_stdout.push_str(&stdout);
                all_ok = false;
                if stop_on_error {
                    break;
                }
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
    broadcast_idle_state(clients, engine, was_interrupted);
    Ok(json!({
        "ok": all_ok,
        "interrupted": was_interrupted,
        "timedOut": timed_out,
        "stdout": all_stdout,
        "failedStdout": failed_stdout,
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
    engine: &impl ReplEngine,
    interrupted: bool,
) {
    let mut payload = json!({
        "status": "idle",
        "backend": engine.backend_name(),
        "activeModule": engine.active_module(),
    });
    if interrupted {
        payload["interrupted"] = json!(true);
    }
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
                "documentation": item.documentation,
            })
        })
        .collect();
    Ok(json!({ "items": items }))
}

pub(super) fn handle_signature_help<E: ReplEngine>(
    engine: &E,
    params: &Value,
) -> Result<Value, (i64, String)> {
    let text = params.get("text").and_then(Value::as_str).ok_or_else(|| {
        (
            ERR_INVALID_PARAMS,
            "`signatureHelp` requires `text`".to_owned(),
        )
    })?;
    let Some(help) = engine.signature_help_pending(text, resolve_cursor_offset(text, params))
    else {
        return Ok(Value::Null);
    };
    let ranges: Vec<_> = help
        .params
        .into_iter()
        .map(|(from, to)| json!({"from":from,"to":to}))
        .collect();
    Ok(json!({"label":help.label,"params":ranges,"active":help.active}))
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
            "activeModule": engine.active_module(),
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
                "activeModule": engine.active_module(),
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
