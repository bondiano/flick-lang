//! Source-span extraction, output streaming, and diagnostic mapping helpers
//! for `flick-repl/0.1` handlers (`#1023`, `#1024`).

use std::collections::BTreeMap;
use std::fs;
use std::sync::{Arc, Mutex, mpsc};

use serde_json::{Value, json};

use super::handlers::ERR_INVALID_PARAMS;
use super::hub::broadcast;
use crate::lsp::protocol;
use crate::repl::engine::{EngineResponse, ReplEngine, StructuredDiag};

const MAX_OUTPUT_CHUNK_BYTES: usize = 64 * 1024;

pub(crate) struct OriginSpan {
    pub(crate) file: String,
    pub(crate) range: Value,
    pub(crate) full_text: Option<String>,
    pub(crate) base_offset: u32,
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

pub(super) fn resolve_cursor_offset(text: &str, params: &Value) -> u32 {
    let raw = if let Some(off) = params.get("offset").and_then(Value::as_u64) {
        usize::try_from(off).unwrap_or(usize::MAX)
    } else if let Some(pos) = params.get("position").filter(|v| v.is_object()) {
        protocol::offset(text, pos) as usize
    } else {
        text.len()
    };
    let mut idx = raw.min(text.len());
    while idx > 0 && !text.is_char_boundary(idx) {
        idx -= 1;
    }
    u32::try_from(idx).unwrap_or(u32::MAX)
}

pub(super) fn emit_output(clients: &Arc<Mutex<BTreeMap<u64, mpsc::Sender<Value>>>>, stdout: &str) {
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

pub(super) fn format_eval_response<E: ReplEngine>(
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

pub(super) fn split_value_and_type(display: &str) -> (Option<&str>, Option<&str>) {
    // The value can contain arbitrary Show output. Walk only the type suffix
    // backwards, skipping colons inside record fields and named parameters.
    let mut depth = 0usize;
    let mut quoted = false;
    for (i, ch) in display.char_indices().rev() {
        match ch {
            '"' if display[..i]
                .bytes()
                .rev()
                .take_while(|b| *b == b'\\')
                .count()
                .is_multiple_of(2) =>
            {
                quoted = !quoted;
            }
            _ if quoted => {}
            ')' | '}' | ']' => depth += 1,
            '(' | '{' | '[' => depth = depth.saturating_sub(1),
            ':' if depth == 0
                && display[..i].ends_with(' ')
                && display[i + 1..].starts_with(' ') =>
            {
                let value = display[..i]
                    .strip_suffix("\n  ")
                    .unwrap_or(&display[..i - 1]);
                return (Some(value), Some(&display[i + 2..]));
            }
            _ => {}
        }
    }
    (Some(display), None)
}

pub(super) fn collect_diagnostics<E: ReplEngine>(
    engine: &E,
    phrase: &str,
    origin: Option<&OriginSpan>,
    fallback_msg: &str,
) -> Vec<Value> {
    let structured = if phrase.trim().starts_with(':') {
        Vec::new()
    } else {
        engine.last_diagnostics()
    };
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
    let mut result = json!({
        "code": diag.code,
        "severity": diag.severity,
        "message": diag.message,
        "file": origin.map(|o| o.file.as_str()),
        "line": line,
        "column": column,
        "range": range,
    });
    if origin.is_none()
        && let Some(raw) = &diag.json
        && let Ok(event) = serde_json::from_str::<Value>(raw)
    {
        result["event"] = event;
    } else if origin.is_none_or(|o| o.full_text.is_some()) {
        let base = origin.map_or(0, |o| o.base_offset);
        result["byteRange"] =
            json!({"start":base.saturating_add(diag.start),"end":base.saturating_add(diag.end)});
    }
    result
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
