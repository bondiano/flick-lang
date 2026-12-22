//! Structured documentation, search and other session inspection replies.

use flick_core::repl::{PrintOptions, format_doc_sections, format_search_outcome};
use serde_json::{Value, json};

use super::super::commands::{parse_search_target, try_inspect_command};
use super::super::handlers_spans::collect_diagnostics;
use super::ERR_INVALID_PARAMS;
use crate::repl::engine::{EngineResponse, ReplEngine};

pub(in super::super) fn handle_inspect<E: ReplEngine>(
    engine: &mut E,
    params: &Value,
) -> Result<Value, (i64, String)> {
    let kind = params
        .get("kind")
        .and_then(Value::as_str)
        .ok_or_else(|| (ERR_INVALID_PARAMS, "`inspect` requires `kind`".to_owned()))?;
    let target = params.get("target").and_then(Value::as_str).unwrap_or("");
    let all_param = params.get("all").and_then(Value::as_bool).unwrap_or(false);
    if matches!(kind, "doc" | ":doc")
        && let Some(sections) = engine.doc_sections(target)
    {
        let output = format_doc_sections(&sections, &PrintOptions::plain());
        let docs: Vec<_> = sections
            .iter()
            .map(|s| json!({"header": s.header, "markdown": s.markdown}))
            .collect();
        return Ok(
            json!({"ok": true, "output": output, "stdout": "", "name": target, "sections": docs}),
        );
    }
    let resp = if matches!(kind, "search" | ":search")
        && let (query, limit) = parse_search_target(target, all_param)
        && !query.is_empty()
    {
        match engine.search_outcome(query, limit) {
            Ok(outcome) => {
                let hits: Vec<_> = outcome.hits.iter().map(|hit| json!({
                    "name": hit.name, "module": hit.module, "displayName": hit.display_name, "signature": hit.signature,
                })).collect();
                return Ok(json!({
                    "ok": true, "output": format_search_outcome(&outcome,query), "stdout": "",
                    "hits": hits, "totalMatches": outcome.total_matches,
                }));
            }
            Err(response) => response,
        }
    } else {
        try_inspect_command(engine, kind, target, all_param)
            .ok_or_else(|| (ERR_INVALID_PARAMS, format!("unknown inspect kind `{kind}`")))?
    };
    Ok(match resp {
        EngineResponse::Output { stdout, result } => {
            let mut answer = json!({
                "ok": true,
                "output": result.unwrap_or_default(),
                "stdout": stdout,
            });
            if matches!(kind, "type" | ":t" | ":type") {
                answer["type"] = answer["output"].clone();
            }
            answer
        }
        EngineResponse::Error { stdout, message }
        | EngineResponse::TypedError { stdout, message }
        | EngineResponse::UnhandledEffect {
            stdout,
            hint: message,
            ..
        } => {
            let diagnostics = if matches!(
                kind,
                "type" | ":t" | ":type" | "doc" | ":doc" | "search" | ":search"
            ) && !target.trim().is_empty()
            {
                collect_diagnostics(engine, target, None, &message)
            } else {
                Vec::new()
            };
            json!({ "ok": false, "error": message, "stdout": stdout, "diagnostics": diagnostics })
        }
        EngineResponse::Interrupted { stdout } => {
            json!({ "ok": false, "interrupted": true, "stdout": stdout })
        }
    })
}
