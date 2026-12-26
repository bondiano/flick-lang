//! The editor features the playground asks of a session: what each name is,
//! the types the code leaves out, the signature of the call at the cursor and
//! the rewrites offered for a range. Offsets cross the boundary as UTF-16
//! units, like every other position of the module.

use std::fmt::Write as _;
use std::slice;

use serde::Serialize;
use wasm_bindgen::prelude::*;

use flick_core::ide::{Ide, TOKEN_TYPES, Target};
use flick_core::project::{self, ModuleCache};
use flick_core::resolve::module_syntax;
use flick_core::source::SourceMap;
use flick_core::types::{
    CostPlace, CostReport, EvalBudget, EvalStats, TypeQueryOptions, TypeQueryStatus,
    builtin_sources, builtins, evaluate_type_query,
};

use crate::utf16::Utf16Cursor;
use crate::{Demo, Session, byte_offset, path, utf16_offset};

#[derive(Serialize)]
pub(crate) struct SemanticToken {
    pub(crate) from: u32,
    pub(crate) to: u32,
    #[serde(rename = "type")]
    pub(crate) kind: &'static str,
}

#[derive(Serialize)]
pub(crate) struct SemanticTokens {
    pub(crate) types: &'static [&'static str],
    pub(crate) tokens: Vec<SemanticToken>,
}

#[derive(Serialize)]
pub(crate) struct SpanObj {
    pub(crate) from: u32,
    pub(crate) to: u32,
}

#[derive(Serialize)]
pub(crate) struct SignatureHelpObj {
    pub(crate) label: String,
    pub(crate) params: Vec<SpanObj>,
    pub(crate) active: usize,
}

#[derive(Serialize)]
pub(crate) struct CompletionObj {
    pub(crate) label: String,
    pub(crate) kind: &'static str,
    pub(crate) detail: Option<String>,
}

#[derive(Serialize)]
pub(crate) struct InlayHintObj {
    pub(crate) at: u32,
    pub(crate) label: String,
}

#[inline(never)]
pub(crate) fn hover_json(src: &str, text: &str, start: u32, end: u32) -> String {
    let text_json = serde_json::to_string(text).unwrap_or_default();
    format!(
        r#"{{"text":{text_json},"from":{},"to":{}}}"#,
        utf16_offset(src, start),
        utf16_offset(src, end),
    )
}

#[inline(never)]
pub(crate) fn signature_help_json(label: String, params: Vec<(u32, u32)>, active: usize) -> String {
    let mut cursor = Utf16Cursor::new(&label);
    let out = SignatureHelpObj {
        params: params
            .into_iter()
            .map(|(from, to)| SpanObj {
                from: cursor.offset(from),
                to: cursor.offset(to),
            })
            .collect(),
        label,
        active,
    };
    serde_json::to_string(&out).unwrap_or_default()
}

#[inline(never)]
pub(crate) fn semantic_tokens_json(
    types: &'static [&'static str],
    tokens: Vec<SemanticToken>,
) -> String {
    serde_json::to_string(&SemanticTokens { types, tokens }).unwrap_or_default()
}

#[inline(never)]
pub(crate) fn inlay_hints_json(hints: &[InlayHintObj]) -> String {
    serde_json::to_string(hints).unwrap_or_default()
}

#[derive(Serialize)]
struct EditObj {
    from: u32,
    to: u32,
    text: String,
}

#[derive(Serialize)]
struct ActionObj {
    title: String,
    kind: &'static str,
    edits: Vec<EditObj>,
}

#[cfg(test)]
#[path = "field_tests.rs"]
mod field_tests;
#[cfg(test)]
#[path = "ide_tests.rs"]
mod ide_tests;
#[cfg(test)]
#[path = "inlay_hints_tests.rs"]
mod inlay_hints_tests;

#[wasm_bindgen]
impl Session {
    /// `{ "types": [String], "tokens": [{ "from", "to", "type" }] }`: the
    /// names the checker resolved, by their index in `types`.
    #[must_use]
    pub fn semantic_tokens(&self) -> String {
        let tokens = self.file().map_or_else(Vec::new, |file| {
            let ide = Ide {
                analysis: &self.analysis,
                sources: &self.sources,
            };
            let mut cursor = Utf16Cursor::new(&self.text);
            ide.semantic_tokens(file)
                .into_iter()
                .map(|(start, end, kind)| SemanticToken {
                    from: cursor.offset(start),
                    to: cursor.offset(end),
                    kind: TOKEN_TYPES
                        .get(kind as usize)
                        .copied()
                        .unwrap_or("variable"),
                })
                .collect()
        });
        semantic_tokens_json(&TOKEN_TYPES, tokens)
    }

    /// A JSON array of `{ "at", "label" }`: inferred types the code leaves out,
    /// positioned at UTF-16 offsets in source order.
    #[must_use]
    pub fn inlay_hints(&self) -> String {
        let hints = self.file().map_or_else(Vec::new, |file| {
            let ide = Ide {
                analysis: &self.analysis,
                sources: &self.sources,
            };
            let mut cursor = Utf16Cursor::new(&self.text);
            ide.inlay_hints(file)
                .into_iter()
                .map(|(offset, label)| InlayHintObj {
                    at: cursor.offset(offset),
                    label,
                })
                .collect()
        });
        inlay_hints_json(&hints)
    }

    /// `{ "label", "params": [{ "from", "to" }], "active" }` for the call at
    /// the UTF-16 offset `at`; `null` when there is none.
    #[must_use]
    pub fn signature_help(&self, at: u32) -> String {
        let Some(file) = self.file() else {
            return "null".to_owned();
        };
        let ide = Ide {
            analysis: &self.analysis,
            sources: &self.sources,
        };
        let Some(help) = ide.signature_help(file, byte_offset(&self.text, at)) else {
            return "null".to_owned();
        };
        // the parameters are ranges of `label`, which the tooltip
        // highlights as it is written, not of the module
        signature_help_json(help.label, help.params, help.active)
    }

    /// A JSON array of `{ "title", "kind", "edits": [{ "from", "to", "text" }] }`:
    /// the rewrites offered for the UTF-16 range `from..to`.
    #[must_use]
    pub fn code_actions(&self, from: u32, to: u32) -> String {
        let Some(file) = self.file() else {
            return "[]".to_owned();
        };
        let ide = Ide {
            analysis: &self.analysis,
            sources: &self.sources,
        };
        let start = byte_offset(&self.text, from);
        let end = byte_offset(&self.text, to).max(start);
        let mut cache = ModuleCache::default();
        let mut check = |candidate: &str| {
            let mut sources = SourceMap::default();
            let root = path();
            let trial = project::analyze_rt_editor_with(
                &Demo::new(candidate, &self.packages, &self.virtual_pkgs),
                &mut sources,
                None,
                slice::from_ref(&root),
                &mut cache,
            );
            let edited = trial.modules.iter().find(|module| module.path == root)?;
            (sources.get(edited.file).text == candidate).then_some((sources, trial.diagnostics))
        };
        let mut cursor = Utf16Cursor::new(&self.text);
        let actions: Vec<ActionObj> = ide
            .actions_with_analysis(file, start, end, &mut check)
            .into_iter()
            .map(|action| ActionObj {
                title: action.title,
                kind: action.kind,
                edits: action
                    .edits
                    .into_iter()
                    .map(|edit| EditObj {
                        from: cursor.offset(edit.span.start),
                        to: cursor.offset(edit.span.end),
                        text: edit.replacement,
                    })
                    .collect(),
            })
            .collect();
        serde_json::to_string(&actions).unwrap_or_default()
    }

    /// Go-to-definition target at UTF-16 offset `at`:
    /// `{ "kind": "local", "from", "to" }` for open-buffer targets,
    /// `{ "kind": "builtin", "module", "line", "preview" }` for stdlib targets,
    /// or `null`.
    #[must_use]
    pub fn definition(&self, at: u32) -> String {
        let Some(file) = self.file() else {
            return "null".to_owned();
        };
        let ide = Ide {
            analysis: &self.analysis,
            sources: &self.sources,
        };
        let offset = byte_offset(&self.text, at);
        let Some((symbol, _)) = ide.symbol_at(file, offset) else {
            return "null".to_owned();
        };
        let Some(loc) = ide.definition(&symbol) else {
            return "null".to_owned();
        };
        match loc.target {
            Target::File(target_file) if target_file == file => format!(
                r#"{{"kind":"local","from":{},"to":{}}}"#,
                utf16_offset(&self.text, loc.start),
                utf16_offset(&self.text, loc.end),
            ),
            Target::File(target_file) => {
                let source = self.sources.get(target_file);
                let module = self
                    .analysis
                    .modules
                    .iter()
                    .find(|m| m.file == target_file)
                    .map_or(source.path.as_str(), |m| m.name.as_str());
                let (line_idx, _) = source.line_col(loc.start);
                let preview = source
                    .text
                    .lines()
                    .nth(line_idx as usize)
                    .unwrap_or("")
                    .trim();
                let module_json = serde_json::to_string(module).unwrap_or_default();
                let preview_json = serde_json::to_string(preview).unwrap_or_default();
                format!(
                    r#"{{"kind":"builtin","module":{module_json},"line":{},"preview":{preview_json}}}"#,
                    line_idx + 1
                )
            }
            Target::Builtin(module) => {
                let (line, preview) = builtin_preview(&module, loc.start);
                let module_json = serde_json::to_string(&module).unwrap_or_default();
                let preview_json = serde_json::to_string(&preview).unwrap_or_default();
                format!(
                    r#"{{"kind":"builtin","module":{module_json},"line":{line},"preview":{preview_json}}}"#
                )
            }
            Target::Path(_) => "null".to_owned(),
        }
    }

    /// Evaluates a Flick type expression in the current module with explicit
    /// resource bounds, returning JSON `{ kind, status, ..., stats }`. When
    /// `max_calls` is more than 0, `costs` has as many of the calls that spent
    /// most of the exhausted resource, or of the steps, and the sum of the
    /// other calls.
    #[expect(clippy::too_many_arguments, reason = "one limit each")]
    pub fn eval_type_query(
        &self,
        expr: &str,
        max_steps: u32,
        max_depth: u32,
        max_nodes: u32,
        max_symbol_bytes: u32,
        max_int_bits: u32,
        max_calls: u32,
    ) -> String {
        let Some(file) = self.file() else {
            return "null".to_owned();
        };
        let Some(module) = self.analysis.modules.iter().find(|m| m.file == file) else {
            return "null".to_owned();
        };
        let ide = Ide {
            analysis: &self.analysis,
            sources: &self.sources,
        };
        let lookup = |name: &str| ide.interface(name).cloned();
        let syntax = module_syntax(&module.tree, &self.sources.get(file).text, file);
        let opts = TypeQueryOptions {
            own_declarations: Some(&module.typing.declarations),
            local_vars: &[],
            budget: EvalBudget {
                steps: max_steps,
                depth: max_depth,
                max_nodes,
                max_symbol_bytes: max_symbol_bytes as usize,
                max_int_bits,
            },
            cancelled: None,
            calls: max_calls as usize,
        };
        match evaluate_type_query(
            expr,
            file,
            &module.name,
            &syntax,
            &lookup,
            builtins(),
            &opts,
        ) {
            Err(diags) => {
                let codes: Vec<String> = diags.iter().map(|d| d.code.to_string()).collect();
                let codes_json = serde_json::to_string(&codes).unwrap_or_default();
                format!(r#"{{"status":"error","diagnostics":{codes_json}}}"#)
            }
            Ok(report) => {
                let mut out = String::from(r#"{"kind":"#);
                let push_j = |buf: &mut String, v: &str| {
                    buf.push_str(&serde_json::to_string(v).unwrap_or_default());
                };
                push_j(&mut out, &report.kind_display);
                out.push_str(r#","status":""#);
                match report.status {
                    TypeQueryStatus::Plain => out.push_str(r#"plain""#),
                    TypeQueryStatus::Computed { value, truncated } => {
                        out.push_str(r#"computed","value":"#);
                        push_j(&mut out, &value);
                        out.push_str(if truncated {
                            r#","truncated":true"#
                        } else {
                            r#","truncated":false"#
                        });
                    }
                    TypeQueryStatus::Blocked { scrutinee, partial } => {
                        out.push_str(r#"blocked","scrutinee":"#);
                        push_j(&mut out, &scrutinee);
                        out.push_str(r#","partial":"#);
                        if let Some(p) = partial {
                            push_j(&mut out, &p);
                        } else {
                            out.push_str("null");
                        }
                    }
                    TypeQueryStatus::Domain { reason } => {
                        out.push_str(r#"domain","reason":"#);
                        push_j(&mut out, &reason);
                    }
                    TypeQueryStatus::Exhausted {
                        kind,
                        limit,
                        reason,
                    } => {
                        out.push_str(r#"exhausted","budget_kind":""#);
                        out.push_str(kind.label());
                        let _ = write!(out, r#"","limit":{limit},"reason":"#);
                        push_j(&mut out, &reason);
                    }
                    TypeQueryStatus::Cancelled => out.push_str(r#"cancelled""#),
                }
                out.push_str(r#","stats":"#);
                push_stats(&mut out, &report.stats);
                if let Some(costs) = &report.costs {
                    push_costs(&mut out, costs, &self.sources.get(file).text);
                }
                out.push('}');
                out
            }
        }
    }
}

fn push_stats(out: &mut String, s: &EvalStats) {
    let _ = write!(
        out,
        r#"{{"steps":{},"max_depth_seen":{},"nodes_materialized":{},"symbol_bytes_allocated":{},"memo_hits":{},"memo_misses":{},"memo_nodes":{},"memo_symbol_bytes":{}}}"#,
        s.steps,
        s.max_depth_seen,
        s.nodes_materialized,
        s.symbol_bytes_allocated,
        s.memo_hits,
        s.memo_misses,
        s.memo_nodes,
        s.memo_symbol_bytes,
    );
}

/// Appends `"costs"`; the places of calls are UTF-16 offsets in `text`.
fn push_costs(out: &mut String, costs: &CostReport, text: &str) {
    let quoted = |name: &str| serde_json::to_string(name).unwrap_or_default();
    out.push_str(r#","costs":{"calls":["#);
    for (i, cost) in costs.calls.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = match &cost.place {
            CostPlace::Expression => write!(out, r#"{{"place":"expression""#),
            CostPlace::Call { name, at } => write!(
                out,
                r#"{{"place":"call","function":{},"from":{},"to":{}"#,
                quoted(name),
                utf16_offset(text, at[0]),
                utf16_offset(text, at[1]),
            ),
            CostPlace::Body { module, name, .. } => write!(
                out,
                r#"{{"place":"function","module":{},"function":{}"#,
                quoted(module),
                quoted(name),
            ),
        };
        out.push_str(r#","stats":"#);
        push_stats(out, &cost.stats);
        out.push('}');
    }
    out.push_str(r#"],"other":"#);
    push_stats(out, &costs.other);
    out.push('}');
}

fn builtin_preview(module: &str, start: u32) -> (usize, String) {
    let Some((_, text)) = builtin_sources().iter().find(|(m, _)| *m == module) else {
        return (1, format!("Defined in `{module}`."));
    };
    let clamped = (start as usize).min(text.len());
    let line = text[..clamped].bytes().filter(|&b| b == b'\n').count() + 1;
    let line_start = text[..clamped].rfind('\n').map_or(0, |i| i + 1);
    let mut lines = text[line_start..].lines();
    let mut md = String::new();
    if let Some(first) = lines.next() {
        md.push_str("```flick\n");
        md.push_str(first);
        for cont in lines {
            if cont.is_empty() || !cont.starts_with([' ', '\t']) {
                break;
            }
            md.push('\n');
            md.push_str(cont);
        }
        md.push_str("\n```\n\n");
    }
    let _ = write!(md, "Defined in `{module}` (line {line}).");
    (line, md)
}
