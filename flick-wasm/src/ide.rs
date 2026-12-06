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
use flick_core::source::SourceMap;
use flick_core::types::builtin_sources;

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
    let out = SignatureHelpObj {
        label,
        params: params
            .into_iter()
            .map(|(from, to)| SpanObj { from, to })
            .collect(),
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
            ide.semantic_tokens(file)
                .into_iter()
                .map(|(start, end, kind)| SemanticToken {
                    from: utf16_offset(&self.text, start),
                    to: utf16_offset(&self.text, end),
                    kind: TOKEN_TYPES
                        .get(kind as usize)
                        .copied()
                        .unwrap_or("variable"),
                })
                .collect()
        });
        semantic_tokens_json(&TOKEN_TYPES, tokens)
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
            let trial = project::analyze_with(
                &Demo(candidate),
                &mut sources,
                Some(&self.rt),
                slice::from_ref(&root),
                &mut cache,
            );
            let edited = trial.modules.iter().find(|module| module.path == root)?;
            (sources.get(edited.file).text == candidate).then_some((sources, trial.diagnostics))
        };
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
                        from: utf16_offset(&self.text, edit.span.start),
                        to: utf16_offset(&self.text, edit.span.end),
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
            Target::Builtin(module) => {
                let (line, preview) = builtin_preview(&module, loc.start);
                let module_json = serde_json::to_string(&module).unwrap_or_default();
                let preview_json = serde_json::to_string(&preview).unwrap_or_default();
                format!(
                    r#"{{"kind":"builtin","module":{module_json},"line":{line},"preview":{preview_json}}}"#
                )
            }
            _ => "null".to_owned(),
        }
    }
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
