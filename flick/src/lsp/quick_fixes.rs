//! Diagnostic fixes intersecting the requested range in an open document.

use std::cell::LazyCell;
use std::collections::HashMap;

use flick_core::diagnostics::codes;
use flick_core::source::FileId;
use flick_core::syntax::lexer;
use serde_json::{Value, json};

use super::{Snapshot, changes, lsp_diagnostic};

pub(super) fn in_range(snapshot: &Snapshot, file: FileId, start: u32, end: u32) -> Vec<Value> {
    let mut actions: Vec<Value> = Vec::new();
    let mut shared = HashMap::<_, (_, usize)>::new();
    let before_blank =
        LazyCell::new(|| before_blank_line(&snapshot.sources.get(file).text, file, start));
    for d in &snapshot.analysis.diagnostics {
        let Some(span) = d.span.filter(|s| s.file == file) else {
            continue;
        };
        let overlaps = span.start <= end && start <= span.end;
        // A missing expression is marked just after the arrow or binding.
        // Also offer its insertion on a blank line before the next token.
        let missing_result = start == end
            && span.start == span.end
            && span.end < start
            && matches!(d.code, codes::S007 | codes::T019)
            && !d.fixes.is_empty()
            && *before_blank == Some(span.end);
        if !overlaps && !missing_result {
            continue;
        }
        for fix in d.fixes.iter().filter(|f| !f.edits.is_empty()) {
            // A selection may cover several binders of one or-pattern.
            // Keep all their diagnostics on a single, identical edit.
            if fix.edits.len() > 1 {
                let key = (d.code, fix.edits[0].span);
                if let Some(&(previous, index)) = shared.get(&key)
                    && previous == fix
                {
                    actions[index]["diagnostics"]
                        .as_array_mut()
                        .expect("quick fix diagnostics")
                        .push(lsp_diagnostic(&snapshot.sources, d));
                    continue;
                }
                shared.insert(key, (fix, actions.len()));
            }
            actions.push(json!({
                "title": fix.message,
                "kind": "quickfix",
                "diagnostics": [lsp_diagnostic(&snapshot.sources, d)],
                // only a fix that keeps the program's meaning is applied unasked
                "isPreferred": fix.safe,
                "edit": { "changes": changes(&snapshot.sources, &fix.edits) },
            }));
        }
    }
    actions
}

fn before_blank_line(text: &str, file: FileId, cursor: u32) -> Option<u32> {
    let (prefix, rest) = text.split_at_checked(cursor as usize)?;
    let (before, indent) = prefix.rsplit_once('\n')?;
    if !indent.trim().is_empty() || !rest.lines().next().unwrap_or_default().trim().is_empty() {
        return None;
    }
    let (tokens, _) = lexer::lex(before, file);
    tokens.iter().rfind(|t| !t.kind.is_trivia()).map(|t| t.end)
}
