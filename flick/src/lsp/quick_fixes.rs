//! Diagnostic fixes intersecting the requested range in an open document.

use std::collections::HashMap;

use flick_core::source::FileId;
use serde_json::{Value, json};

use super::{Snapshot, changes, lsp_diagnostic};

pub(super) fn in_range(snapshot: &Snapshot, file: FileId, start: u32, end: u32) -> Vec<Value> {
    let mut actions: Vec<Value> = Vec::new();
    let mut shared = HashMap::<_, (_, usize)>::new();
    for d in &snapshot.analysis.diagnostics {
        let Some(span) = d.span.filter(|s| s.file == file) else {
            continue;
        };
        if span.end < start || end < span.start {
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
