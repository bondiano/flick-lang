//! `.fln` document lifecycle notifications and incremental text change helper.

use std::path::Path;

use flick_core::source::SourceMap;
use serde_json::Value;

use crate::fln_files;

use super::diagnostics::{lsp_diagnostic, publish};
use super::{Server, protocol};

impl Server {
    /// Handles LSP document lifecycle notifications for `.fln` files directly
    /// without running the Flick compiler worker thread.
    pub(super) fn notify_fln(&mut self, method: &str, params: &Value, path: &Path) {
        match method {
            "textDocument/didOpen" => {
                let text = params["textDocument"]["text"]
                    .as_str()
                    .unwrap_or("")
                    .to_owned();
                self.docs.insert(path.to_path_buf(), text);
            }
            "textDocument/didChange" => {
                let changes = params["contentChanges"].as_array();
                let text = self.docs.entry(path.to_path_buf()).or_default();
                if let Some(changes) = changes {
                    apply_changes(text, changes);
                }
            }
            "textDocument/didClose" => {
                self.docs.remove(path);
                self.versions.remove(path);
                self.send(&publish(path, &[]));
                if self.snapshots.values().any(|s| s.reads(path)) {
                    self.input_changed(path);
                }
                return;
            }
            "textDocument/didSave" => {}
            _ => return,
        }
        if let Some(version) = params["textDocument"]["version"].as_i64() {
            self.versions.insert(path.to_path_buf(), version);
        }
        self.publish_fln(path);
        if self.snapshots.values().any(|s| s.reads(path)) {
            self.input_changed(path);
        }
    }

    fn publish_fln(&mut self, path: &Path) {
        let Some(text) = self.docs.get(path) else {
            return;
        };
        let mut sources = SourceMap::default();
        let name = path.to_string_lossy();
        let file = sources.add(name.as_ref(), text.clone());
        let diags = fln_files::parse_diagnostics(file, name.as_ref(), text);
        let lsp: Vec<Value> = diags.iter().map(|d| lsp_diagnostic(&sources, d)).collect();
        self.send(&publish(path, &lsp));
    }
}

/// Applies the changes of a `textDocument/didChange` notification in order:
/// each range refers to the text as the previous changes left it.
pub(super) fn apply_changes(text: &mut String, changes: &[Value]) {
    for change in changes {
        let replacement = change["text"].as_str().unwrap_or("");
        match change.get("range") {
            Some(range) if !range.is_null() => {
                let start = protocol::offset(text, &range["start"]) as usize;
                let end = protocol::offset(text, &range["end"]) as usize;
                let start = start.min(text.len());
                let end = end.min(text.len());
                let (start, end) = if start <= end {
                    (start, end)
                } else {
                    (end, start)
                };
                text.replace_range(start..end, replacement);
            }
            _ => replacement.clone_into(text),
        }
    }
}
