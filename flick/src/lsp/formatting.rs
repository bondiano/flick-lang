//! `textDocument/formatting`: the canonical function forms the analysis of
//! the open documents verifies, then the layout, as `flick fmt` writes them.

use std::collections::HashMap;
use std::path::Path;
use std::sync::Arc;

use flick_core::diagnostics::Diagnostic;
use flick_core::fmt;
use flick_core::fmt::canonical::{self, shortenings};
use flick_core::plugin::Expander;
use flick_core::source::FileId;

/// A text's diagnostics and the file it was read as.
type Analysis = Option<(Vec<Diagnostic>, FileId)>;
use serde_json::{Value, json};

use super::Reply;
use crate::fln_files;
use crate::lsp::{Server, analyze, protocol};

impl Server {
    pub(super) fn formatting(&mut self, params: &Value) -> Reply {
        let (path, text) = self.document(params)?;
        if fln_files::is_fln_path(&path) {
            let name = path.to_string_lossy();
            let Ok(formatted) = fln_files::format_fln(FileId::default(), name.as_ref(), &text)
            else {
                return Ok(Value::Null);
            };
            let end = u32::try_from(text.len()).unwrap_or(u32::MAX);
            return Ok(json!([{ "range": protocol::range(&text, 0, end), "newText": formatted }]));
        }
        // the plugins of the module's blocks, as the analysis loaded them
        let snapshot = self.snapshot_for(&path);
        let plugins: HashMap<String, Arc<dyn Expander>> = (snapshot.file(&path))
            .and_then(|file| snapshot.analysis.modules.iter().find(|m| m.file == file))
            .map(|m| m.editing.iter())
            .into_iter()
            .flatten()
            .map(|b| (b.block.head.clone(), Arc::clone(&b.plugin)))
            .collect();
        let shorter = (snapshot.file(&path))
            .is_some_and(|f| !shortenings(&snapshot.analysis.diagnostics, f, &text).is_empty());
        let canonical = if shorter {
            self.canonical(&path, &text)
        } else {
            text.clone()
        };
        let plugin_of = |head: &str| plugins.get(head).cloned();
        let Ok(formatted) = fmt::format_with(&canonical, FileId::default(), &plugin_of) else {
            return Ok(Value::Null);
        };
        let end = u32::try_from(text.len()).unwrap_or(u32::MAX);
        Ok(json!([{ "range": protocol::range(&text, 0, end), "newText": formatted }]))
    }

    /// `text`, the document at `path`, in its canonical function forms: the
    /// shorter forms the analysis of the open documents offers, analysed
    /// again with them until none is left. Each pass reuses the analysis
    /// caches, so only the changed module and what depends on it is checked.
    fn canonical(&mut self, path: &Path, text: &str) -> String {
        self.settled(path, text, |t, analyze| canonical::canonical(t, analyze))
    }

    /// `source.fixAll.flick`, when the client asks for it: the document with
    /// every safe fix the analysis of the open documents verifies, made and
    /// analysed again until none is left, as `flick check --fix` makes them.
    /// The edit names the document's version, so a client drops it once the
    /// document has changed.
    ///
    /// `source.fixAll.flick.canonical`, asked for by name or with `source`,
    /// makes the canonical forms of `FLICK-T097` and `FLICK-T141` alone.
    pub(super) fn fix_all(&mut self, path: &Path, text: &str, params: &Value) -> Vec<Value> {
        let only: Vec<&str> = (params["context"]["only"].as_array().into_iter().flatten())
            .filter_map(Value::as_str)
            .collect();
        let every =
            (only.iter()).any(|k| ["source", "source.fixAll", "source.fixAll.flick"].contains(k));
        let shorter =
            (only.iter()).any(|k| ["source", "source.fixAll.flick.canonical"].contains(k));
        let snapshot = self.snapshot_for(path);
        let Some(file) = snapshot.file(path) else {
            return Vec::new();
        };
        let diagnostics = &snapshot.analysis.diagnostics;
        let every = every && !canonical::safe_fixes(diagnostics, file, text).is_empty();
        let shorter = shorter && !canonical::shortenings(diagnostics, file, text).is_empty();
        let end = u32::try_from(text.len()).unwrap_or(u32::MAX);
        let version = self.versions.get(path).copied();
        let action = |title: &str, kind: &str, fixed: String| {
            json!({
                "title": title,
                "kind": kind,
                "edit": { "documentChanges": [{
                    "textDocument": { "uri": protocol::uri_of(path), "version": version },
                    "edits": [{ "range": protocol::range(text, 0, end), "newText": fixed }],
                }] },
            })
        };
        let mut out = Vec::new();
        if every {
            let fixed = self.settled(path, text, |t, analyze| canonical::fixed(t, analyze));
            out.push(action(
                "fix every safe problem",
                "source.fixAll.flick",
                fixed,
            ));
        }
        if shorter {
            let fixed = self.canonical(path, text);
            out.push(action(
                "write the shorter function forms",
                "source.fixAll.flick.canonical",
                fixed,
            ));
        }
        out
    }

    /// `text`, the document at `path`, settled by `settle` over the analyses
    /// of the open documents with it in place.
    fn settled(
        &mut self,
        path: &Path,
        text: &str,
        settle: impl FnOnce(&str, &mut dyn FnMut(&str) -> Analysis) -> Result<String, String>,
    ) -> String {
        let mut docs = self.docs.clone();
        let caches = &mut self.caches;
        settle(text, &mut |current: &str| {
            docs.insert(path.to_owned(), current.to_owned());
            let snapshot = analyze(&docs, path, caches);
            let file = snapshot.file(path)?;
            Some((snapshot.analysis.diagnostics, file))
        })
        // each pass made only verified forms, so the text reached is kept
        .unwrap_or_else(|reached| reached)
    }
}
