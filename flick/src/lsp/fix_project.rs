//! Safe fixes beyond one document: every source the project owns, as one
//! workspace edit the editor previews before making it, and the fixes
//! inside a selection.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::{Edit, apply_fixes, taken};
use flick_core::fmt::canonical::{PASSES, safe_fixes};
use serde_json::{Value, json};

use crate::lsp::{Context, Server, analyze, builtin_index, canonical, protocol};

/// The id of the annotation that asks the editor to show the edit first.
const PREVIEW: &str = "flick.safe-fixes";

impl Server {
    /// `source.flick.project`, when asked for: every safe fix of each source
    /// the project owns, its own `src` and `test` files and no dependency's
    /// or built-in's, made and checked again until none is left, as `flick
    /// check --fix` makes them. Each change names its document's version
    /// when the document is open, and the edit asks to be previewed.
    pub(super) fn fix_project(&mut self, path: &Path, params: &Value) -> Option<Value> {
        let asked = params["context"]["only"].as_array().is_some_and(|kinds| {
            (kinds.iter().filter_map(Value::as_str))
                .any(|k| ["source", "source.flick", "source.flick.project"].contains(&k))
        });
        let Context::Project(root) = Context::of(&self.docs, path) else {
            return None;
        };
        if !asked {
            return None;
        }
        let mut docs = self.docs.clone();
        // each owned file's text before any fix, and as the fixes leave it
        let mut texts: BTreeMap<PathBuf, (String, String)> = BTreeMap::new();
        for _ in 0..PASSES {
            let snapshot = analyze(&docs, path, &mut self.caches);
            let mut made = false;
            for module in &snapshot.analysis.modules {
                let source = snapshot.sources.get(module.file);
                let at = absolute(&snapshot.root, &source.path);
                if !owned(&root, &at) {
                    continue;
                }
                let fixes = safe_fixes(&snapshot.analysis.diagnostics, module.file, &source.text);
                if fixes.is_empty() {
                    continue;
                }
                let after = apply_fixes(&source.text, fixes);
                let entry = (texts.entry(at.clone()))
                    .or_insert_with(|| (source.text.clone(), String::new()));
                entry.1.clone_from(&after);
                docs.insert(at, after);
                made = true;
            }
            if !made {
                break;
            }
        }
        let changes: Vec<Value> = (texts.into_iter())
            .filter(|(_, (before, after))| before != after)
            .map(|(at, (before, after))| {
                let end = u32::try_from(before.len()).unwrap_or(u32::MAX);
                json!({
                    "textDocument": { "uri": protocol::uri_of(&at), "version": self.versions.get(&at) },
                    "edits": [{ "range": protocol::range(&before, 0, end), "newText": after, "annotationId": PREVIEW }],
                })
            })
            .collect();
        if changes.is_empty() {
            return None;
        }
        Some(json!({
            "title": format!("fix every safe problem of the project ({} files)", changes.len()),
            "kind": "source.flick.project",
            "edit": {
                "documentChanges": changes,
                "changeAnnotations": { PREVIEW: {
                    "label": "safe fixes",
                    "description": "the fixes flick check --fix makes",
                    "needsConfirmation": true,
                } },
            },
        }))
    }

    /// The safe fixes whose edits lie inside the selection `start..end` of
    /// the document at `path`, whole fixes only, as one edit.
    pub(super) fn fix_selection(
        &mut self,
        path: &Path,
        text: &str,
        start: u32,
        end: u32,
    ) -> Option<Value> {
        if start >= end {
            return None;
        }
        let snapshot = self.snapshot_for(path);
        let file = snapshot.file(path)?;
        let inside = (safe_fixes(&snapshot.analysis.diagnostics, file, text).into_iter())
            .filter(|edits| {
                edits
                    .iter()
                    .all(|e| start <= e.span.start && e.span.end <= end)
            })
            .collect::<Vec<&[Edit]>>();
        let edits: Vec<Value> = (taken(inside).into_iter())
            .map(|e| json!({ "range": protocol::range(text, e.span.start, e.span.end), "newText": e.replacement }))
            .collect();
        if edits.is_empty() {
            return None;
        }
        Some(json!({
            "title": "make the safe fixes in the selection",
            "kind": "refactor.rewrite",
            "edit": { "documentChanges": [{
                "textDocument": { "uri": protocol::uri_of(path), "version": self.versions.get(path) },
                "edits": edits,
            }] },
        }))
    }
}

/// `path`, a source's path as the analysis names it, from the project root.
fn absolute(root: &Path, path: &str) -> PathBuf {
    canonical(&root.join(path))
}

/// Whether the project at `root` owns `path`: inside it, and neither a
/// built-in module nor a package or tool it fetched.
fn owned(root: &Path, path: &Path) -> bool {
    builtin_index(path).is_none()
        && path.starts_with(root)
        && !(path.components())
            .any(|c| matches!(c.as_os_str().to_str(), Some(".flick" | "node_modules")))
}
