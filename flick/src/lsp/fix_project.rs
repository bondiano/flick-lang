//! Safe fixes beyond one document: every source the project owns, as one
//! workspace edit the editor previews before making it, and the fixes
//! inside a selection.

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};

use flick_core::diagnostics::{Edit, apply_fixes, taken};
use flick_core::fmt::canonical::{PASSES, safe_fixes};
use serde_json::{Value, json};

use flick_core::project;
use flick_core::source::SourceMap;

use crate::commands::migrate;
use crate::lsp::{Context, Server, analyze, builtin_index, canonical, overlay, protocol};

/// The id of the annotation that asks the editor to show the edit first.
const PREVIEW: &str = "flick.safe-fixes";

impl Server {
    /// `source.flick.project`, when asked for: every safe fix of each source
    /// the project owns, its own `src` and `test` files and no dependency's
    /// or built-in's, made and checked again until none is left, as `flick
    /// check --fix` makes them. Each change names its document's version
    /// when the document is open, and the edit asks to be previewed.
    ///
    /// `source.flick.workspace` does the same for every member of the
    /// workspace the project is in, and `source.flick.migrate` renames the
    /// names spelled `_1`, `_2`, … as `flick migrate numbered-placeholders
    /// --write` does.
    pub(super) fn fix_project(&mut self, path: &Path, params: &Value) -> Vec<Value> {
        let only: Vec<&str> = (params["context"]["only"].as_array().into_iter().flatten())
            .filter_map(Value::as_str)
            .collect();
        let asked =
            |kind: &str| (only.iter()).any(|k| ["source", "source.flick", kind].contains(k));
        let Context::Project(root) = Context::of(&self.docs, path) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        if asked("source.flick.project") {
            let texts = self.fixed_project(path, &root);
            out.extend(self.previewed(
                texts,
                "fix every safe problem of the project",
                "source.flick.project",
            ));
        }
        if asked("source.flick.workspace") {
            let host = overlay(&self.docs);
            let workspace = project::workspace::find(&host, &mut SourceMap::default(), &root)
                .ok()
                .flatten();
            if let Some(workspace) = workspace.filter(|w| w.members.len() > 1) {
                let mut texts = BTreeMap::new();
                for member in &workspace.members {
                    let member = canonical(&workspace.root.join(member));
                    texts.extend(self.fixed_project(&member.join(project::CONFIG_FILE), &member));
                }
                out.extend(self.previewed(
                    texts,
                    "fix every safe problem of the workspace",
                    "source.flick.workspace",
                ));
            }
        }
        if asked("source.flick.migrate") {
            out.extend(self.migration(path, &root));
        }
        out
    }

    /// The text before and after the safe fixes of each source the project
    /// at `root` owns, analysed through `anchor`, a path inside it.
    fn fixed_project(&mut self, anchor: &Path, root: &Path) -> BTreeMap<PathBuf, (String, String)> {
        let mut docs = self.docs.clone();
        let mut texts: BTreeMap<PathBuf, (String, String)> = BTreeMap::new();
        for _ in 0..PASSES {
            let snapshot = analyze(&docs, anchor, &mut self.caches);
            let mut made = false;
            for module in &snapshot.analysis.modules {
                let source = snapshot.sources.get(module.file);
                let at = absolute(&snapshot.root, &source.path);
                if !owned(root, &at) {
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
        texts
    }

    /// The renames of `flick migrate numbered-placeholders` in the project
    /// at `root`, over the open documents, as one previewed edit.
    fn migration(&mut self, path: &Path, root: &Path) -> Option<Value> {
        let snapshot = self.snapshot_for(path);
        let files: Vec<(PathBuf, String)> = (snapshot.analysis.modules.iter())
            .map(|m| snapshot.sources.get(m.file))
            .map(|source| (absolute(&snapshot.root, &source.path), source.text.clone()))
            .filter(|(at, _)| owned(root, at))
            .collect();
        if !files
            .iter()
            .any(|(_, text)| text.contains("_1") || text.contains("_2"))
        {
            return None;
        }
        let host = overlay(&self.docs);
        let found = project::discover(&host, &mut SourceMap::default(), root, None)
            .ok()
            .flatten();
        let project = found.as_ref();
        let before: BTreeMap<PathBuf, String> = files.iter().cloned().collect();
        let texts = (migrate::migrated(&files, project).into_iter())
            .filter_map(|(at, after)| Some((at.clone(), (before.get(&at)?.clone(), after))))
            .collect();
        self.previewed(
            texts,
            "rename the names spelled `_1`, `_2`, …",
            "source.flick.migrate",
        )
    }

    /// One action titled `title` of `kind` replacing each file's text by its
    /// new one, versioned when the file is open, asking to be previewed.
    fn previewed(
        &self,
        texts: BTreeMap<PathBuf, (String, String)>,
        title: &str,
        kind: &str,
    ) -> Option<Value> {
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
            "title": format!("{title} ({} files)", changes.len()),
            "kind": kind,
            "edit": { "documentChanges": changes, "changeAnnotations": annotation() },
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

/// A rewrite that changes a signature, as one edit the editor previews:
/// each file's edits, versioned by `versions` when the file is open.
pub(super) fn signature_edit(
    versions: &HashMap<PathBuf, i64>,
    sources: &SourceMap,
    edits: &[Edit],
) -> Value {
    let mut by_file: BTreeMap<String, Vec<Value>> = BTreeMap::new();
    for e in edits {
        let source = sources.get(e.span.file);
        (by_file.entry(source.path.clone()).or_default()).push(json!({
            "range": protocol::range(&source.text, e.span.start, e.span.end),
            "newText": e.replacement,
            "annotationId": PREVIEW,
        }));
    }
    let changes: Vec<Value> = (by_file.into_iter())
            .map(|(path, edits)| {
                let at = PathBuf::from(&path);
                json!({ "textDocument": { "uri": protocol::uri_of(&at), "version": versions.get(&at) }, "edits": edits })
            })
            .collect();
    json!({ "documentChanges": changes, "changeAnnotations": annotation() })
}

/// The annotation that asks the editor to show an edit before making it.
fn annotation() -> Value {
    json!({ PREVIEW: {
        "label": "previewed change",
        "description": "a change the editor shows before making it",
        "needsConfirmation": true,
    } })
}

/// `path`, a source's path as the analysis names it, from the project root.
fn absolute(root: &Path, path: &str) -> PathBuf {
    canonical(&root.join(path))
}

/// Whether the project at `root` owns `path`: inside it, and neither a
/// built-in module nor a package it fetched into `.flick`.
fn owned(root: &Path, path: &Path) -> bool {
    builtin_index(path).is_none()
        && path.starts_with(root)
        && !(path.components()).any(|c| c.as_os_str() == ".flick")
}
