//! Compute a `WorkspaceEdit` against the old URIs before an editor moves files.
//! Each member contributes only edits to its own sources, using open buffers.

use std::collections::{BTreeMap, HashSet};
use std::path::{Path, PathBuf};

use flick_core::project;
use flick_core::source::SourceMap;
use serde_json::{Value, json};

use super::{changes, ide};
use crate::lsp::{Context, Server, analyze, canonical, members, overlay, protocol};

struct FileMove {
    home: PathBuf,
    path: PathBuf,
    old: String,
    new: String,
}

impl Server {
    pub(super) fn will_rename_files(&mut self, params: &Value) -> Option<Value> {
        let mut projects = BTreeMap::<PathBuf, Vec<FileMove>>::new();
        let mut destinations = HashSet::new();
        let mut paths = HashSet::new();
        for file in params["files"].as_array()? {
            let from = protocol::path_of(file["oldUri"].as_str()?)?;
            let to = protocol::path_of(file["newUri"].as_str()?)?;
            if !from.is_absolute() || !to.is_absolute() {
                return None;
            }
            let path = canonical(&from);
            let destination = canonical(&to);
            if path == destination {
                continue;
            }
            let Context::Project(home) = Context::of(&self.docs, &path) else {
                return None;
            };
            if destination.exists()
                || self.docs.keys().any(|p| canonical(p) == destination)
                || Context::of(&self.docs, &destination) != Context::Project(home.clone())
                || !paths.insert(path.clone())
            {
                return None;
            }
            let (old, new) = self.module_names(&path, &destination)?;
            if !destinations.insert((home.clone(), new.clone())) {
                return None;
            }
            projects.entry(home.clone()).or_default().push(FileMove {
                home,
                path,
                old,
                new,
            });
        }

        let mut work = BTreeMap::<PathBuf, Vec<&FileMove>>::new();
        for (home, files) in &projects {
            work.entry(home.clone()).or_default().extend(files);
            for member in members::dependents(&self.docs, home) {
                work.entry(member).or_default().extend(files);
            }
        }
        let mut result = serde_json::Map::new();
        for (dir, files) in work {
            let snapshot = analyze(
                &self.docs,
                &dir.join(project::CONFIG_FILE),
                &mut self.caches,
            );
            let mut moves = Vec::new();
            for file in files {
                if dir == file.home {
                    let owner = snapshot.analysis.by_file(snapshot.file(&file.path)?)?;
                    if owner.name != file.old || owner.inline || owner.package.is_some() {
                        return None;
                    }
                } else if let Some(module) = snapshot.analysis.module(&file.old) {
                    if canonical(&module.path) != file.path || module.interface.private {
                        continue;
                    }
                } else if !snapshot.analysis.packages.contains_key(&file.old) {
                    continue;
                }
                moves.push((file.old.as_str(), file.new.as_str()));
            }
            let mut edits = ide(&snapshot).module_rename_edits(&moves)?;
            edits.sort_by_key(|e| (e.span.file, e.span.start, e.span.end));
            if edits.windows(2).any(|pair| {
                let a = pair[0].span;
                let b = pair[1].span;
                a.file == b.file && (a.end > b.start || a.start == b.start)
            }) {
                return None;
            }
            for (uri, document) in changes(&snapshot.sources, &edits) {
                if result.insert(uri, document).is_some() {
                    return None;
                }
            }
        }
        (!result.is_empty()).then(|| json!({ "changes": result }))
    }

    /// The project can customize all three roots. Only paths within the same
    /// root retain the module's visibility and identity as a source/test/proof.
    fn module_names(&self, from: &Path, to: &Path) -> Option<(String, String)> {
        let project = project::discover(
            &overlay(&self.docs),
            &mut SourceMap::default(),
            from.parent()?,
            None,
        )
        .ok()??;
        [
            project.source_root(),
            project.test_root(),
            project.proof_root(),
        ]
        .iter()
        .find_map(|dir| {
            let base = canonical(dir);
            Some((
                project::module_name(from.strip_prefix(&base).ok()?)?,
                project::module_name(to.strip_prefix(&base).ok()?)?,
            ))
        })
    }
}
