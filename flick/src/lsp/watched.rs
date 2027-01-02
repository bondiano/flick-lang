//! Files on disk outside the editor changed: which analyses read them, and
//! which of what the server keeps can no longer be trusted.

use std::collections::HashSet;
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};

use flick_core::project;
use serde_json::Value;

use super::snapshot::canonical;
use super::{Context, Server, protocol};

impl Server {
    /// Analyzes anew what read a file whose text changed. A cached module is
    /// compared with the text of its source, so only a file of another kind
    /// drops the cache of its context, and a manifest drops them all.
    pub(super) fn watched_files(&mut self, params: &Value) {
        let mut contexts = HashSet::new();
        let mut manifest = false;
        for change in params["changes"].as_array().into_iter().flatten() {
            let Some(path) = change["uri"].as_str().and_then(protocol::path_of) else {
                continue;
            };
            let settings = path.file_name() == Some(OsStr::new(project::CONFIG_FILE));
            if !settings && self.holds(&path) {
                continue;
            }
            self.input_changed(&path);
            manifest |= settings;
            let context = Context::of(&self.docs, &path);
            if path.extension() != Some(OsStr::new("fl")) {
                self.worker.clear(Some(context.clone()));
                self.caches.remove(&context);
            }
            contexts.insert(context);
        }
        if manifest {
            self.worker.clear(None);
            self.caches.clear();
            self.snapshots.clear();
            self.latest = None;
            self.pending.clear();
        } else {
            for context in &contexts {
                self.snapshots.remove(context);
                self.pending.remove(context);
            }
        }
        let open: Vec<PathBuf> = self.docs.keys().cloned().collect();
        for path in open {
            if manifest || contexts.contains(&Context::of(&self.docs, &path)) {
                self.refresh(&path);
            }
        }
    }

    /// Whether the file `path` holds the text the server already reads for
    /// it. A client that watches files reports the save of an open document
    /// too, and that changes nothing.
    fn holds(&self, path: &Path) -> bool {
        let physical = canonical(path);
        let same = |other: &Path| other == path || canonical(other) == physical;
        let open = (self.docs.iter()).find_map(|(doc, text)| same(doc).then_some(text));
        let read: Vec<&String> = match open {
            Some(text) => vec![text],
            // an analysis still running may have read another text
            None if !self.pending.is_empty() => return false,
            None => (self.snapshots.values())
                .filter_map(|snapshot| Some(&snapshot.sources.get(snapshot.file(path)?).text))
                .collect(),
        };
        !read.is_empty()
            && fs::read(path).is_ok_and(|disk| read.iter().all(|text| text.as_bytes() == disk))
    }
}
