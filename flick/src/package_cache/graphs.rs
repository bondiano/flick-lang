//! What the checks of a project keep between processes: a graph of what
//! each module's check read, and in the content store the values they gave.

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::SystemTime;

use flick_core::ir::identity::DirectoryHost;
use flick_core::project::{ModuleCache, ModuleStore, PACKAGE_GRAPH, graphs_of, store};
use tracing::debug;

use super::objects::{Objects, Traffic};
#[cfg(feature = "wasm-backends")]
use crate::cache::step_cache;
use crate::cache::verified;
use crate::saved;

const PREFIX: &str = "graph-";

/// The kind of a graph's record, which a checksum binds to its name.
const RECORD: &str = "module-graph-v1";

/// The size past which a file is no graph.
const LIMIT: usize = 256 << 20;

/// How many graphs the cache keeps, one for each project and kind of check:
/// those used last.
const KEPT: usize = 64;

/// The same for the graphs of packages. One project may take many, and they
/// are to leave no graph of a project out.
const KEPT_PACKAGES: usize = 256;

/// The other directories of single results, and how many each keeps.
const RESULTS: [(&str, usize); 3] = [
    ("plugins", 4096),
    ("go-specialization-page-v1", 1024),
    ("runtime-archives", 64),
];

/// The size of the objects the cache keeps.
const OBJECTS: u64 = 2 << 30;

/// The graphs of one compiler under the cache directory `root`.
pub(super) struct Graphs {
    root: PathBuf,
    /// The start of this compiler's file names.
    binary: String,
    /// The graphs of this run, written once it is over.
    pending: Arc<Mutex<BTreeMap<String, Vec<u8>>>>,
    traffic: Arc<Traffic>,
}

impl Graphs {
    pub(super) fn new(root: &Path, compiler: &str) -> Self {
        Self {
            root: root.to_owned(),
            binary: format!("{PREFIX}{compiler}-"),
            pending: Arc::default(),
            traffic: Arc::default(),
        }
    }

    /// Where the graphs of projects are, and those of packages.
    fn dirs(&self) -> [(PathBuf, usize); 2] {
        [("graphs", KEPT), ("package-graphs", KEPT_PACKAGES)]
            .map(|(dir, kept)| (self.root.join(dir), kept))
    }

    fn files(&self) -> impl Fn(&str) -> PathBuf + Send + Sync + 'static {
        let ([(graphs, _), (packages, _)], binary) = (self.dirs(), self.binary.clone());
        move |name| {
            let dir = if name.starts_with(PACKAGE_GRAPH) {
                &packages
            } else {
                &graphs
            };
            dir.join(format!("{binary}{name}"))
        }
    }

    /// A cache that starts from what earlier processes kept.
    pub(super) fn cache(&self, salt: String) -> ModuleCache {
        let file = self.files();
        let (read, kept) = (Arc::clone(&self.pending), Arc::clone(&self.pending));
        let traffic = Arc::clone(&self.traffic);
        ModuleCache::stored(ModuleStore {
            salt,
            load: Box::new(move |name| {
                let pending = read.lock().unwrap_or_else(PoisonError::into_inner);
                pending.get(name).cloned().or_else(|| {
                    let path = file(name);
                    let bytes = traffic.record(verified::read(&path, RECORD, name, LIMIT))?;
                    // one that is used stays, also when it has nothing new
                    let _ = File::open(&path).and_then(|f| f.set_modified(SystemTime::now()));
                    Some(bytes)
                })
            }),
            save: Box::new(move |name, bytes| {
                let mut pending = kept.lock().unwrap_or_else(PoisonError::into_inner);
                pending.insert(name.to_owned(), bytes.to_vec());
            }),
            values: Box::new(Objects::under(&self.root, Arc::clone(&self.traffic))),
        })
    }

    /// The graph of the project at `root` that a run used last.
    pub(super) fn last_of(&self, root: &Path) -> Option<Vec<u8>> {
        let start = graphs_of(root);
        let [(graphs, _), _] = self.dirs();
        let files = fs::read_dir(&graphs).ok()?.flatten();
        let (_, name) = files
            .filter_map(|file| {
                let name = file.file_name().into_string().ok()?;
                let name = name.strip_prefix(&self.binary)?.to_owned();
                let used = file.metadata().ok()?.modified().ok()?;
                name.starts_with(&start).then_some((used, name))
            })
            .max()?;
        let path = graphs.join(format!("{}{name}", self.binary));
        verified::read(&path, RECORD, &name, LIMIT)
    }

    /// Writes the graphs of the run if `valid`: the texts they tell of are
    /// still the ones it read. Values name their own bytes, so those of a
    /// run that is not are only of no use.
    pub(super) fn publish(self, valid: impl FnOnce() -> bool) {
        self.traffic.tell();
        let file = self.files();
        let pending = (self.pending.lock()).unwrap_or_else(PoisonError::into_inner);
        if pending.is_empty() || !valid() {
            return;
        }
        for (name, bytes) in &*pending {
            let _ = verified::write(&file(name), RECORD, name, bytes.clone());
        }
        // other compilers' graphs are stale once this one writes its own
        for (dir, kept) in self.dirs() {
            saved::evict_others(&dir, PREFIX, &self.binary);
            saved::keep_newest(&dir, kept);
        }
        // a policy of trust gives packages and graphs a directory of their own
        let shared = store::cache_dir().filter(|dir| *dir != self.root);
        for root in shared.iter().chain([&self.root]) {
            tidy(root);
        }
    }
}

/// Once a day, removes from the cache directory `root` what is beyond its
/// limits and what no version uses.
fn tidy(root: &Path) {
    if !saved::is_due(&root.join("cas").join("trimmed")) {
        return;
    }
    saved::retire(root);
    for (dir, kept) in RESULTS {
        saved::keep_newest(&root.join(dir), kept);
    }
    #[cfg(feature = "wasm-backends")]
    step_cache::trim(root);
    let host = DirectoryHost::new(root);
    host.sweep();
    let Some(trimmed) = host.trim(OBJECTS) else {
        return debug!(store = "in use: nothing is removed today");
    };
    debug!(counter = "store: objects removed", count = trimmed.removed);
    debug!(counter = "store: bytes removed", count = trimmed.freed);
    debug!(counter = "store: bytes kept", count = trimmed.kept);
}
