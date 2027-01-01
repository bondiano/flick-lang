//! What the checks of a project keep between processes: a graph of what
//! each module's check read, and in the content store the values they gave.

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::SystemTime;

use flick_core::ir::identity::{
    ArtifactHash, ContentId, ContentStore, DirectoryHost, SemanticRef, VerifiedObject,
};
use flick_core::project::{ModuleCache, ModuleStore, PACKAGE_GRAPH, Values, graphs_of};
use tracing::debug;

use super::Saved;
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

/// The size of the objects the cache keeps.
const OBJECTS: u64 = 2 << 30;

pub(crate) struct Objects {
    store: ContentStore<DirectoryHost>,
    traffic: Arc<Traffic>,
}

impl Objects {
    fn under(root: &Path, traffic: Arc<Traffic>) -> Self {
        let store = ContentStore::new(DirectoryHost::new(root));
        Self { store, traffic }
    }

    /// The objects of the user's cache.
    pub(crate) fn open() -> Option<Self> {
        Some(Self::under(&Saved::new()?.root, Arc::default()))
    }

    /// Adds to the counters of `--timings` what went through this.
    pub(crate) fn tell(&self) {
        self.traffic.tell();
    }
}

/// What a run read from the store and gave it, in objects and bytes.
#[derive(Default)]
struct Traffic {
    read: [AtomicU64; 2],
    written: [AtomicU64; 2],
}

fn count([objects, all]: &[AtomicU64; 2], bytes: &[u8]) {
    objects.fetch_add(1, Ordering::Relaxed);
    all.fetch_add(bytes.len() as u64, Ordering::Relaxed);
}

impl Traffic {
    /// Tells `--timings`, zeros too: they were counted.
    fn tell(&self) {
        let value = |of: &AtomicU64| of.load(Ordering::Relaxed);
        let [objects, bytes] = &self.read;
        debug!(counter = "store: objects read", count = value(objects));
        debug!(counter = "store: bytes read", count = value(bytes));
        let [objects, bytes] = &self.written;
        debug!(counter = "store: objects written", count = value(objects));
        debug!(counter = "store: bytes written", count = value(bytes));
    }
}

impl Values for Objects {
    fn load(&self, id: &[u8; 32]) -> Option<Vec<u8>> {
        let id =
            SemanticRef::from_parts(ArtifactHash::DOMAIN_TAG, ArtifactHash::SCHEMA, *id).ok()?;
        let bytes = (self.store)
            .get(ContentId::from(ArtifactHash::try_from(id).ok()?))
            .ok()??
            .into_payload()?;
        count(&self.traffic.read, &bytes);
        Some(bytes)
    }

    fn save(&self, bytes: &[u8]) -> Option<[u8; 32]> {
        let id = ArtifactHash::from_payload(bytes);
        // the first read of a damaged one sets it aside
        if !self.store.contains(id.into()).ok()? {
            let object = VerifiedObject::from_payload(id.into(), bytes).ok()?;
            self.store.put(&object).ok()?;
            count(&self.traffic.written, bytes);
        }
        Some(*id.as_bytes())
    }
}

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
        ModuleCache::stored(ModuleStore {
            salt,
            load: Box::new(move |name| {
                let pending = read.lock().unwrap_or_else(PoisonError::into_inner);
                pending.get(name).cloned().or_else(|| {
                    let path = file(name);
                    let bytes = verified::read(&path, RECORD, name, LIMIT)?;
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
        if saved::is_due(&self.root.join("cas").join("trimmed")) {
            DirectoryHost::new(&self.root).trim(OBJECTS);
        }
    }
}
