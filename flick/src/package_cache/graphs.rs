//! What the checks of a project keep between processes: a graph of what
//! each module's check read, and in the content store the values they gave.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, PoisonError};

use flick_core::ir::identity::{
    ArtifactHash, ContentId, ContentStore, DirectoryHost, SemanticRef, VerifiedObject,
};
use flick_core::project::{ModuleCache, ModuleStore, PACKAGE_GRAPH, Values};

use crate::cache::verified;
use crate::saved;

const PREFIX: &str = "graph-";

/// The kind of a graph's record, which a checksum binds to its name.
const RECORD: &str = "module-graph-v1";

/// The size past which a file is no graph.
const LIMIT: usize = 256 << 20;

/// How many graphs the cache keeps, one for each project and kind of check:
/// those written last.
const KEPT: usize = 64;

/// The same for the graphs of packages. One project may take many, and they
/// are to leave no graph of a project out.
const KEPT_PACKAGES: usize = 256;

/// The size of the objects the cache keeps.
const OBJECTS: u64 = 2 << 30;

struct Objects(ContentStore<DirectoryHost>);

impl Values for Objects {
    fn load(&self, id: &[u8; 32]) -> Option<Vec<u8>> {
        let id =
            SemanticRef::from_parts(ArtifactHash::DOMAIN_TAG, ArtifactHash::SCHEMA, *id).ok()?;
        self.0
            .get(ContentId::from(ArtifactHash::try_from(id).ok()?))
            .ok()??
            .payload()
    }

    fn save(&self, bytes: &[u8]) -> Option<[u8; 32]> {
        let id = ArtifactHash::from_payload(bytes);
        let object = VerifiedObject::from_payload(id.into(), bytes).ok()?;
        self.0.put(&object).ok()?;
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
}

impl Graphs {
    pub(super) fn new(root: &Path, compiler: &str) -> Self {
        Self {
            root: root.to_owned(),
            binary: format!("{PREFIX}{compiler}-"),
            pending: Arc::default(),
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
                pending
                    .get(name)
                    .cloned()
                    .or_else(|| verified::read(&file(name), RECORD, name, LIMIT))
            }),
            save: Box::new(move |name, bytes| {
                let mut pending = kept.lock().unwrap_or_else(PoisonError::into_inner);
                pending.insert(name.to_owned(), bytes.to_vec());
            }),
            values: Box::new(Objects(ContentStore::new(DirectoryHost::new(&self.root)))),
        })
    }

    /// Writes the graphs of the run if `valid`: the texts they tell of are
    /// still the ones it read. Values name their own bytes, so those of a
    /// run that is not are only of no use.
    pub(super) fn publish(self, valid: impl FnOnce() -> bool) {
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
