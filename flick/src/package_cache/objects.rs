//! The user's content store, `cas/v1` under the cache directory, and what a
//! run read from it and gave it.

use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use flick_core::ir::identity::{
    ArtifactHash, ContentId, ContentStore, DirectoryHost, SemanticRef, StoreError, StoreHost,
    VerifiedObject,
};
use flick_core::project::Values;
use tracing::debug;

use super::Saved;

/// The store reads no object of more than 16 MiB.
const PART: usize = 15 << 20;

pub(crate) struct Objects<H = DirectoryHost> {
    store: ContentStore<H>,
    traffic: Arc<Traffic>,
}

impl Objects {
    pub(super) fn under(root: &Path, traffic: Arc<Traffic>) -> Self {
        Self::of(DirectoryHost::new(root), traffic)
    }

    /// The objects of the cache directory `root`.
    #[cfg(any(test, feature = "wasm-backends"))]
    pub(crate) fn at(root: &Path) -> Self {
        Self::under(root, Arc::default())
    }

    /// The objects of the user's cache.
    pub(crate) fn open() -> Option<Self> {
        Some(Saved::new()?.objects)
    }
}

impl<H: StoreHost + Sync> Objects<H> {
    pub(super) fn of(host: H, traffic: Arc<Traffic>) -> Self {
        let store = ContentStore::new(host);
        Self { store, traffic }
    }

    /// Counts the look for a record of objects that gave `record`.
    pub(super) fn found<T>(&self, record: Option<T>) -> Option<T> {
        self.traffic.record(record)
    }

    /// Adds to the counters of `--timings` what went through this.
    pub(crate) fn tell(&self) {
        self.traffic.tell();
    }

    /// Keeps `bytes` as some large objects, and names them in order.
    pub(crate) fn save_all(&self, bytes: &[u8]) -> Option<Vec<[u8; 32]>> {
        bytes.chunks(PART).map(|part| self.save(part)).collect()
    }

    /// The bytes that [`Self::save_all`] gave `ids` for.
    pub(crate) fn load_all(&self, ids: &[[u8; 32]]) -> Option<Vec<u8>> {
        let mut parts = ids.iter().map(|id| self.load(id));
        let first = parts.next().unwrap_or_else(|| Some(Vec::new()))?;
        parts.try_fold(first, |mut bytes, part| {
            bytes.extend(part?);
            Some(bytes)
        })
    }
}

/// What a run read from the store and gave it. A record names objects: one
/// that is missing was never made or was removed, and so was an object.
#[derive(Default)]
pub(super) struct Traffic {
    /// In objects and bytes, as all pairs here.
    read: [AtomicU64; 2],
    written: [AtomicU64; 2],
    /// Given to the store, which had them.
    shared: [AtomicU64; 2],
    missing: AtomicU64,
    damaged: AtomicU64,
    /// Records that were found, and not.
    records: [AtomicU64; 2],
}

fn count([objects, all]: &[AtomicU64; 2], bytes: &[u8]) {
    objects.fetch_add(1, Ordering::Relaxed);
    all.fetch_add(bytes.len() as u64, Ordering::Relaxed);
}

impl Traffic {
    /// Counts the look for a record that gave `found`.
    pub(super) fn record<T>(&self, found: Option<T>) -> Option<T> {
        self.records[usize::from(found.is_none())].fetch_add(1, Ordering::Relaxed);
        found
    }

    /// Tells `--timings`, zeros too: they were counted.
    pub(super) fn tell(&self) {
        let value = |of: &AtomicU64| of.load(Ordering::Relaxed);
        let [found, missing] = &self.records;
        debug!(counter = "store: records found", count = value(found));
        debug!(counter = "store: records missing", count = value(missing));
        let [objects, bytes] = &self.read;
        debug!(counter = "store: objects read", count = value(objects));
        debug!(counter = "store: bytes read", count = value(bytes));
        let missing = value(&self.missing);
        debug!(counter = "store: objects missing", count = missing);
        let damaged = value(&self.damaged);
        debug!(counter = "store: objects damaged", count = damaged);
        let [objects, bytes] = &self.written;
        debug!(counter = "store: objects written", count = value(objects));
        debug!(counter = "store: bytes written", count = value(bytes));
        let [objects, bytes] = &self.shared;
        debug!(counter = "store: objects shared", count = value(objects));
        debug!(counter = "store: bytes shared", count = value(bytes));
    }
}

impl<H: StoreHost + Sync> Values for Objects<H> {
    fn load(&self, id: &[u8; 32]) -> Option<Vec<u8>> {
        let add = |to: &AtomicU64| {
            to.fetch_add(1, Ordering::Relaxed);
        };
        let id =
            SemanticRef::from_parts(ArtifactHash::DOMAIN_TAG, ArtifactHash::SCHEMA, *id).ok()?;
        let object = match (self.store).get(ContentId::from(ArtifactHash::try_from(id).ok()?)) {
            Ok(Some(object)) => object,
            Ok(None) => {
                add(&self.traffic.missing);
                return None;
            }
            Err(StoreError::Corrupt(_)) => {
                add(&self.traffic.damaged);
                return None;
            }
            Err(_) => return None,
        };
        let bytes = object.into_payload()?;
        count(&self.traffic.read, &bytes);
        Some(bytes)
    }

    fn save(&self, bytes: &[u8]) -> Option<[u8; 32]> {
        let id = ArtifactHash::from_payload(bytes);
        // the first read of a damaged one sets it aside
        if self.store.contains(id.into()).ok()? {
            count(&self.traffic.shared, bytes);
        } else {
            let object = VerifiedObject::from_payload(id.into(), bytes).ok()?;
            self.store.put(&object).ok()?;
            count(&self.traffic.written, bytes);
        }
        Some(*id.as_bytes())
    }
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::Ordering;
    use std::{env, fs, process};

    use flick_core::ir::identity::{ArtifactHash, DirectoryHost};
    use flick_core::project::Values;

    use super::{Objects, PART};

    #[test]
    fn each_look_and_each_put_is_counted_once() {
        let root = env::temp_dir().join(format!("flick-objects-{}", process::id()));
        let _ = fs::remove_dir_all(&root);
        let objects = Objects::at(&root);
        let [one, two] = [b"one".as_slice(), b"another"].map(|bytes| {
            let id = objects.save(bytes).expect("kept");
            assert_eq!(objects.load(&id).as_deref(), Some(bytes));
            id
        });
        assert_eq!(objects.save(b"one"), Some(one));
        assert_eq!(objects.load(&[7; 32]), None);
        let damaged = ArtifactHash::from_payload(b"another");
        assert_eq!(damaged.as_bytes(), &two);
        let path = DirectoryHost::new(&root).path(damaged.into());
        fs::write(path, b"damaged").expect("written over");
        // the first look sets it aside
        assert_eq!([objects.load(&two), objects.load(&two)], [None, None]);
        assert_eq!(objects.found(Some(1)), Some(1));
        assert_eq!(objects.found(None::<u8>), None);

        let traffic = &objects.traffic;
        let pair = |[one, two]: &[_; 2]| {
            [one, two].map(|of: &super::AtomicU64| of.load(Ordering::Relaxed))
        };
        assert_eq!(pair(&traffic.written), [2, 10]);
        assert_eq!(pair(&traffic.shared), [1, 3]);
        assert_eq!(pair(&traffic.read), [2, 10]);
        assert_eq!(traffic.missing.load(Ordering::Relaxed), 2);
        assert_eq!(traffic.damaged.load(Ordering::Relaxed), 1);
        assert_eq!(pair(&traffic.records), [1, 1]);

        let large = vec![3; PART + 1];
        let ids = objects.save_all(&large).expect("kept");
        assert_eq!(ids.len(), 2);
        assert_eq!(objects.load_all(&ids), Some(large));
        assert_eq!(objects.load_all(&[ids[0], [7; 32]]), None);
        let _ = fs::remove_dir_all(&root);
    }
}
