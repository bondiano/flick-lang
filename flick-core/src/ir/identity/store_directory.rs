//! A store host that keeps each object as a file under a root the embedder
//! chooses, shared by every process and project that opens it.
//!
//! ```text
//! <root>/cas/v1/objects/<first digest byte>/<wire address>
//! ```
//!
//! Both names are lowercase hex: the file is named by the object's whole
//! 36-byte wire address, so only a [`ContentId`] names a path, and its
//! domain and schema are part of the name. `v1` is the layout's version; a
//! later layout lives beside it.
//!
//! An object is written to a locked staging file in its own directory and
//! renamed into place, so no process reads part of one; a rename within a
//! directory does not wait on the filesystem-wide lock of a rename across
//! directories. A killed writer leaves its staging file, which
//! [`DirectoryHost::sweep`] removes once it is old and unlocked.
//! Nothing is synced to the disk: after a power loss an object may be
//! missing or torn, and the store's verification turns either into a miss
//! that the next put repairs. A root the process cannot write still serves
//! its objects, and every put fails, so the caller computes without the
//! store.

use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime};

use super::SemanticRef;
use super::store::{ContentId, StoreHost};

/// The prefix of a file being written. No object's name starts with it.
const STAGING: &str = ".staging-";

/// How old an unlocked staging file is before a sweep removes it. The age
/// also covers the moment between creating the file and locking it.
const ABANDONED: Duration = Duration::from_hours(1);

static NEXT_STAGING: AtomicU64 = AtomicU64::new(0);

/// The objects of a directory, in layout `v1`.
#[derive(Clone, Debug)]
pub struct DirectoryHost {
    objects: PathBuf,
}

impl DirectoryHost {
    /// The version of the layout, the directory under `<root>/cas`.
    pub const LAYOUT: &'static str = "v1";

    /// The store under `root`. Nothing is created until the first put.
    pub fn new(root: &Path) -> Self {
        Self {
            // `cas` keeps the objects apart from other caches under the root
            objects: root.join("cas").join(Self::LAYOUT).join("objects"),
        }
    }

    /// Removes the staging files that killed writers left. Puts never wait
    /// on it; call it from time to time, for example when collecting garbage.
    /// Any failure leaves the file to the next sweep.
    pub fn sweep(&self) {
        let Ok(shards) = fs::read_dir(&self.objects) else {
            return;
        };
        for shard in shards.flatten() {
            for entry in fs::read_dir(shard.path()).into_iter().flatten().flatten() {
                let name = entry.file_name();
                if name.as_encoded_bytes().starts_with(STAGING.as_bytes()) {
                    remove_abandoned(&entry.path());
                }
            }
        }
    }

    /// Where the object `id` names is kept.
    pub fn path(&self, id: ContentId) -> PathBuf {
        const DIGITS: &[u8; 16] = b"0123456789abcdef";
        let mut name = String::with_capacity(72);
        for byte in SemanticRef::from(id).to_wire() {
            name.push(char::from(DIGITS[usize::from(byte >> 4)]));
            name.push(char::from(DIGITS[usize::from(byte & 0xf)]));
        }
        // the first digest byte follows the protocol, algorithm, domain and schema
        self.objects.join(&name[8..10]).join(name)
    }
}

/// Whether the file at `path` holds exactly `bytes`.
fn holds(path: &Path, bytes: &[u8]) -> io::Result<bool> {
    let mut file = match File::open(path) {
        Ok(file) => file,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(false),
        Err(error) => return Err(error),
    };
    if file.metadata()?.len() != u64::try_from(bytes.len()).unwrap_or(u64::MAX) {
        return Ok(false);
    }
    let mut kept = Vec::with_capacity(bytes.len());
    file.read_to_end(&mut kept)?;
    Ok(kept == bytes)
}

/// Removes the staging file at `path` if it is old and no writer holds its
/// lock; the age is read again under the lock in case a writer reused the name.
fn remove_abandoned(path: &Path) {
    let old = |modified: io::Result<SystemTime>| {
        modified.is_ok_and(|at| at.elapsed().is_ok_and(|age| age >= ABANDONED))
    };
    if let Ok(file) = File::options().write(true).open(path)
        && old(file.metadata().and_then(|meta| meta.modified()))
        && file.try_lock().is_ok()
        && old(fs::metadata(path).and_then(|meta| meta.modified()))
    {
        let _ = fs::remove_file(path);
    }
}

/// A new staging file in `dir`, which is created if missing.
fn staging(dir: &Path) -> io::Result<(PathBuf, File)> {
    loop {
        let n = NEXT_STAGING.fetch_add(1, Ordering::Relaxed);
        let path = dir.join(format!("{STAGING}{}-{n}", process::id()));
        match File::create_new(&path) {
            Ok(file) => return Ok((path, file)),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            Err(error) if error.kind() == io::ErrorKind::NotFound => fs::create_dir_all(dir)?,
            Err(error) => return Err(error),
        }
    }
}

impl StoreHost for DirectoryHost {
    fn contains(&self, id: ContentId) -> io::Result<bool> {
        self.path(id).try_exists()
    }

    fn read(&self, id: ContentId) -> io::Result<Option<Vec<u8>>> {
        match fs::read(self.path(id)) {
            Ok(bytes) => Ok(Some(bytes)),
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(error) => Err(error),
        }
    }

    fn write(&self, id: ContentId, bytes: &[u8]) -> io::Result<()> {
        let path = self.path(id);
        // another project or process may have kept it already
        if holds(&path, bytes)? {
            return Ok(());
        }
        let dir = path.parent().expect("an object has a shard directory");
        let (staged, mut file) = staging(dir)?;
        // a sweep leaves a locked file alone; without file locks the put goes
        // on. The lock ends before the rename, since on Windows it would keep
        // other processes from reading the object, and the file is then too
        // young for a sweep.
        let _ = file.lock();
        let written = file.write_all(bytes);
        drop(file);
        let published = written.and_then(|()| fs::rename(&staged, &path));
        if published.is_err() {
            let _ = fs::remove_file(&staged);
        }
        published
    }
}
