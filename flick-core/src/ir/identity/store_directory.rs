//! A store host that keeps each object as a file under a root the embedder
//! chooses, shared by every process and project that opens it.
//!
//! ```text
//! <root>/cas/v1/objects/<first digest byte>/<wire address>
//! <root>/cas/v1/quarantine/<wire address>-<process>-<n>
//! <root>/cas/v1/lock
//! <root>/cas/v1/repair
//! <root>/actions/v1/<first digest byte>/<action key>
//! ```
//!
//! Both names are lowercase hex: the file is named by the object's whole
//! 36-byte wire address, so only a [`ContentId`] names a path, and its
//! domain and schema are part of the name. `v1` is the layout's version; a
//! later layout lives beside it. The records of actions are no objects, so
//! they live apart from them, in their own versioned directory, each named
//! by its action's key.
//!
//! An object or a record is written to a locked staging file in its own directory and
//! renamed into place, so no process reads part of one; a rename within a
//! directory does not wait on the filesystem-wide lock of a rename across
//! directories. A killed writer leaves its staging file, which
//! [`DirectoryHost::sweep`] removes once it is old and unlocked.
//! Nothing is synced to the disk: after a power loss an object may be
//! missing or torn, and the store's verification turns either into a miss
//! that the next put repairs. A root the process cannot write still serves
//! its objects, and every put fails, so the caller computes without the
//! store.
//!
//! A read that finds other bytes than the object moves the file into
//! `quarantine`, where it stays a week for inspection, so later reads miss
//! until a put keeps the object again. Whoever moves or replaces bad bytes
//! holds the file `repair` locked, so a read never moves the object a peer
//! has just put in their place.
//!
//! A reader or a publisher holds a shared lock on the file `lock`
//! ([`DirectoryHost::leased`]) from its first read of a manifest or its
//! first put until it has all it needs, and a collector removes objects only
//! under the exclusive lock ([`DirectoryHost::alone`]). The system ends the
//! lock of a process that dies, however it dies, so a lease needs no renewal
//! and no expiry, and one that is held is never taken away. A collector
//! never waits: it gives up while anyone holds a lease. Where the filesystem
//! has no locks nobody holds a lease and nothing is ever collected. Every
//! process of a store must see the locks of the others, so a store on a
//! network filesystem needs one that passes `flock` or `LockFileEx` on.

#[cfg(test)]
use std::cell::RefCell;
use std::fs::{self, File, TryLockError};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime};

use super::action::ActionHost;
use super::address::{ActionKey, SemanticRef};
use super::store::{ContentId, StoreHost};

/// The prefix of a file being written. No object's name starts with it.
const STAGING: &str = ".staging-";

/// How old an unlocked staging file is before a sweep removes it. The age
/// also covers the moment between creating the file and locking it.
const ABANDONED: Duration = Duration::from_hours(1);

/// How long a sweep keeps the bad bytes a read set aside.
const QUARANTINED: Duration = Duration::from_hours(7 * 24);

/// The size past which a file is no action record: a record holds two
/// addresses.
const RECORD_LIMIT: u64 = 1024;

static NEXT_STAGING: AtomicU64 = AtomicU64::new(0);

/// The objects of a directory, in layout `v1`, and the records of actions.
#[derive(Clone, Debug)]
pub struct DirectoryHost {
    cas: PathBuf,
    objects: PathBuf,
    quarantine: PathBuf,
    actions: PathBuf,
    /// The shared lock of [`DirectoryHost::leased`].
    lease: Option<Arc<File>>,
}

/// What [`DirectoryHost::trim`] did, in bytes as the files hold them.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Trimmed {
    /// How many objects it removed.
    pub removed: u64,
    pub freed: u64,
    pub kept: u64,
}

impl DirectoryHost {
    /// The version of the layout, the directory under `<root>/cas`.
    pub const LAYOUT: &'static str = "v1";
    /// The version of the records' layout, the directory under `<root>/actions`.
    pub const ACTION_LAYOUT: &'static str = "v1";

    /// The store under `root`. Nothing is created until the first put.
    pub fn new(root: &Path) -> Self {
        // `cas` keeps the objects apart from other caches under the root
        let cas = root.join("cas").join(Self::LAYOUT);
        Self {
            objects: cas.join("objects"),
            quarantine: cas.join("quarantine"),
            actions: root.join("actions").join(Self::ACTION_LAYOUT),
            cas,
            lease: None,
        }
    }

    /// Makes the store's directory, so that a publisher into a new store has
    /// a place for its lease.
    pub fn create(&self) -> io::Result<()> {
        fs::create_dir_all(&self.cas)
    }

    /// This store under a lease: until the last clone is dropped no
    /// collector removes an object. Waits for a collector at work. A store
    /// that is not there has nothing to hold.
    #[must_use]
    pub fn leased(mut self) -> Self {
        self.lease = (self.lock_file("lock"))
            .and_then(|file| file.lock_shared().map(|()| Arc::new(file)))
            .ok();
        self
    }

    /// The right to remove objects, held until the file is dropped, or
    /// `None` while anyone holds a lease.
    pub fn alone(&self) -> io::Result<Option<File>> {
        let file = self.lock_file("lock")?;
        match file.try_lock() {
            Ok(()) => Ok(Some(file)),
            Err(TryLockError::WouldBlock) => Ok(None),
            Err(TryLockError::Error(error)) => Err(error),
        }
    }

    /// The file `name` of an existing store, to lock: open for writing, without
    /// which NFS gives nobody a lock for one holder. A process that may not
    /// write the store opens the one a writer made. Windows locks no file that
    /// is open only for appending.
    fn lock_file(&self, name: &str) -> io::Result<File> {
        let path = self.cas.join(name);
        (File::options().read(true).append(true).create(true))
            .open(&path)
            .or_else(|_| File::open(&path))
    }

    /// Waits for the right to move or replace bad bytes.
    fn repairing(&self) -> io::Result<File> {
        let file = self.lock_file("repair")?;
        file.lock()?;
        Ok(file)
    }

    /// The files of `objects`, each with the name of its address.
    pub(super) fn object_files(&self) -> io::Result<Vec<PathBuf>> {
        files(&self.objects)
    }

    /// The files of the records of actions.
    pub(super) fn action_files(&self) -> io::Result<Vec<PathBuf>> {
        files(&self.actions)
    }

    /// Removes the staging files that killed writers left and what reads
    /// set aside a week ago. Puts never wait on it; call it from time to
    /// time, for example when collecting garbage. Any failure leaves the
    /// file to the next sweep.
    pub fn sweep(&self) {
        let shards = [&self.objects, &self.actions].into_iter();
        for shard in shards.flat_map(fs::read_dir).flatten().flatten() {
            for entry in fs::read_dir(shard.path()).into_iter().flatten().flatten() {
                let name = entry.file_name();
                if name.as_encoded_bytes().starts_with(STAGING.as_bytes()) {
                    remove_abandoned(&entry.path());
                }
            }
        }
        for entry in fs::read_dir(&self.quarantine)
            .into_iter()
            .flatten()
            .flatten()
        {
            if older(
                entry.metadata().and_then(|meta| meta.modified()),
                QUARANTINED,
            ) {
                let _ = fs::remove_file(entry.path());
            }
        }
    }

    /// Removes the objects written first until the rest take `limit` bytes,
    /// in a store that only saves work: whoever misses one makes it again.
    /// Leaves the store as it is, and gives `None`, while anyone holds a lease.
    pub fn trim(&self, limit: u64) -> Option<Trimmed> {
        let _alone = self.alone().ok()??;
        let mut kept: Vec<_> = (files(&self.objects).into_iter().flatten())
            .filter_map(|path| {
                let meta = fs::metadata(&path).ok()?;
                Some((meta.modified().ok()?, meta.len(), path))
            })
            .collect();
        kept.sort_by(|a, b| b.cmp(a));
        let (mut size, mut trimmed) = (0, Trimmed::default());
        for (_, bytes, path) in kept {
            size += bytes;
            if size > limit && fs::remove_file(path).is_ok() {
                trimmed.removed += 1;
                trimmed.freed += bytes;
            } else {
                trimmed.kept += bytes;
            }
        }
        Some(trimmed)
    }

    /// Where reads set aside bad bytes.
    pub fn quarantine_dir(&self) -> &Path {
        &self.quarantine
    }

    /// Where the object `id` names is kept.
    pub fn path(&self, id: ContentId) -> PathBuf {
        file(&self.objects, SemanticRef::from(id).to_wire())
    }

    /// Where the record of `action` is kept.
    pub fn action_path(&self, action: ActionKey) -> PathBuf {
        file(&self.actions, action.to_wire())
    }
}

/// The file in `dir` named by `wire`, in the shard of its first digest byte.
fn file(dir: &Path, wire: [u8; 36]) -> PathBuf {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut name = String::with_capacity(72);
    for byte in wire {
        name.push(char::from(DIGITS[usize::from(byte >> 4)]));
        name.push(char::from(DIGITS[usize::from(byte & 0xf)]));
    }
    // the first digest byte follows the protocol, algorithm, domain and schema
    dir.join(&name[8..10]).join(name)
}

/// The files of every shard of `dir` but those being written; none when
/// `dir` is not there.
fn files(dir: &Path) -> io::Result<Vec<PathBuf>> {
    let shards = match fs::read_dir(dir) {
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(Vec::new()),
        shards => shards?,
    };
    let mut files = Vec::new();
    for shard in shards {
        for entry in fs::read_dir(shard?.path())? {
            let entry = entry?;
            if !(entry.file_name().as_encoded_bytes()).starts_with(STAGING.as_bytes()) {
                files.push(entry.path());
            }
        }
    }
    Ok(files)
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

/// Whether a file last changed at `modified` is at least `age` old.
fn older(modified: io::Result<SystemTime>, age: Duration) -> bool {
    modified.is_ok_and(|at| at.elapsed().is_ok_and(|elapsed| elapsed >= age))
}

/// Removes the staging file at `path` if it is old and no writer holds its
/// lock; the age is read again under the lock in case a writer reused the name.
fn remove_abandoned(path: &Path) {
    let old = |modified| older(modified, ABANDONED);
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
        if holds(&path, bytes)? {
            return Ok(());
        }
        // only bad bytes are ever replaced; without file locks the put goes on
        let _repairing = (path.try_exists()?).then(|| self.repairing().ok());
        publish(&path, bytes)
    }

    /// Moves the file into `quarantine` while it still holds `bad`. Nobody
    /// replaces it between the look and the move.
    fn quarantine(&self, id: ContentId, bad: &[u8]) -> io::Result<()> {
        let path = self.path(id);
        let _repairing = self.repairing()?;
        // another reader set it aside first, or a put replaced it
        if !holds(&path, bad)? {
            return Ok(());
        }
        let name = path.file_name().expect("an object has a name");
        let n = NEXT_STAGING.fetch_add(1, Ordering::Relaxed);
        let held = (self.quarantine).join(format!("{}-{}-{n}", name.display(), process::id()));
        fs::create_dir_all(&self.quarantine)?;
        fs::rename(&path, &held)?;
        // the stay counts from now, not from when the bytes were written
        let _ = File::options()
            .write(true)
            .open(&held)
            .and_then(|f| f.set_modified(SystemTime::now()));
        Ok(())
    }
}

impl ActionHost for DirectoryHost {
    fn read_action(&self, action: ActionKey) -> io::Result<Option<Vec<u8>>> {
        let file = match File::open(self.action_path(action)) {
            Ok(file) => file,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(error),
        };
        // a longer file is no record; its first bytes fail to decode
        let mut record = Vec::new();
        file.take(RECORD_LIMIT).read_to_end(&mut record)?;
        Ok(Some(record))
    }

    fn write_action(&self, action: ActionKey, record: &[u8]) -> io::Result<()> {
        publish(&self.action_path(action), record)
    }
}

/// Puts `bytes` at `path` through a staging file in its directory.
fn publish(path: &Path, bytes: &[u8]) -> io::Result<()> {
    // another project or process may have kept it already
    if holds(path, bytes)? {
        return Ok(());
    }
    let dir = path.parent().expect("a file has a shard directory");
    let (staged, mut file) = staging(dir)?;
    // a sweep leaves a locked file alone; without file locks the put goes
    // on. The lock ends before the rename, since on Windows it would keep
    // other processes from reading the file, and the file is then too
    // young for a sweep.
    let _ = file.lock();
    // in two writes, so a test can stop a writer between them
    let (head, tail) = bytes.split_at(bytes.len() / 2);
    let written = file.write_all(head).and_then(|()| {
        #[cfg(test)]
        reached(Point::Torn, path);
        file.write_all(tail)
    });
    drop(file);
    let published = written.and_then(|()| {
        #[cfg(test)]
        reached(Point::Staged, path);
        fs::rename(&staged, path)
    });
    if published.is_err() {
        let _ = fs::remove_file(&staged);
    }
    // Windows refuses to replace a file another process holds open without
    // sharing its deletion; when that file holds these bytes, a peer
    // published them
    match published {
        Err(_) if holds(path, bytes).unwrap_or(false) => Ok(()),
        published => published,
    }
}

/// Where a publication stands when a test stops it: half its bytes in the
/// locked staging file, or all of them with the file closed and not yet
/// renamed into place.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Point {
    Torn,
    Staged,
}

#[cfg(test)]
type Hook = Box<dyn FnMut(Point, &Path)>;

#[cfg(test)]
thread_local! {
    static HOOK: RefCell<Option<Hook>> = const { RefCell::new(None) };
}

/// Calls `hook` at each [`Point`] of every publication on this thread, with
/// the path being published.
#[cfg(test)]
pub(super) fn interrupt(hook: impl FnMut(Point, &Path) + 'static) {
    HOOK.set(Some(Box::new(hook)));
}

#[cfg(test)]
fn reached(point: Point, path: &Path) {
    HOOK.with_borrow_mut(|hook| {
        if let Some(hook) = hook {
            hook(point, path);
        }
    });
}
