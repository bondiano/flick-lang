//! Disk observations of one CLI build, including failed lookups. A compiler
//! read always gets the first bytes observed for that path in this build.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{PoisonError, RwLock};
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use std::{fs, io};

use flick_core::parallel::parallel;
use flick_core::project::store::store_dir;
use sha2::{Digest, Sha256};

use crate::command::slashed;
use crate::{builtins, fetch, stdlib};

#[derive(Default)]
pub(super) struct Snapshot {
    reads: RwLock<BTreeMap<PathBuf, Observation>>,
}

enum Observation {
    Bytes(Vec<u8>, Option<Stamp>),
    Failed(io::Error),
}

/// How long ago a file must have changed for its stamp to tell of the next
/// change, which may come in the same tick of the clock.
const SETTLED: Duration = Duration::from_secs(2);

/// What `stat` says of a file: after any change it says something else. Only
/// Unix has a time of change that no program sets.
#[derive(PartialEq)]
struct Stamp {
    inode: (u64, u64),
    size: u64,
    changed: Duration,
}

impl Stamp {
    #[cfg(unix)]
    fn of(path: &Path) -> Option<Self> {
        use std::os::unix::fs::MetadataExt;
        let meta = fs::metadata(path).ok()?;
        Some(Self {
            inode: (meta.dev(), meta.ino()),
            size: meta.size(),
            changed: Duration::new(
                u64::try_from(meta.ctime()).ok()?,
                u32::try_from(meta.ctime_nsec()).ok()?,
            ),
        })
    }

    #[cfg(not(unix))]
    fn of(_: &Path) -> Option<Self> {
        None
    }

    fn settled(&self) -> bool {
        let now = SystemTime::now().duration_since(UNIX_EPOCH);
        now.is_ok_and(|now| now.saturating_sub(self.changed) >= SETTLED)
    }
}

impl Snapshot {
    pub(super) fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if let Some(read) = self
            .reads
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get(path)
        {
            return read.replay();
        }
        let stamp = Stamp::of(path).filter(Stamp::settled);
        let observation = match fs::read(path) {
            Ok(bytes) => Observation::Bytes(bytes, stamp),
            Err(error) => Observation::Failed(error),
        };
        self.reads
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .entry(path.to_owned())
            .or_insert(observation)
            .replay()
    }

    pub(super) fn current(&self) -> bool {
        let reads = self.reads.read().unwrap_or_else(PoisonError::into_inner);
        let reads: Vec<_> = reads.iter().collect();
        let stands = |i: usize| {
            let (path, original) = reads[i];
            original.stands(path)
                || match (original, fs::read(path)) {
                    (Observation::Bytes(before, _), Ok(now)) => *before == now,
                    (Observation::Failed(before), Err(now)) => {
                        before.kind() == now.kind() && before.raw_os_error() == now.raw_os_error()
                    }
                    _ => false,
                }
        };
        let all: Vec<usize> = (0..reads.len()).collect();
        parallel(&all, stands).into_iter().all(|stands| stands)
    }

    /// A hash of the files read, each by its path from `top`. The library and
    /// the packages of the run are elsewhere on each machine: the texts of the
    /// built-in modules stand for one, the hashes of the lock file for others.
    pub(super) fn digest(&self, top: &Path) -> String {
        let (store, std) = (store_dir(), stdlib::std_dir());
        let within = |path: &Path, dir: &Option<PathBuf>| {
            dir.as_ref().is_some_and(|dir| path.starts_with(dir))
        };
        // the packages are looked for where the project really is
        let real = top.canonicalize().unwrap_or_else(|_| top.to_owned());
        let reads = self.reads.read().unwrap_or_else(PoisonError::into_inner);
        let files = reads.iter().filter_map(|(path, read)| {
            let Observation::Bytes(bytes, _) = read else {
                return None;
            };
            let inside = (path.strip_prefix(top).or_else(|_| path.strip_prefix(&real))).ok();
            let elsewhere = within(path, &store) || inside.is_none() && within(path, &std);
            (!elsewhere).then(|| (slashed(inside.unwrap_or(path)), Sha256::digest(bytes)))
        });
        let mut hash = Sha256::new();
        hash.update(builtins::implicit_hash());
        // in the order of these names, whatever the directory is called
        for (name, bytes) in files.collect::<BTreeMap<_, _>>() {
            hash.update(name);
            hash.update([0]);
            hash.update(bytes);
        }
        format!("sha256:{}", fetch::hex(&hash.finalize()))
    }
}

impl Observation {
    /// Whether `stat` alone says that the file at `path` is the one read.
    fn stands(&self, path: &Path) -> bool {
        matches!(self, Self::Bytes(_, Some(stamp)) if Stamp::of(path).as_ref() == Some(stamp))
    }

    fn replay(&self) -> io::Result<Vec<u8>> {
        match self {
            Self::Bytes(bytes, _) => Ok(bytes.clone()),
            Self::Failed(error) => Err(error.raw_os_error().map_or_else(
                || io::Error::new(error.kind(), error.to_string()),
                io::Error::from_raw_os_error,
            )),
        }
    }
}

#[cfg(all(test, unix))]
mod tests {
    use std::fs::{self, File};
    use std::time::Duration;
    use std::{env, process, thread};

    use super::{Snapshot, Stamp};

    #[test]
    fn a_stamp_tells_of_an_edit_that_keeps_the_size_and_the_time() {
        let path = env::temp_dir().join(format!("flick-snapshot-stamp-{}", process::id()));
        fs::write(&path, "one").expect("written");
        let time = (fs::metadata(&path).and_then(|meta| meta.modified())).expect("a time");
        let stamp = Stamp::of(&path).expect("a stamp");
        assert!(
            !stamp.settled(),
            "the next change may come in the same tick"
        );
        assert!(Stamp::of(&path).as_ref() == Some(&stamp));
        let snapshot = Snapshot::default();
        snapshot.read(&path).expect("read");
        assert!(snapshot.current());
        thread::sleep(Duration::from_millis(50));
        fs::write(&path, "two").expect("written again");
        (File::options().write(true).open(&path))
            .and_then(|file| file.set_modified(time))
            .expect("the time of before");
        assert!(Stamp::of(&path).as_ref() != Some(&stamp));
        assert!(!snapshot.current());
        let _ = fs::remove_file(&path);
    }
}
