//! Disk observations of one CLI build, including failed lookups. A compiler
//! read always gets the first bytes observed for that path in this build.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{PoisonError, RwLock};
use std::{fs, io};

use flick_core::project::store::store_dir;
use sha2::{Digest, Sha256};

use crate::command::slashed;
use crate::{builtins, fetch, stdlib};

#[derive(Default)]
pub(super) struct Snapshot {
    reads: RwLock<BTreeMap<PathBuf, Observation>>,
}

enum Observation {
    Bytes(Vec<u8>),
    Failed(io::Error),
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
        let observation = match fs::read(path) {
            Ok(bytes) => Observation::Bytes(bytes),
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
        self.reads
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .iter()
            .all(|(path, original)| match (original, fs::read(path)) {
                (Observation::Bytes(before), Ok(now)) => *before == now,
                (Observation::Failed(before), Err(now)) => {
                    before.kind() == now.kind() && before.raw_os_error() == now.raw_os_error()
                }
                _ => false,
            })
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
            let Observation::Bytes(bytes) = read else {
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
    fn replay(&self) -> io::Result<Vec<u8>> {
        match self {
            Self::Bytes(bytes) => Ok(bytes.clone()),
            Self::Failed(error) => Err(error.raw_os_error().map_or_else(
                || io::Error::new(error.kind(), error.to_string()),
                io::Error::from_raw_os_error,
            )),
        }
    }
}
