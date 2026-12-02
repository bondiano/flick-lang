//! Disk observations of one CLI build, including failed lookups. A compiler
//! read always gets the first bytes observed for that path in this build.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{PoisonError, RwLock};
use std::{fs, io};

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
