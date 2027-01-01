//! The files of a build in the user's content store, and the record of them
//! that the project keeps.
//!
//! The files lie in a few packs, so a build reads some large objects rather
//! than thousands of small ones, and after an edit it writes only the packs
//! that changed.

use std::path::Path;

use flick_backend::ArtifactKind;
use flick_core::parallel::parallel;
use flick_core::project::Values;
use serde::{Deserialize, Serialize};

use super::{Built, Said, verified};
use crate::artifact::{self, Artifact};
use crate::package_cache::Objects;

const RECORD: &str = "build-record-cbor-v1";

/// The size past which a file is no record.
const RECORD_LIMIT: usize = 64 << 20;

const PACKS: usize = 16;

/// The store reads no object of more than 16 MiB.
const PART: usize = 15 << 20;

#[derive(Serialize, Deserialize)]
struct Record<S> {
    /// The path, the kind and the size of each file.
    files: Vec<(String, ArtifactKind, usize)>,
    /// The objects that hold the files of each pack one after another.
    packs: Vec<Vec<[u8; 32]>>,
    said: S,
}

/// The pack of a file. Those that one module gives, such as the code and its
/// source map, change together.
fn pack(path: &str) -> usize {
    let stem = path.find('.').map_or(path, |end| &path[..end]);
    stem.bytes()
        .fold(0, |sum, b| (sum * 31 + usize::from(b)) % 65_521)
        % PACKS
}

pub(super) fn write(path: &Path, key: &str, (files, said): (&[Artifact], &Said)) -> Option<()> {
    let objects = Objects::open()?;
    let packs = parallel(&(0..PACKS).collect::<Vec<_>>(), |at| {
        let of_pack = || files.iter().filter(|file| pack(&file.path) == at);
        let mut bytes = Vec::with_capacity(of_pack().map(|file| file.contents.len()).sum());
        of_pack().for_each(|file| bytes.extend_from_slice(&file.contents));
        bytes.chunks(PART).map(|part| objects.save(part)).collect()
    });
    objects.tell();
    let record = Record {
        files: (files.iter())
            .map(|file| (file.path.clone(), file.kind, file.contents.len()))
            .collect(),
        packs: packs.into_iter().collect::<Option<_>>()?,
        said,
    };
    let mut bytes = Vec::new();
    ciborium::into_writer(&record, &mut bytes).ok()?;
    verified::write(path, RECORD, key, bytes).ok()
}

pub(super) fn read(path: &Path, key: &str) -> Option<Built> {
    let bytes = verified::read(path, RECORD, key, RECORD_LIMIT)?;
    let record: Record<Said> = ciborium::from_reader(bytes.as_slice()).ok()?;
    let objects = Objects::open()?;
    let packs = parallel(&(0..record.packs.len()).collect::<Vec<_>>(), |at| {
        let mut parts = record.packs[at].iter().map(|id| objects.load(id));
        let first = parts.next().unwrap_or_else(|| Some(Vec::new()))?;
        parts.try_fold(first, |mut pack, part| {
            pack.extend(part?);
            Some(pack)
        })
    });
    let packs: Vec<Vec<u8>> = packs.into_iter().collect::<Option<_>>()?;
    let mut left: Vec<&[u8]> = packs.iter().map(Vec::as_slice).collect();
    let files = (record.files.into_iter()).map(|(path, kind, size)| {
        let pack = left.get_mut(pack(&path))?;
        let (contents, rest) = pack.split_at_checked(size)?;
        *pack = rest;
        Some(Artifact {
            path,
            contents: contents.to_vec(),
            kind,
        })
    });
    let files: Vec<Artifact> = files.collect::<Option<_>>()?;
    artifact::validate(&files).ok()?;
    Some((files, record.said))
}
