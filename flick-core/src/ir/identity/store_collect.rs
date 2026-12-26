//! Reclaims what no pinned program of a directory store needs.
//!
//! Every program manifest in the store is a root: it was stored last, once
//! its whole closure was there. A collection keeps each root it is not told
//! to unpin, with everything its closure reads, and each action's record
//! with its outputs while the program among them, [`PROGRAM_OUTPUT`], stays;
//! a record that names no program stays too, since nothing says whose it is.
//! It removes the rest, the records first and then the unpinned roots, so
//! one cut short leaves no root without its closure.
//!
//! A collection that cannot read a root's whole closure, or finds a manifest
//! or an address of another version of flick, removes nothing.

use std::collections::BTreeSet;
use std::error::Error;
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::{fmt, io};

use super::action::{ACTION_RESULT_DOMAIN, ActionError, ActionResult};
use super::address::{ActionKey, ManifestHash, SemanticRef};
use super::cbor::{DecodeLimits, FrameError};
use super::manifest::{MODULE_MANIFEST_DOMAIN, ManifestError};
use super::package::PACKAGE_MANIFEST_DOMAIN;
use super::program::{ProgramError, ProgramManifest, root_text, wire};
use super::store::{ContentId, ContentStore, StoreError};
use super::store_directory::DirectoryHost;

/// Among the outputs of an action, the manifest of the program it was run for.
pub const PROGRAM_OUTPUT: &str = "program";

/// How many objects there are, and their bytes.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Usage {
    pub objects: u64,
    pub bytes: u64,
}

impl Usage {
    const fn add(&mut self, bytes: u64) {
        self.objects += 1;
        self.bytes += bytes;
    }
}

/// What a collection did.
#[derive(Debug)]
pub struct Collected {
    /// The programs still pinned.
    pub programs: Vec<(ManifestHash, ProgramManifest)>,
    pub kept: Usage,
    pub removed: Usage,
}

/// Why a collection removed nothing, or stopped part way.
#[derive(Debug)]
pub enum CollectError {
    /// A root to unpin that no program of the store has.
    Unpinned(ManifestHash),
    /// A pinned program whose closure does not read.
    Program(ManifestHash, Box<ProgramError>),
    /// A manifest that does not read, so nothing says what it pins.
    Manifest(ManifestHash, StoreError),
    /// A file another version of flick may have written.
    Unknown(PathBuf),
    Io(io::Error),
}

impl fmt::Display for CollectError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unpinned(root) => {
                write!(f, "the store pins no program {}", root_text(*root))
            }
            Self::Program(root, error) => write!(f, "program {}: {error}", root_text(*root)),
            Self::Manifest(address, error) => {
                write!(f, "manifest {}: {error}", root_text(*address))
            }
            Self::Unknown(path) => write!(
                f,
                "`{}` is no file of this version of flick",
                path.display()
            ),
            Self::Io(error) => error.fmt(f),
        }
    }
}

impl Error for CollectError {}

impl From<io::Error> for CollectError {
    fn from(error: io::Error) -> Self {
        Self::Io(error)
    }
}

/// The one process that may remove objects of a store, while it lives.
#[derive(Debug)]
pub struct Collector {
    store: ContentStore<DirectoryHost>,
    _alone: File,
}

impl Collector {
    /// `None` while a reader or a publisher holds a lease on the store.
    pub fn new(host: DirectoryHost) -> io::Result<Option<Self>> {
        Ok(host.alone()?.map(|alone| Self {
            store: ContentStore::new(host),
            _alone: alone,
        }))
    }

    pub const fn store(&self) -> &ContentStore<DirectoryHost> {
        &self.store
    }

    /// Removes what only the programs of `unpin`, or none, need.
    pub fn collect(&self, unpin: &BTreeSet<ManifestHash>) -> Result<Collected, CollectError> {
        let host = self.store.host();
        let objects = addressed(host.object_files()?, |wire| ContentId::from_wire(wire).ok())?;
        let records = addressed(host.action_files()?, |wire| ActionKey::from_wire(wire).ok())?;

        let mut programs = Vec::new();
        let mut live = BTreeSet::new();
        let mut dropped = BTreeSet::new();
        for (id, _) in &objects {
            let Ok(root) = ManifestHash::try_from(SemanticRef::from(*id)) else {
                continue;
            };
            let Some(manifest) = self.program(root)? else {
                continue;
            };
            if unpin.contains(&root) {
                dropped.insert(*id);
                continue;
            }
            let closure = manifest
                .closure(&self.store, DecodeLimits::DEFAULT)
                .map_err(|error| CollectError::Program(root, Box::new(error)))?;
            live.insert(*id);
            live.extend(closure.objects.into_keys());
            programs.push((root, manifest));
        }
        if let Some(root) = unpin
            .iter()
            .find(|root| !dropped.contains(&(**root).into()))
        {
            return Err(CollectError::Unpinned(*root));
        }

        let pinned: BTreeSet<ContentId> = programs.iter().map(|(root, _)| (*root).into()).collect();
        let mut stale = Vec::new();
        for (action, path) in &records {
            match self.result(*action, path)? {
                Some((manifest, result))
                    if (result.outputs.get(PROGRAM_OUTPUT))
                        .is_none_or(|program| pinned.contains(program)) =>
                {
                    live.insert(manifest.into());
                    live.extend(result.outputs.into_values());
                }
                _ => stale.push(path),
            }
        }

        for path in stale {
            fs::remove_file(path)?;
        }
        let (mut kept, mut removed) = (Usage::default(), Usage::default());
        let (roots, rest): (Vec<_>, Vec<_>) =
            (objects.iter()).partition(|(id, _)| dropped.contains(id));
        for (id, path) in roots.into_iter().chain(rest) {
            let bytes = fs::metadata(path)?.len();
            if live.contains(id) {
                kept.add(bytes);
            } else {
                fs::remove_file(path)?;
                removed.add(bytes);
            }
        }
        host.sweep();
        Ok(Collected {
            programs,
            kept,
            removed,
        })
    }

    /// The program manifest `address` names, or `None` for a manifest of
    /// another kind.
    fn program(&self, address: ManifestHash) -> Result<Option<ProgramManifest>, CollectError> {
        let object = (self.store.get(address.into()))
            .map_err(|error| CollectError::Manifest(address, error))?
            .ok_or_else(|| io::Error::from(io::ErrorKind::NotFound))?;
        match ProgramManifest::from_object(&object, DecodeLimits::DEFAULT) {
            Ok(manifest) => Ok(Some(manifest)),
            Err(ProgramError::Manifest(ManifestError::Frame(FrameError::UnknownDomain {
                found,
                ..
            }))) if OTHER_MANIFESTS.contains(&found.as_str()) => Ok(None),
            Err(error) => Err(CollectError::Program(address, Box::new(error))),
        }
    }

    /// The result the record of `action` at `path` names, or `None` for a
    /// record that answers nothing.
    fn result(
        &self,
        action: ActionKey,
        path: &Path,
    ) -> Result<Option<(ManifestHash, ActionResult)>, CollectError> {
        match self.store.recorded(action) {
            Ok(result) => Ok(Some(result)),
            Err(ActionError::Invalid(
                _,
                ManifestError::Frame(
                    FrameError::UnknownDomain { .. } | FrameError::UnknownSchema { .. },
                ),
            )) => Err(CollectError::Unknown(path.to_path_buf())),
            Err(ActionError::Store(_, StoreError::Io(error))) => Err(error.into()),
            Err(_) => Ok(None),
        }
    }
}

/// The manifests that pin nothing by themselves.
const OTHER_MANIFESTS: [&str; 3] = [
    MODULE_MANIFEST_DOMAIN,
    PACKAGE_MANIFEST_DOMAIN,
    ACTION_RESULT_DOMAIN,
];

/// Each of `files` with the address its name spells.
fn addressed<T>(
    files: Vec<PathBuf>,
    address: impl Fn(&[u8]) -> Option<T>,
) -> Result<Vec<(T, PathBuf)>, CollectError> {
    (files.into_iter())
        .map(|path| {
            let name = path.file_name().and_then(|name| name.to_str());
            match name.and_then(wire).and_then(|wire| address(&wire)) {
                Some(address) => Ok((address, path)),
                None => Err(CollectError::Unknown(path)),
            }
        })
        .collect()
}
