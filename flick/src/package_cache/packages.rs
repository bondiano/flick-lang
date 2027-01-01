//! The records of checked packages. One names, by the key of everything that
//! the check of a package depends on, the objects of the store that hold its
//! modules; the outputs and the paths of a project stay with the project.

use std::fs::File;
use std::io::{self, Read};
use std::path::Path;

use flick_core::ir::identity::{ArtifactHash, SemanticRef, StoreHost};
use flick_core::project::CachedModule;
use serde::{Deserialize, Serialize};

use super::objects::Objects;
use crate::saved;

const FORMAT: &str = "checked-package-v2";

const RECORD_LIMIT: usize = 64 << 10;

/// How many objects a package takes at most.
const OBJECTS: usize = 32;

/// What a package was checked as, by the names of its objects, as the files
/// of the store are called. The entry of a catalog says the same.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Entry {
    pub(super) action: String,
    pub(super) objects: Vec<String>,
}

#[derive(Serialize, Deserialize)]
struct Record {
    format: String,
    #[serde(flatten)]
    entry: Entry,
}

pub(super) fn bounded_read(path: &Path, limit: usize) -> Option<Vec<u8>> {
    let file = File::open(path).ok()?;
    let size = usize::try_from(file.metadata().ok()?.len()).ok()?;
    if size > limit {
        return None;
    }
    let mut bytes = Vec::with_capacity(size);
    file.take(size as u64 + 1).read_to_end(&mut bytes).ok()?;
    (bytes.len() == size).then_some(bytes)
}

fn name(id: [u8; 32]) -> Option<String> {
    let id = SemanticRef::from_parts(ArtifactHash::DOMAIN_TAG, ArtifactHash::SCHEMA, id);
    Some(id.ok()?.to_string())
}

fn id(name: &str) -> Option<[u8; 32]> {
    let digits = name.as_bytes().as_chunks::<2>();
    let (pairs @ [_, ..], []) = digits else {
        return None;
    };
    let digit = |byte: u8| match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        _ => None,
    };
    let wire = (pairs.iter()).map(|[high, low]| Some(digit(*high)? << 4 | digit(*low)?));
    let id = ArtifactHash::from_wire(&wire.collect::<Option<Vec<_>>>()?).ok()?;
    Some(*id.as_bytes())
}

impl Entry {
    /// The ids of its objects, if all its names are of such.
    fn ids(&self) -> Option<Vec<[u8; 32]>> {
        let ids: Vec<_> = self
            .objects
            .iter()
            .map(|name| id(name))
            .collect::<Option<_>>()?;
        (1..=OBJECTS).contains(&ids.len()).then_some(ids)
    }

    pub(super) fn is_valid(&self) -> bool {
        self.ids().is_some()
    }

    /// The modules of the package from `objects`.
    pub(super) fn read(
        &self,
        objects: &Objects<impl StoreHost + Sync>,
    ) -> Option<Vec<CachedModule>> {
        CachedModule::decode(objects.load_all(&self.ids()?)?)
    }

    pub(super) fn write(self, index: &Path) -> io::Result<()> {
        let format = FORMAT.to_owned();
        let record = Record {
            format,
            entry: self,
        };
        saved::write(index, &serde_json::to_vec(&record)?)
    }
}

/// What the record at `index` names for `action`.
pub(super) fn find(index: &Path, action: &str) -> Option<Entry> {
    let record: Record = serde_json::from_slice(&bounded_read(index, RECORD_LIMIT)?).ok()?;
    (record.format == FORMAT && record.entry.action == action).then_some(record.entry)
}

/// Keeps `modules` and, when all of them are kept, their record. Any failure
/// only means that the package is checked again.
pub(super) fn save(
    index: &Path,
    objects: &Objects,
    action: &str,
    modules: &[CachedModule],
) -> Option<()> {
    let ids = objects.save_all(&CachedModule::encode(modules)?)?;
    let entry = Entry {
        action: action.to_owned(),
        objects: ids.into_iter().map(name).collect::<Option<_>>()?,
    };
    (entry.is_valid())
        .then(|| entry.write(index).ok())
        .flatten()
}

#[cfg(test)]
mod tests {
    use super::{Entry, id, name};

    #[test]
    fn only_the_names_of_store_files_are_objects() {
        let of = |objects: &[&str]| Entry {
            action: String::new(),
            objects: objects.iter().map(|name| (*name).to_owned()).collect(),
        };
        let good = name([0xab; 32]).expect("a name");
        assert_eq!(good.len(), 72);
        assert_eq!(id(&good), Some([0xab; 32]));
        assert!(of(&[&good, &good]).is_valid());
        let (upper, short, other) = (
            good.to_uppercase(),
            good[2..].to_owned(),
            // the same digest as a source
            format!("010101{}", &good[6..]),
        );
        for bad in ["", "../catalog.json", &upper, &short, &other] {
            assert!(!of(&[&good, bad]).is_valid(), "{bad}");
        }
        assert!(!of(&[]).is_valid());
        assert!(!of(&[good.as_str(); 33]).is_valid());
    }
}
