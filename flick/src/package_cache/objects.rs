//! Shared checked package bundles. A local action record identifies one
//! immutable bundle; workspace outputs and materialization paths stay local.

use std::fs::File;
use std::io::{self, Read};
use std::path::Path;

use flick_core::project::CachedModule;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::{fetch, saved};

pub(super) const LIMIT: usize = 512 << 20;
const FORMAT: &str = "checked-package-json-v1";

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Record {
    format: String,
    action: String,
    object: String,
}

pub(super) fn address(payload: &[u8]) -> String {
    let mut hash = Sha256::new();
    hash.update(b"flick/checked-package/json/v1\0");
    hash.update(payload);
    fetch::hex(&hash.finalize())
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

pub(super) fn is_digest(text: &str) -> bool {
    text.len() == 64
        && text
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

pub(super) fn decode(expected: &str, bytes: &[u8]) -> Option<Vec<CachedModule>> {
    if address(bytes) != expected {
        return None;
    }
    let modules: Vec<CachedModule> = serde_json::from_slice(bytes).ok()?;
    if modules.iter().any(|module| {
        module.path.as_os_str().is_empty()
            || !module
                .path
                .components()
                .all(|c| matches!(c, std::path::Component::Normal(_)))
    }) {
        return None;
    }
    Some(modules)
}

pub(super) fn load(index: &Path, objects: &Path, action: &str) -> Option<Vec<CachedModule>> {
    let record: Record = serde_json::from_slice(&bounded_read(index, 1024)?).ok()?;
    if record.format != FORMAT || record.action != action || !is_digest(&record.object) {
        return None;
    }
    let bytes = bounded_read(&objects.join(&record.object), LIMIT)?;
    decode(&record.object, &bytes)
}

pub(super) fn save(
    index: &Path,
    objects: &Path,
    action: &str,
    modules: &[CachedModule],
) -> io::Result<()> {
    let bytes = serde_json::to_vec(modules)?;
    if bytes.len() > LIMIT {
        return Err(io::Error::other(
            "checked package exceeds the cache size limit",
        ));
    }
    publish(index, objects, action, &address(&bytes), &bytes)
}

pub(super) fn publish(
    index: &Path,
    objects: &Path,
    action: &str,
    object: &str,
    bytes: &[u8],
) -> io::Result<()> {
    let path = objects.join(object);
    // Refresh a missing or damaged object before publishing its mapping.
    if !bounded_read(&path, LIMIT).is_some_and(|existing| existing == bytes) {
        saved::write(&path, bytes)?;
    }
    let record = Record {
        format: FORMAT.to_owned(),
        action: action.to_owned(),
        object: object.to_owned(),
    };
    saved::write(index, &serde_json::to_vec(&record)?)
}
