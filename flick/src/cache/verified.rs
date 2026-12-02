//! Integrity framing for local cache records. Check the action, record kind
//! and all payload bytes before handing them to the corresponding decoder.

use std::fs::File;
use std::io::{self, Read};
use std::path::Path;

use sha2::{Digest, Sha256};

use crate::saved;

const DIGEST_BYTES: usize = 32;

fn digest(kind: &str, action: &str, payload: &[u8]) -> [u8; DIGEST_BYTES] {
    let mut hash = Sha256::new();
    hash.update(b"flick-cache-record-v1");
    for part in [kind.as_bytes(), action.as_bytes(), payload] {
        hash.update((part.len() as u64).to_le_bytes());
        hash.update(part);
    }
    hash.finalize().into()
}

pub(super) fn write(path: &Path, kind: &str, action: &str, mut payload: Vec<u8>) -> io::Result<()> {
    payload.extend_from_slice(&digest(kind, action, &payload));
    saved::write(path, &payload)
}

/// A missing, oversized or damaged entry is equivalent to a cold cache.
/// Leave repair to the next successful writer. Unlinking here could remove
/// a concurrent writer's replacement after we read the previous inode.
pub(super) fn read(path: &Path, kind: &str, action: &str, limit: usize) -> Option<Vec<u8>> {
    let file = File::open(path).ok()?;
    let size = usize::try_from(file.metadata().ok()?.len()).ok()?;
    let payload_len = size.checked_sub(DIGEST_BYTES)?;
    if payload_len > limit {
        return None;
    }
    let mut bytes = Vec::with_capacity(size);
    file.take(size as u64 + 1).read_to_end(&mut bytes).ok()?;
    if bytes.len() != size {
        return None;
    }
    let (payload, checksum) = bytes.split_at(payload_len);
    if checksum != digest(kind, action, payload) {
        return None;
    }
    bytes.truncate(payload_len);
    Some(bytes)
}
