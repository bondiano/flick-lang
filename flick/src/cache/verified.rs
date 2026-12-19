//! Integrity framing for local cache records. Check the action, record kind
//! and all payload bytes before handing them to the corresponding decoder.

use std::fs::File;
use std::io::{self, Read};
use std::path::Path;

use sha2::{Digest, Sha256};
use tracing::debug;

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

/// The record of `payload`: the payload followed by its checksum.
pub(crate) fn seal(kind: &str, action: &str, mut payload: Vec<u8>) -> Vec<u8> {
    payload.extend_from_slice(&digest(kind, action, &payload));
    payload
}

pub(crate) fn write(path: &Path, kind: &str, action: &str, payload: Vec<u8>) -> io::Result<()> {
    saved::write(path, &seal(kind, action, payload))
}

/// A missing, oversized or damaged entry is equivalent to a cold cache.
/// Leave repair to the next successful writer. Unlinking here could remove
/// a concurrent writer's replacement after we read the previous inode.
/// `--timings` lists each entry refused for something other than absence.
pub(crate) fn read(path: &Path, kind: &str, action: &str, limit: usize) -> Option<Vec<u8>> {
    match checked(path, kind, action, limit) {
        Ok(payload) => payload,
        Err(why) => {
            let name = path.file_name().unwrap_or_default().to_string_lossy();
            debug!(rejected = %format_args!("{kind} {name}: {why}"));
            None
        }
    }
}

/// The payload of the entry at `path`, `None` if there is none, or why it
/// is no entry of `kind` for `action`.
fn checked(path: &Path, kind: &str, action: &str, limit: usize) -> Result<Option<Vec<u8>>, String> {
    let file = match File::open(path) {
        Ok(file) => file,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(format!("unreadable: {error}")),
    };
    let size = (file.metadata().ok())
        .and_then(|meta| usize::try_from(meta.len()).ok())
        .ok_or("unreadable size")?;
    let payload_len = size
        .checked_sub(DIGEST_BYTES)
        .ok_or("shorter than its checksum")?;
    if payload_len > limit {
        return Err(format!("larger than {limit} bytes"));
    }
    let mut bytes = Vec::with_capacity(size);
    let read = file.take(size as u64 + 1).read_to_end(&mut bytes);
    if read.is_err() || bytes.len() != size {
        return Err("changed while read".to_owned());
    }
    let (payload, checksum) = bytes.split_at(payload_len);
    if checksum != digest(kind, action, payload) {
        return Err("its checksum does not match: damaged, cut short or another entry".to_owned());
    }
    bytes.truncate(payload_len);
    Ok(Some(bytes))
}
