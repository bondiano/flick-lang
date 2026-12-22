//! What plugins gave in earlier runs, in the user's cache directory: a file
//! per call, named by this binary and the hash of the call's key. A file of
//! another binary is stale once this one saves. Any failure, or a file whose
//! checksum does not match, only means the plugin is called again.

use std::io;
use std::path::{Path, PathBuf};
use std::sync::{Once, OnceLock};

use flick_core::project::store;
use sha2::{Digest, Sha256};

use crate::cache::verified;
use crate::{fetch, saved, toolchain};

const PREFIX: &str = "plugin-";

/// The kind of a saved result, which a checksum binds to its file name.
const RECORD: &str = "plugin-result-v1";

/// The size past which a file is no result of a plugin.
const LIMIT: usize = 256 << 20;

/// The directory and the start of this binary's file names.
fn location() -> Option<&'static (PathBuf, String)> {
    static LOCATION: OnceLock<Option<(PathBuf, String)>> = OnceLock::new();
    LOCATION
        .get_or_init(|| {
            let dir = store::cache_dir()?.join("plugins");
            Some((dir, format!("{PREFIX}{}-", toolchain::fingerprint()?)))
        })
        .as_ref()
}

/// What a plugin gave for the call `key` in an earlier run.
pub fn cached(key: &[u8]) -> Option<Vec<u8>> {
    let (dir, binary) = location()?;
    read(dir, binary, key)
}

/// Keeps what a plugin gave for the call `key`.
pub fn save(key: &[u8], value: &[u8]) {
    static EVICTED: Once = Once::new();
    let Some((dir, binary)) = location() else {
        return;
    };
    EVICTED.call_once(|| saved::evict_others(dir, PREFIX, binary));
    let _ = write(dir, binary, key, value);
}

fn name(binary: &str, key: &[u8]) -> String {
    format!("{binary}{}.bin", fetch::hex(&Sha256::digest(key)))
}

fn write(dir: &Path, binary: &str, key: &[u8], value: &[u8]) -> io::Result<()> {
    let name = name(binary, key);
    verified::write(&dir.join(&name), RECORD, &name, value.to_vec())
}

fn read(dir: &Path, binary: &str, key: &[u8]) -> Option<Vec<u8>> {
    let name = name(binary, key);
    verified::read(&dir.join(&name), RECORD, &name, LIMIT)
}

#[cfg(test)]
mod tests {
    use std::{env, fs, process};

    use super::{PREFIX, read, write};
    use crate::saved;

    #[test]
    fn a_saved_result_reads_back_until_another_binary_saves() {
        let dir = env::temp_dir().join(format!("flick-plugin-cache-{}", process::id()));
        let _ = fs::remove_dir_all(&dir);
        write(&dir, "plugin-old-", b"key", b"old").expect("written");
        write(&dir, "plugin-new-", b"key", b"value").expect("written");
        assert_eq!(
            read(&dir, "plugin-new-", b"key").as_deref(),
            Some(b"value".as_slice())
        );
        assert_eq!(read(&dir, "plugin-new-", b"other"), None);
        saved::evict_others(&dir, PREFIX, "plugin-new-");
        assert_eq!(read(&dir, "plugin-old-", b"key"), None);
        assert_eq!(
            read(&dir, "plugin-new-", b"key").as_deref(),
            Some(b"value".as_slice())
        );
        let _ = fs::remove_dir_all(&dir);
    }
}
