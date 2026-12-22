//! Values the host derives from files it would otherwise read again on every
//! build, such as the digest of a tool or of an installed runtime, kept in
//! the store under what `stat` says of those files: a value is computed
//! again when a file's canonical path, size, modification time or inode
//! differs. A file modified in the last seconds is not remembered, since a
//! later change in the same clock tick would keep its stamp.

use std::fs::Metadata;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use flick_core::project::store;
use sha2::{Digest, Sha256};

use crate::cache::verified;

/// How recently a file may have changed and still be remembered.
const SETTLED: Duration = Duration::from_secs(2);

/// The kind of a remembered value, which a checksum binds to its key.
const RECORD: &str = "stamp-v1";

/// The size past which a file is no remembered value.
const LIMIT: usize = 1 << 20;

/// What `stat` says of a file: its size, modification time and inode, or
/// `None` while the file may still change within its clock tick.
pub(crate) fn of(meta: &Metadata) -> Option<String> {
    let modified = meta.modified().ok()?;
    let settled = SystemTime::now().duration_since(modified).ok()? >= SETTLED;
    let nanos = modified.duration_since(UNIX_EPOCH).ok()?.as_nanos();
    settled.then(|| format!("{}:{nanos}:{}", meta.len(), inode(meta)))
}

#[cfg(unix)]
fn inode(meta: &Metadata) -> u64 {
    use std::os::unix::fs::MetadataExt;
    meta.ino()
}

#[cfg(not(unix))]
fn inode(_: &Metadata) -> u64 {
    0
}

fn path(store: &Path, kind: &str, key: &str) -> PathBuf {
    let name = format!("{:x}", Sha256::digest(key.as_bytes()));
    store.join("stamps").join(kind).join(name)
}

/// What the checksum of the value for `key` of `kind` binds it to.
fn action(kind: &str, key: &str) -> String {
    format!("{kind}/{key}")
}

/// The value remembered for `key` of `kind` when its files had `stamp`.
pub(crate) fn recall(kind: &str, key: &str, stamp: &str) -> Option<String> {
    recall_in(&store::store_dir()?, kind, key, stamp)
}

/// Remembers `value` for `key` of `kind` while its files have `stamp`.
pub(crate) fn remember(kind: &str, key: &str, stamp: &str, value: &str) {
    if let Some(store) = store::store_dir() {
        remember_in(&store, kind, key, stamp, value);
    }
}

fn recall_in(store: &Path, kind: &str, key: &str, stamp: &str) -> Option<String> {
    let path = path(store, kind, key);
    let bytes = verified::read(&path, RECORD, &action(kind, key), LIMIT)?;
    let text = String::from_utf8(bytes).ok()?;
    let (kept, value) = text.split_once('\n')?;
    (kept == stamp).then(|| value.to_owned())
}

fn remember_in(store: &Path, kind: &str, key: &str, stamp: &str, value: &str) {
    // a store that cannot be written only costs the next build a hash
    let _ = verified::write(
        &path(store, kind, key),
        RECORD,
        &action(kind, key),
        format!("{stamp}\n{value}").into_bytes(),
    );
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;
    use std::process;
    use std::time::{Duration, SystemTime};
    use std::{env, fs};

    use super::{of, recall_in, remember_in};

    fn scratch(name: &str) -> PathBuf {
        let dir = env::temp_dir().join(format!("flick-stamps-{name}-{}", process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("scratch dir");
        dir
    }

    #[test]
    fn a_value_is_recalled_only_while_its_stamp_holds() {
        let store = scratch("recall");
        remember_in(&store, "tool", "/bin/node", "10:1:7", "abc\n24.1.0");
        let recall = |kind, key, stamp| recall_in(&store, kind, key, stamp);
        assert_eq!(
            recall("tool", "/bin/node", "10:1:7").as_deref(),
            Some("abc\n24.1.0")
        );
        assert_eq!(recall("tool", "/bin/node", "11:1:7"), None);
        assert_eq!(recall("tool", "/usr/bin/node", "10:1:7"), None);
        assert_eq!(recall("runtime", "/bin/node", "10:1:7"), None);
        let _ = fs::remove_dir_all(&store);
    }

    #[test]
    fn a_file_changed_within_its_clock_tick_has_no_stamp() {
        let dir = scratch("tick");
        let file = dir.join("x");
        fs::write(&file, "x").expect("write");
        assert_eq!(of(&fs::metadata(&file).expect("meta")), None);
        let old = SystemTime::now() - Duration::from_secs(60);
        fs::File::options()
            .write(true)
            .open(&file)
            .and_then(|f| f.set_modified(old))
            .expect("set time");
        let stamp = of(&fs::metadata(&file).expect("meta")).expect("settled");
        assert!(stamp.starts_with("1:"), "{stamp}");
        let _ = fs::remove_dir_all(&dir);
    }
}
