//! Verified content-addressed cache for hermetic backend `ToolchainStep` outputs
//! (per-CGU `.bc`/`.o`, C99 runtime `.o`, and independently cached link steps, `#2556`).
//!
//! Each entry is keyed by the pinned tool identity (`id`, `version`, executable
//! `sha256`), exact step arguments and environment, the settings the tool takes
//! from the user's environment, sorted cryptographic digests
//! of every declared input file, and declared output paths/kinds. The outputs
//! are objects of the user's content store, which the record of the step names.
//! Both are verified when read, so damaged, truncated, or removed ones degrade
//! safely to a cache miss and self-heal on the next write.

use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock, PoisonError};
use std::time::UNIX_EPOCH;

use flick_backend::{ArtifactKind, StepOutput, ToolchainStep};
use flick_core::project::store;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use tracing::debug;

use super::verified;
use crate::artifact::{Artifact, EXECUTABLE_CACHE_BYTES, file_size_limit};
use crate::backends::tools;
use crate::package_cache::Objects;
use crate::saved;

const KIND: &str = "toolchain-step-v3";

/// The directory of the records in the cache directory.
const RECORDS: &str = "steps";

/// How many records each of its 256 shards keeps: those written last.
const KEPT: usize = 64;

/// A record names at most as many objects as the largest outputs take.
const RECORD_LIMIT: usize = 64 * 32;
const RAM_CACHE_MAX_ENTRIES: usize = 512;
const RAM_CACHE_MAX_BYTES: usize = 32 << 20;

#[derive(Deserialize)]
struct StoredOutput {
    path: String,
    kind: u8,
    #[serde(with = "serde_bytes")]
    bytes: Vec<u8>,
}

#[derive(Serialize)]
struct StoredOutputRef<'a> {
    path: &'a str,
    kind: u8,
    #[serde(with = "serde_bytes")]
    bytes: &'a [u8],
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct FileStamp {
    len: u64,
    mtime_ns: u128,
    ctime_ns: i128,
    ino: u64,
}

fn file_stamp(path: &Path) -> Option<FileStamp> {
    let meta = fs::metadata(path).ok()?;
    let mtime_ns = meta
        .modified()
        .ok()?
        .duration_since(UNIX_EPOCH)
        .ok()?
        .as_nanos();
    #[cfg(unix)]
    let (ctime_ns, ino) = {
        use std::os::unix::fs::MetadataExt;
        (
            i128::from(meta.ctime()) * 1_000_000_000 + i128::from(meta.ctime_nsec()),
            meta.ino(),
        )
    };
    #[cfg(not(unix))]
    let (ctime_ns, ino) = (0, 0);
    Some(FileStamp {
        len: meta.len(),
        mtime_ns,
        ctime_ns,
        ino,
    })
}

struct StepRamCache {
    total_bytes: usize,
    entries: HashMap<PathBuf, (FileStamp, Vec<Artifact>)>,
}

impl StepRamCache {
    fn new() -> Self {
        Self {
            total_bytes: 0,
            entries: HashMap::new(),
        }
    }

    fn insert(&mut self, path: PathBuf, stamp: FileStamp, outputs: Vec<Artifact>) {
        let entry_bytes: usize = outputs.iter().map(|a| a.contents.len()).sum();
        if entry_bytes > RAM_CACHE_MAX_BYTES / 4 {
            return;
        }
        if self.entries.len() >= RAM_CACHE_MAX_ENTRIES
            || self.total_bytes.saturating_add(entry_bytes) > RAM_CACHE_MAX_BYTES
        {
            self.entries.clear();
            self.total_bytes = 0;
        }
        if let Some((_, old)) = self.entries.insert(path, (stamp, outputs)) {
            let old_bytes: usize = old.iter().map(|a| a.contents.len()).sum();
            self.total_bytes = self.total_bytes.saturating_sub(old_bytes);
        }
        self.total_bytes = self.total_bytes.saturating_add(entry_bytes);
    }
}

fn ram_cache() -> &'static Mutex<StepRamCache> {
    static CACHE: OnceLock<Mutex<StepRamCache>> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(StepRamCache::new()))
}

/// Aggregated hit/miss telemetry for one `execute::run` invocation.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub(crate) struct StepStats {
    pub object_hits: usize,
    pub object_misses: usize,
    pub link_hits: usize,
    pub link_misses: usize,
}

impl StepStats {
    pub(crate) fn record_step(&mut self, step: &ToolchainStep, hit: bool) {
        let is_link = step.id.contains("link")
            || step
                .outputs
                .iter()
                .any(|o| o.kind == ArtifactKind::Executable);
        match (is_link, hit) {
            (true, true) => self.link_hits += 1,
            (true, false) => self.link_misses += 1,
            (false, true) => self.object_hits += 1,
            (false, false) => self.object_misses += 1,
        }
    }

    pub(crate) fn emit_timings(self) {
        if self.object_hits > 0 {
            debug!(
                counter = "step cache object hits",
                count = self.object_hits as u64
            );
        }
        if self.object_misses > 0 {
            debug!(
                counter = "step cache object misses",
                count = self.object_misses as u64
            );
        }
        if self.link_hits > 0 {
            debug!(
                counter = "step cache link hits",
                count = self.link_hits as u64
            );
        }
        if self.link_misses > 0 {
            debug!(
                counter = "step cache link misses",
                count = self.link_misses as u64
            );
        }
    }
}

/// The user's cache directory, where the records and the store are.
pub(crate) fn default_dir() -> Option<PathBuf> {
    store::cache_dir()
}

/// Removes the oldest records of the cache directory `dir`.
pub(crate) fn trim(dir: &Path) {
    let shards = fs::read_dir(dir.join(RECORDS)).into_iter().flatten();
    for shard in shards.flatten() {
        saved::keep_newest(&shard.path(), KEPT);
    }
}

fn kind_tag(kind: ArtifactKind) -> u8 {
    match kind {
        ArtifactKind::Source => 1,
        ArtifactKind::Object => 2,
        ArtifactKind::Executable => 3,
        ArtifactKind::Metadata => 4,
        ArtifactKind::SourceMap => 5,
        ArtifactKind::Resource => 6,
        ArtifactKind::Declaration => 7,
    }
}

fn tag_kind(tag: u8) -> Option<ArtifactKind> {
    match tag {
        1 => Some(ArtifactKind::Source),
        2 => Some(ArtifactKind::Object),
        3 => Some(ArtifactKind::Executable),
        4 => Some(ArtifactKind::Metadata),
        5 => Some(ArtifactKind::SourceMap),
        6 => Some(ArtifactKind::Resource),
        7 => Some(ArtifactKind::Declaration),
        _ => None,
    }
}

/// Computes the deterministic SHA-256 content key for one hermetic `ToolchainStep`.
/// Its tool runs with the settings that [`tools::inherited`] gives.
///
/// shortcut: headers and libraries of the system are not in the key, as no
/// tool names them; add them once a step reports what it read.
pub(crate) fn action_key(step: &ToolchainStep, inputs: &[(String, &[u8])]) -> String {
    key_of(step, inputs, &tools::inherited(&step.toolchain.id))
}

fn key_of(
    step: &ToolchainStep,
    inputs: &[(String, &[u8])],
    inherited: &[(&str, Vec<u8>)],
) -> String {
    let mut hash = Sha256::new();
    let feed = |h: &mut Sha256, bytes: &[u8]| {
        h.update((bytes.len() as u64).to_le_bytes());
        h.update(bytes);
    };
    feed(&mut hash, KIND.as_bytes());
    feed(&mut hash, step.toolchain.id.as_bytes());
    feed(&mut hash, step.toolchain.version.as_bytes());
    feed(&mut hash, step.toolchain.sha256.as_bytes());
    hash.update((step.arguments.len() as u64).to_le_bytes());
    for arg in &step.arguments {
        feed(&mut hash, arg.as_bytes());
    }
    let mut env_pairs: Vec<(&str, &str)> = step
        .environment
        .iter()
        .map(|e| (e.key.as_str(), e.value.as_str()))
        .collect();
    env_pairs.sort_unstable();
    hash.update((env_pairs.len() as u64).to_le_bytes());
    for (k, v) in env_pairs {
        feed(&mut hash, k.as_bytes());
        feed(&mut hash, v.as_bytes());
    }
    hash.update((inherited.len() as u64).to_le_bytes());
    for (name, value) in inherited {
        feed(&mut hash, name.as_bytes());
        feed(&mut hash, value);
    }
    let mut input_digests: Vec<(&str, [u8; 32])> = inputs
        .iter()
        .map(|(path, bytes)| {
            let d: [u8; 32] = Sha256::digest(bytes).into();
            (path.as_str(), d)
        })
        .collect();
    input_digests.sort_unstable();
    hash.update((input_digests.len() as u64).to_le_bytes());
    for (path, digest) in input_digests {
        feed(&mut hash, path.as_bytes());
        hash.update(digest);
    }
    hash.update((step.outputs.len() as u64).to_le_bytes());
    for out in &step.outputs {
        feed(&mut hash, out.path.as_bytes());
        hash.update([kind_tag(out.kind)]);
    }
    format!("{:x}", hash.finalize())
}

fn entry_path(dir: &Path, action: &str) -> Option<PathBuf> {
    if action.len() != 64 || !action.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    Some(dir.join(RECORDS).join(&action[..2]).join(action))
}

/// Loads and validates cached outputs for `action`; returns `None` on miss or damage.
pub(crate) fn load(dir: &Path, action: &str, expected: &[StepOutput]) -> Option<Vec<Artifact>> {
    let path = entry_path(dir, action)?;
    let stamp = file_stamp(&path)?;
    if let Some((cached_stamp, cached_outputs)) = ram_cache()
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .entries
        .get(&path)
        && *cached_stamp == stamp
        && cached_outputs.len() == expected.len()
        && cached_outputs
            .iter()
            .zip(expected)
            .all(|(a, decl)| a.path == decl.path && a.kind == decl.kind)
    {
        return Some(cached_outputs.clone());
    }
    let record = verified::read(&path, KIND, action, RECORD_LIMIT)?;
    let (ids, []) = record.as_chunks() else {
        return None;
    };
    let objects = Objects::at(dir);
    let raw = objects.load_all(ids);
    objects.tell();
    let raw = raw?;
    let stored: Vec<StoredOutput> = ciborium::from_reader(raw.as_slice()).ok()?;
    if stored.len() != expected.len() {
        return None;
    }
    let mut out = Vec::with_capacity(stored.len());
    for (item, decl) in stored.into_iter().zip(expected) {
        let kind = tag_kind(item.kind)?;
        if item.path != decl.path || kind != decl.kind {
            return None;
        }
        if item.bytes.len() > file_size_limit(kind) {
            return None;
        }
        out.push(Artifact {
            path: item.path,
            contents: item.bytes,
            kind,
        });
    }
    ram_cache()
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .insert(path, stamp, out.clone());
    Some(out)
}

/// Atomically stores verified outputs for `action`; I/O errors degrade cleanly to uncached.
pub(crate) fn store(dir: &Path, action: &str, outputs: &[Artifact]) {
    let Some(path) = entry_path(dir, action) else {
        return;
    };
    let stored: Vec<StoredOutputRef<'_>> = outputs
        .iter()
        .map(|a| StoredOutputRef {
            path: &a.path,
            kind: kind_tag(a.kind),
            bytes: &a.contents,
        })
        .collect();
    let mut payload = Vec::new();
    let objects = Objects::at(dir);
    if ciborium::into_writer(&stored, &mut payload).is_ok()
        && payload.len() <= EXECUTABLE_CACHE_BYTES
        && let Some(ids) = objects.save_all(&payload)
        && verified::write(&path, KIND, action, ids.concat()).is_ok()
        && let Some(stamp) = file_stamp(&path)
    {
        ram_cache()
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .insert(path, stamp, outputs.to_vec());
    }
    objects.tell();
}

#[cfg(test)]
mod tests {
    use std::{env, process};

    use flick_backend::{StepOutput, Toolchain, ToolchainStep};
    use flick_core::ir::identity::DirectoryHost;

    use super::{
        ArtifactKind, KEPT, RAM_CACHE_MAX_BYTES, entry_path, fs, key_of, load, store, trim,
    };
    use crate::artifact::Artifact;

    #[test]
    fn a_step_whose_outputs_are_gone_runs_again() {
        let root = env::temp_dir().join(format!("flick-step-cache-{}", process::id()));
        let _ = fs::remove_dir_all(&root);
        let action = "ab".repeat(32);
        // too large to be kept in memory, and for one object
        let made = [Artifact {
            path: "program".into(),
            contents: vec![7; RAM_CACHE_MAX_BYTES / 2 + 1],
            kind: ArtifactKind::Executable,
        }];
        let expected = [StepOutput {
            id: "program".into(),
            path: "program".into(),
            kind: ArtifactKind::Executable,
        }];
        let found = || load(&root, &action, &expected);
        assert!(found().is_none());
        store(&root, &action, &made);
        assert_eq!(found().as_deref(), Some(&made[..]));
        DirectoryHost::new(&root).trim(0);
        assert!(found().is_none());
        store(&root, &action, &made);
        assert_eq!(found().as_deref(), Some(&made[..]));

        let record = entry_path(&root, &action).expect("a record");
        let shard = record.parent().expect("a shard");
        for n in 0..KEPT + 3 {
            fs::write(shard.join(n.to_string()), b"").expect("written");
        }
        trim(&root);
        assert_eq!(fs::read_dir(shard).expect("the shard").count(), KEPT);
        let _ = fs::remove_dir_all(&root);
    }
    #[test]
    fn a_step_runs_again_when_its_tool_finds_other_settings() {
        let step = ToolchainStep {
            id: "compile".into(),
            toolchain: Toolchain {
                id: "clang".into(),
                version: "20".into(),
                sha256: "ab".repeat(32),
            },
            arguments: Vec::new(),
            environment: Vec::new(),
            inputs: Vec::new(),
            outputs: Vec::new(),
            dependencies: Vec::new(),
        };
        let key = |set: &[(&str, &str)]| {
            let set: Vec<_> = (set.iter())
                .map(|(name, value)| (*name, value.as_bytes().to_vec()))
                .collect();
            key_of(&step, &[], &set)
        };
        let keys = [
            key(&[]),
            key(&[("CPATH", "/one")]),
            key(&[("CPATH", "/two")]),
            key(&[("LIBRARY_PATH", "/one")]),
        ];
        for (at, one) in keys.iter().enumerate() {
            assert!(!keys[..at].contains(one), "{at}");
        }
        assert_eq!(key(&[("CPATH", "/one")]), keys[1]);
    }
}
