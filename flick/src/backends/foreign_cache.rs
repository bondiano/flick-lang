//! Process-local in-memory caches for backend package patterns and
//! stat-validated [`Foreign`] package reports.
//!
//! Keeps repeated LSP analyses from re-reading `.files.json` or re-scanning
//! ecosystem manifests/directories when none of the backend-declared inputs
//! changed on disk.

use std::collections::{BTreeSet, HashMap};
use std::fs::{self, Permissions};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock, PoisonError};
use std::time::SystemTime;

use flick_core::project::Foreign;

use super::packages;

/// What `stat` says of a file, with who may read it.
type FileStamp = Option<(bool, u64, Option<SystemTime>, Permissions)>;

struct CachedForeign {
    stamps: Vec<(PathBuf, FileStamp)>,
    foreign: Foreign,
}

fn pattern_cache() -> &'static Mutex<HashMap<String, Vec<String>>> {
    static CACHE: OnceLock<Mutex<HashMap<String, Vec<String>>>> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(HashMap::new()))
}

fn foreign_cache() -> &'static Mutex<HashMap<(PathBuf, String), CachedForeign>> {
    static CACHE: OnceLock<Mutex<HashMap<(PathBuf, String), CachedForeign>>> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(HashMap::new()))
}

pub(super) fn get_patterns(sha256: &str) -> Option<Vec<String>> {
    pattern_cache()
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .get(sha256)
        .cloned()
}

pub(super) fn put_patterns(sha256: &str, patterns: &[String]) {
    pattern_cache()
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .insert(sha256.to_owned(), patterns.to_vec());
}

fn stamp_path(path: &Path) -> FileStamp {
    let meta = fs::metadata(path).ok()?;
    Some((
        meta.is_dir(),
        meta.len(),
        meta.modified().ok(),
        meta.permissions(),
    ))
}

/// Returns a cached [`Foreign`] report for `(canonical_root, backend_sha256)`
/// if every tracked input file and directory has the same metadata stamp.
pub(super) fn get_foreign(root: &Path, sha256: &str) -> Option<Foreign> {
    let key = (root.to_path_buf(), sha256.to_owned());
    let guard = foreign_cache()
        .lock()
        .unwrap_or_else(PoisonError::into_inner);
    let entry = guard.get(&key)?;
    if entry
        .stamps
        .iter()
        .all(|(path, expected)| stamp_path(path) == *expected)
    {
        return Some(entry.foreign.clone());
    }
    None
}

/// Records `foreign` under `(canonical_root, backend_sha256)`, stamping the
/// backend's reported inputs, matched package files, the directories listed to
/// match them, and top-level package directories (including ancestor
/// directories up to the scope ceiling).
pub(super) fn put_foreign(
    root: &Path,
    sha256: &str,
    patterns: &[String],
    inputs: &[String],
    foreign: &Foreign,
) {
    let mut watched: BTreeSet<PathBuf> = BTreeSet::new();
    for rel in inputs {
        let p = Path::new(rel);
        watched.insert(if p.is_absolute() {
            p.to_path_buf()
        } else {
            root.join(p)
        });
    }
    for rel in packages::named(root, patterns) {
        watched.insert(root.join(rel));
    }
    watched.extend(packages::listed(root, patterns));
    let top_dirs = packages::top_dirs(patterns);
    for dir in root.ancestors() {
        for top in &top_dirs {
            let candidate = dir.join(top);
            if candidate.exists() {
                watched.insert(candidate);
            }
        }
    }
    for top in &top_dirs {
        watched.insert(root.join(top));
    }
    for pattern in patterns {
        if !pattern.contains('*') && !pattern.contains('/') {
            watched.insert(root.join(pattern));
        }
    }
    let stamps: Vec<(PathBuf, FileStamp)> = watched
        .into_iter()
        .map(|p| {
            let s = stamp_path(&p);
            (p, s)
        })
        .collect();
    foreign_cache()
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .insert(
            (root.to_path_buf(), sha256.to_owned()),
            CachedForeign {
                stamps,
                foreign: foreign.clone(),
            },
        );
}
