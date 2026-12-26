//! Bundled official-package seeding and tamper-proof tree verification.
//!
//! Release archives bundle official packages alongside `seed/seed.json`
//! (name, version, source, expected tree hash). On first offline use—either
//! `flick install --offline` or a manifest-less run—the compiler copies the
//! package from the seed directory into `<store>/<tree_hash>` and records a
//! pin at `<store>/official/<name>-<version>`.
//!
//! Every official package read from the store (via `flick.lock`,
//! `<store>/official/`, or `seed/`) has its directory tree re-hashed and
//! checked against the expected digest, refusing symlinks and any modified,
//! added, or missing files before granting `@lang` / `flick:` trust.

use std::path::{Path, PathBuf};
use std::{env, fs, io, process};

use flick_core::implicit_packages::is_official_package;
use flick_core::project::CONFIG_FILE;
use flick_core::project::config::Source;
use flick_core::project::trust::is_official_release;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use super::download::hex;
use crate::saved;

const SEED_SCHEMA_VERSION: u32 = 1;
const SEED_MANIFEST: &str = "seed.json";
const OFFICIAL_PINS_DIR: &str = "official";

/// A verified official package materialized in the package store.
pub struct Seeded {
    pub version: String,
    pub source: String,
    /// `sha256:` followed by the verified lowercase hex tree hash.
    pub checksum: String,
    pub package_dir: PathBuf,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SeedManifest {
    version: u32,
    packages: Vec<SeedEntry>,
}

#[derive(Debug, Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct SeedEntry {
    name: String,
    version: String,
    source: String,
    tree_hash: String,
}

/// Extracts the release version from an official release source
/// (`std-v<version>`), returning `None` for non-official sources or unsafe
/// version strings.
pub fn official_version<'a>(name: &str, source: &'a Source) -> Option<&'a str> {
    if !is_official_release(name, source) {
        return None;
    }
    let Source::Git { tag, .. } = source else {
        return None;
    };
    let version = tag.strip_prefix("std-v")?;
    let safe = !version.is_empty()
        && !version.contains("..")
        && version
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_'));
    safe.then_some(version)
}

/// Resolves an official release package from `<store>/official/<name>-<version>`
/// or from a bundled `seed/` directory, seeding `<store>/<tree_hash>` and
/// verifying tree integrity. Returns `Ok(None)` when neither pin nor seed
/// knows `(name, version)`, and `Err(_)` on corruption or tampering.
pub fn resolve_official(
    name: &str,
    source: &Source,
    store: &Path,
) -> Result<Option<Seeded>, String> {
    let Some(version) = official_version(name, source) else {
        return Ok(None);
    };
    let source_key = source.key();
    let pin_path = store
        .join(OFFICIAL_PINS_DIR)
        .join(format!("{name}-{version}"));
    let seed_match = find_seed_entry(name, version, &source_key)?;

    if fs::symlink_metadata(&pin_path).is_ok() {
        let pin = read_pin(&pin_path, name, version, &source_key)?;
        if let Some((_, ref entry)) = seed_match
            && !pin.tree_hash.eq_ignore_ascii_case(&entry.tree_hash)
        {
            return Err(format!(
                "integrity check failed for `{name}` {version}: store pin `{}` disagrees with bundled seed `{}`",
                pin.tree_hash, entry.tree_hash
            ));
        }
        let expected_hash = pin.tree_hash.to_ascii_lowercase();
        let store_root = store.join(&expected_hash);
        verify_store_tree(&store_root, &expected_hash)?;
        let package_dir = store_root.join("packages").join(name);
        if !package_dir.join(CONFIG_FILE).is_file() {
            return Err(format!(
                "integrity check failed for `{name}` {version}: missing `{CONFIG_FILE}` in `{}`",
                package_dir.display()
            ));
        }
        return Ok(Some(Seeded {
            version: pin.version,
            source: pin.source,
            checksum: format!("sha256:{expected_hash}"),
            package_dir,
        }));
    }

    let Some((seed_dir, entry)) = seed_match else {
        return Ok(None);
    };
    let expected_hash = entry.tree_hash.to_ascii_lowercase();
    let store_root = store.join(&expected_hash);
    if fs::symlink_metadata(&store_root).is_ok() {
        verify_store_tree(&store_root, &expected_hash)?;
    } else {
        stage_seed_package(&seed_dir, name, store, &store_root, &expected_hash)?;
    }
    let package_dir = store_root.join("packages").join(name);
    if !package_dir.join(CONFIG_FILE).is_file() {
        return Err(format!(
            "integrity check failed for seeded `{name}` {version}: missing `{CONFIG_FILE}` in `{}`",
            package_dir.display()
        ));
    }
    let pin = SeedEntry {
        name: entry.name,
        version: entry.version.clone(),
        source: entry.source.clone(),
        tree_hash: expected_hash.clone(),
    };
    let pin_json = serde_json::to_vec_pretty(&pin)
        .map_err(|e| format!("cannot serialize official store pin for `{name}`: {e}"))?;
    saved::write(&pin_path, &pin_json)
        .map_err(|e| format!("cannot write `{}`: {e}", pin_path.display()))?;

    Ok(Some(Seeded {
        version: entry.version,
        source: entry.source,
        checksum: format!("sha256:{expected_hash}"),
        package_dir,
    }))
}

/// Re-verifies that `store_root` is a symlink-free directory whose tree hash
/// equals `expected_checksum` (either `sha256:<hex>` or raw 64-char hex).
pub fn verify_store_tree(store_root: &Path, expected_checksum: &str) -> Result<(), String> {
    let expected = expected_checksum
        .strip_prefix("sha256:")
        .unwrap_or(expected_checksum);
    if !is_hex_sha256(expected) {
        return Err(format!(
            "integrity check failed for `{}`: invalid checksum `{expected_checksum}`",
            store_root.display()
        ));
    }
    let meta = fs::symlink_metadata(store_root)
        .map_err(|e| format!("integrity check failed for `{}`: {e}", store_root.display()))?;
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return Err(format!(
            "integrity check failed for `{}`: expected a directory, not a symlink or file",
            store_root.display()
        ));
    }
    let actual = strict_tree_hash(store_root)
        .map_err(|e| format!("integrity check failed for `{}`: {e}", store_root.display()))?;
    if !actual.eq_ignore_ascii_case(expected) {
        return Err(format!(
            "integrity check failed for `{}`: expected sha256:{}, found sha256:{actual} \
             (package store may be corrupted or tampered with)",
            store_root.display(),
            expected.to_ascii_lowercase()
        ));
    }
    Ok(())
}

/// Computes the canonical tree hash of `dir`, refusing any symlinks or
/// non-regular files.
pub fn strict_tree_hash(dir: &Path) -> io::Result<String> {
    let mut files = Vec::new();
    collect_strict(dir, dir, &mut files)?;
    files.sort();
    let mut hasher = Sha256::new();
    for relative in files {
        let bytes = fs::read(dir.join(&relative))?;
        hasher.update(relative.as_bytes());
        hasher.update([0]);
        hasher.update((bytes.len() as u64).to_le_bytes());
        hasher.update(&bytes);
    }
    Ok(hex(&hasher.finalize()))
}

fn collect_strict(root: &Path, dir: &Path, out: &mut Vec<String>) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let file_type = entry.file_type()?;
        if file_type.is_symlink() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("unexpected symlink `{}`", path.display()),
            ));
        }
        if file_type.is_dir() {
            collect_strict(root, &path, out)?;
        } else if file_type.is_file() {
            let relative = path.strip_prefix(root).unwrap_or(&path);
            let parts: Vec<String> = relative
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect();
            out.push(parts.join("/"));
        } else {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("unexpected non-regular entry `{}`", path.display()),
            ));
        }
    }
    Ok(())
}

/// The directories a release may keep its `seed` in.
pub fn dirs() -> Vec<PathBuf> {
    if let Some(explicit) = env::var_os("FLICK_SEED_DIR").filter(|v| !v.is_empty()) {
        return vec![PathBuf::from(explicit)];
    }
    let mut dirs = Vec::new();
    let mut push_from_exe = |exe: &Path| {
        let Some(bin_dir) = exe.parent() else {
            return;
        };
        let beside = bin_dir.join("seed");
        if !dirs.contains(&beside) {
            dirs.push(beside);
        }
        if let Some(prefix) = bin_dir.parent() {
            let share = prefix.join("share/flick/seed");
            if !dirs.contains(&share) {
                dirs.push(share);
            }
        }
    };
    if let Ok(exe) = env::current_exe() {
        push_from_exe(&exe);
        if let Ok(canon) = fs::canonicalize(&exe)
            && canon != exe
        {
            push_from_exe(&canon);
        }
    }
    dirs
}

fn find_seed_entry(
    name: &str,
    version: &str,
    source_key: &str,
) -> Result<Option<(PathBuf, SeedEntry)>, String> {
    for dir in dirs() {
        let manifest_path = dir.join(SEED_MANIFEST);
        let Ok(meta) = fs::symlink_metadata(&manifest_path) else {
            continue;
        };
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(format!(
                "invalid seed manifest `{}`: expected a regular file",
                manifest_path.display()
            ));
        }
        let text = fs::read_to_string(&manifest_path)
            .map_err(|e| format!("cannot read `{}`: {e}", manifest_path.display()))?;
        let manifest: SeedManifest = serde_json::from_str(&text)
            .map_err(|e| format!("invalid seed manifest `{}`: {e}", manifest_path.display()))?;
        if manifest.version != SEED_SCHEMA_VERSION {
            return Err(format!(
                "unsupported seed manifest version {} in `{}` (expected {SEED_SCHEMA_VERSION})",
                manifest.version,
                manifest_path.display()
            ));
        }
        if let Some(entry) = manifest
            .packages
            .into_iter()
            .find(|p| p.name == name && p.version == version)
        {
            if !is_official_package(&entry.name) {
                return Err(format!(
                    "invalid seed manifest `{}`: `{}` is not an official package",
                    manifest_path.display(),
                    entry.name
                ));
            }
            if !is_hex_sha256(&entry.tree_hash) {
                return Err(format!(
                    "invalid seed manifest `{}`: invalid tree_hash for `{name}`",
                    manifest_path.display()
                ));
            }
            if entry.source != source_key {
                return Err(format!(
                    "invalid seed manifest `{}`: `{name}` source `{}` does not match `{source_key}`",
                    manifest_path.display(),
                    entry.source
                ));
            }
            return Ok(Some((dir, entry)));
        }
    }
    Ok(None)
}

fn read_pin(
    pin_path: &Path,
    name: &str,
    version: &str,
    source_key: &str,
) -> Result<SeedEntry, String> {
    let meta = fs::symlink_metadata(pin_path)
        .map_err(|e| format!("cannot inspect `{}`: {e}", pin_path.display()))?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(format!(
            "invalid official store pin `{}`: expected a regular file",
            pin_path.display()
        ));
    }
    let text = fs::read_to_string(pin_path)
        .map_err(|e| format!("cannot read `{}`: {e}", pin_path.display()))?;
    let pin: SeedEntry = serde_json::from_str(&text)
        .map_err(|e| format!("invalid official store pin `{}`: {e}", pin_path.display()))?;
    if pin.name != name
        || pin.version != version
        || pin.source != source_key
        || !is_hex_sha256(&pin.tree_hash)
    {
        return Err(format!(
            "invalid official store pin `{}`: pin metadata does not match `{name}` {version}",
            pin_path.display()
        ));
    }
    Ok(pin)
}

fn stage_seed_package(
    seed_dir: &Path,
    name: &str,
    store: &Path,
    store_root: &Path,
    expected_hash: &str,
) -> Result<(), String> {
    let src_pkg = seed_dir.join("packages").join(name);
    let src_meta = fs::symlink_metadata(&src_pkg).map_err(|e| {
        format!(
            "cannot read seeded package `{name}` at `{}`: {e}",
            src_pkg.display()
        )
    })?;
    if src_meta.file_type().is_symlink() || !src_meta.is_dir() {
        return Err(format!(
            "seeded package `{name}` at `{}` is not a regular directory",
            src_pkg.display()
        ));
    }
    fs::create_dir_all(store).map_err(|e| format!("cannot create `{}`: {e}", store.display()))?;
    let staging = staging_dir(store)?;
    let result = (|| -> Result<(), String> {
        let dest_pkg = staging.join("packages").join(name);
        copy_tree_strict(&src_pkg, &dest_pkg).map_err(|e| {
            format!(
                "cannot stage seeded `{name}` from `{}`: {e}",
                src_pkg.display()
            )
        })?;
        let actual_hash =
            strict_tree_hash(&staging).map_err(|e| format!("cannot hash staged `{name}`: {e}"))?;
        if !actual_hash.eq_ignore_ascii_case(expected_hash) {
            return Err(format!(
                "integrity check failed for seeded `{name}` at `{}`: expected sha256:{expected_hash}, found sha256:{actual_hash}",
                src_pkg.display()
            ));
        }
        match fs::rename(&staging, store_root) {
            Ok(()) => Ok(()),
            Err(_) if fs::symlink_metadata(store_root).is_ok() => {
                let _ = fs::remove_dir_all(&staging);
                verify_store_tree(store_root, expected_hash)
            }
            Err(e) => Err(format!(
                "cannot move seeded `{name}` into `{}`: {e}",
                store_root.display()
            )),
        }
    })();
    if result.is_err() {
        let _ = fs::remove_dir_all(&staging);
    }
    result
}

fn staging_dir(store: &Path) -> Result<PathBuf, String> {
    for attempt in 0..100u32 {
        let dir = store.join(format!(".seed-{}-{attempt}", process::id()));
        match fs::create_dir(&dir) {
            Ok(()) => return Ok(dir),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
            Err(e) => return Err(format!("cannot create `{}`: {e}", dir.display())),
        }
    }
    Err(format!(
        "cannot create a staging directory in `{}`",
        store.display()
    ))
}

fn copy_tree_strict(from: &Path, to: &Path) -> io::Result<()> {
    fs::create_dir_all(to)?;
    for entry in fs::read_dir(from)? {
        let entry = entry?;
        let path = entry.path();
        let file_type = entry.file_type()?;
        if file_type.is_symlink() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("unexpected symlink `{}`", path.display()),
            ));
        }
        let target = to.join(entry.file_name());
        if file_type.is_dir() {
            copy_tree_strict(&path, &target)?;
        } else if file_type.is_file() {
            fs::copy(&path, &target)?;
        } else {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("unexpected non-regular entry `{}`", path.display()),
            ));
        }
    }
    Ok(())
}

fn is_hex_sha256(hash: &str) -> bool {
    hash.len() == 64 && hash.bytes().all(|b| b.is_ascii_hexdigit())
}
