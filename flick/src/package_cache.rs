//! The checked and lowered modules of source packages, saved in the user's
//! cache directory: a check or build takes those of a library whose
//! sources, dependencies, compiler and project configuration are unchanged
//! instead of checking the library again. The project's own modules are
//! saved there too, each under a key of everything its checking read.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, OnceLock, PoisonError};
use std::{fs, io};

use flick_core::diagnostics::Diagnostic;
use flick_core::project::{
    self, CachedModule, Compilation, Fresh, Host, ModuleCache, ModuleStore, PackageCache, Project,
    SavedModule, TargetOverride, store,
};
use flick_core::source::SourceMap;
use sha2::{Digest, Sha256};
use tracing::{Level, debug, enabled};

use crate::cache::{files_under, verified};
use crate::{builtins, fetch, saved, toolchain};

mod objects;
mod remote;

#[cfg(feature = "vm")]
pub(crate) use remote::{agent as remote_agent, plain_endpoint};

static REMOTE: OnceLock<remote::Remote> = OnceLock::new();

pub(crate) fn configure_replica(offline: bool) {
    if let Some(replica) = remote::Remote::configured(offline) {
        let _ = REMOTE.set(replica);
    }
}

pub(crate) fn trust_scope() -> Option<&'static str> {
    REMOTE.get().map(|replica| replica.scope.as_str())
}

const PREFIX: &str = "packages-";

const MODULES: &str = "modules-";

/// How many of the project's modules the cache directory keeps: those
/// written last.
const KEPT_MODULES: usize = 1024;

/// The kinds of the records of the project's modules and of their inputs,
/// which a checksum binds to their keys.
const MODULE_RECORD: &str = "module-json-v1";
const INPUTS_RECORD: &str = "module-inputs-json-v1";

/// `run` with the modules of packages saved so far, if any, saving the
/// ones it gives back.
pub fn with_saved<R>(run: impl FnOnce(Option<&PackageCache>) -> (R, Vec<Fresh>)) -> R {
    with_saved_from(|path| fs::read(path), None, run)
}

fn with_saved_from<R>(
    read: impl Fn(&Path) -> io::Result<Vec<u8>>,
    current: Option<&dyn Fn() -> bool>,
    run: impl FnOnce(Option<&PackageCache>) -> (R, Vec<Fresh>),
) -> R {
    let Some(saved) = Saved::new() else {
        return run(None).0;
    };
    let (result, fresh) = saved.with(read, |cache| run(Some(cache)));
    if !fresh.is_empty() && current.is_none_or(|valid| valid()) {
        saved.save(fresh);
    }
    result
}

/// Compiles what `roots` reach, with an optional target/option override
/// (from CLI `--target`, resolved backend options, loaded backend descriptor,
/// or `flick test`), reusing and updating saved package modules.
pub fn compile_for(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
    target: Option<&TargetOverride>,
    kept: Option<&mut ModuleCache>,
) -> (Vec<Diagnostic>, Compilation) {
    compile_at(host, sources, project, roots, target, kept, None)
}

/// Use the build's pinned source bytes for package identity and publish its
/// newly checked cache records only while that snapshot remains current.
pub(crate) fn compile_at(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
    target: Option<&TargetOverride>,
    kept: Option<&mut ModuleCache>,
    current: Option<&dyn Fn() -> bool>,
) -> (Vec<Diagnostic>, Compilation) {
    with_modules_at(kept, current, |kept| {
        with_saved_from(
            |path| host.read(path),
            current,
            |saved| {
                let (diagnostics, compilation, fresh) =
                    project::compile_for(host, sources, project, roots, saved, target, kept);
                ((diagnostics, compilation), fresh)
            },
        )
    })
}

/// `run` with `kept`, the cache of a command that runs again; else with a
/// cache of this one run, which takes the project's modules earlier runs
/// saved and saves those it checks.
pub fn with_modules<R>(
    kept: Option<&mut ModuleCache>,
    run: impl FnOnce(Option<&mut ModuleCache>) -> R,
) -> R {
    with_modules_at(kept, None, run)
}

fn with_modules_at<R>(
    kept: Option<&mut ModuleCache>,
    current: Option<&dyn Fn() -> bool>,
    run: impl FnOnce(Option<&mut ModuleCache>) -> R,
) -> R {
    if let Some(kept) = kept {
        kept.explain(enabled!(Level::DEBUG));
        let result = run(Some(&mut *kept));
        explain(kept);
        if current.is_some_and(|valid| !valid()) {
            *kept = ModuleCache::default();
        }
        return result;
    }
    let Some(saved) = Saved::new() else {
        return run(None);
    };
    let dir = saved.dir.with_file_name("modules");
    // what a later miss of each path names as changed, apart from the modules
    let inputs_dir = saved.dir.with_file_name("module-inputs");
    let binary = saved.binary.replacen(PREFIX, MODULES, 1);
    let wrote = Arc::new(AtomicBool::new(false));
    let path = {
        let (dir, binary) = (dir.clone(), binary.clone());
        move |key: &str| dir.join(format!("{binary}{key}.json"))
    };
    let (load, save) = (path.clone(), path);
    let inputs_path = {
        let (dir, binary) = (inputs_dir.clone(), binary.clone());
        move |path: &str| dir.join(format!("{binary}{path}.json"))
    };
    let (read_inputs, write_inputs) = (inputs_path.clone(), inputs_path);
    // A check may finish individual modules in parallel. Keep their encoded
    // records private until the transaction has checked all its reads.
    let pending = current.map(|_| Arc::new(Mutex::new(Vec::new())));
    let save_file = {
        let pending = pending.clone();
        move |path: PathBuf, bytes: Vec<u8>| {
            if let Some(queued) = &pending {
                queued
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .push((path, bytes));
                true
            } else {
                saved::write(&path, &bytes).is_ok()
            }
        }
    };
    let save_inputs = save_file.clone();
    let written = Arc::clone(&wrote);
    let mut cache = ModuleCache::stored(ModuleStore {
        inputs: Box::new(move |path| {
            let bytes = verified::read(&read_inputs(path), INPUTS_RECORD, path, objects::LIMIT)?;
            serde_json::from_slice(&bytes).ok()
        }),
        keep_inputs: Box::new(move |path, parts| {
            if let Ok(json) = serde_json::to_vec(parts) {
                save_inputs(
                    write_inputs(path),
                    verified::seal(INPUTS_RECORD, path, json),
                );
            }
        }),
        salt: saved.salt,
        load: Box::new(move |key| {
            let bytes = verified::read(&load(key), MODULE_RECORD, key, objects::LIMIT)?;
            serde_json::from_slice::<SavedModule>(&bytes).ok()
        }),
        save: Box::new(move |key, module| {
            if let Ok(json) = serde_json::to_vec(module)
                && save_file(save(key), verified::seal(MODULE_RECORD, key, json))
            {
                written.store(true, Ordering::Relaxed);
            }
        }),
    });
    cache.explain(enabled!(Level::DEBUG));
    let result = run(Some(&mut cache));
    explain(&cache);
    if let (Some(pending), Some(valid)) = (pending, current) {
        let mut writes = pending.lock().unwrap_or_else(PoisonError::into_inner);
        if !writes.is_empty() && !valid() {
            return result;
        }
        for (path, bytes) in writes.drain(..) {
            let _ = saved::write(&path, &bytes);
        }
    }
    if wrote.load(Ordering::Relaxed) {
        // other binaries' modules are stale once this one saves
        for dir in [&dir, &inputs_dir] {
            saved::evict_others(dir, MODULES, &binary);
            saved::keep_newest(dir, KEPT_MODULES);
        }
    }
    result
}

/// Says for `--timings` what the run did with each module of the project;
/// a cache records that only while someone listens.
fn explain(cache: &ModuleCache) {
    for (module, reason) in cache.reasons() {
        debug!(module = %module, reason = %reason, "module cache");
    }
}

/// Where this compiler keeps the modules of packages, and what keys them
/// besides each package.
struct Saved {
    dir: PathBuf,
    /// The start of this binary's file names.
    binary: String,
    salt: String,
}

impl Saved {
    /// `None` without a cache directory or a known binary: nothing is saved.
    fn new() -> Option<Saved> {
        let fingerprint = toolchain::fingerprint()?;
        let mut root = store::cache_dir()?;
        if let Some(scope) = trust_scope() {
            root = root.join("package-trust").join(scope);
        }
        Some(Saved {
            dir: root.join("packages"),
            binary: format!("{PREFIX}{fingerprint}-"),
            salt: format!("{fingerprint} {}", builtins::implicit_hash()),
        })
    }

    /// `f` with the modules saved so far.
    fn with<R>(
        &self,
        read: impl Fn(&Path) -> io::Result<Vec<u8>>,
        f: impl FnOnce(&PackageCache) -> R,
    ) -> R {
        let saved = |key: &str| -> Option<Vec<CachedModule>> {
            let index = self.path(key);
            let dir = self.dir.with_file_name("package-objects");
            objects::load(&index, &dir, key).or_else(|| REMOTE.get()?.load(&index, &dir, key))
        };
        f(&PackageCache {
            salt: &self.salt,
            identity: &|dir, checksum| identity(dir, checksum, &read),
            saved: &saved,
        })
    }

    /// Saves `fresh`. Any failure only means the packages are checked again.
    fn save(&self, fresh: Vec<Fresh>) {
        if fresh.is_empty() {
            return;
        }
        // other binaries' files are stale once this one saves
        saved::evict_others(&self.dir, PREFIX, &self.binary);
        let objects = self.dir.with_file_name("package-objects");
        for Fresh { key, modules } in fresh {
            let _ = objects::save(&self.path(&key), &objects, &key, &modules);
        }
        saved::keep_newest(&objects, KEPT_MODULES);
    }

    fn path(&self, key: &str) -> PathBuf {
        self.dir.join(format!("{}{key}.json", self.binary))
    }
}

/// A fetched package by the checksum `flick.lock` pins, which names its
/// directory in the package store, where it never changes; a path package
/// by the names and texts of the modules under its source directory `dir`.
fn identity(
    dir: &Path,
    checksum: Option<&str>,
    read: &dyn Fn(&Path) -> io::Result<Vec<u8>>,
) -> Option<String> {
    if let Some(checksum) = checksum {
        return Some(checksum.to_owned());
    }
    let mut files = Vec::new();
    files_under(dir, &mut files);
    let mut hasher = Sha256::new();
    for file in files
        .iter()
        .filter(|f| f.extension().is_some_and(|e| e == "fl"))
    {
        hasher.update(file.strip_prefix(dir).ok()?.to_string_lossy().as_bytes());
        hasher.update([0]);
        hasher.update(read(file).ok()?);
        hasher.update([0]);
    }
    Some(fetch::hex(&hasher.finalize()))
}
