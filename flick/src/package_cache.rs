//! The checked and lowered modules of fetched packages, saved in the user's
//! cache directory: a check or build takes those of a library whose
//! checksum, dependencies, compiler and project configuration are unchanged
//! instead of checking the library again. What the checks of all other
//! modules read and gave is saved there too: of the project and of packages
//! in other directories.

use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};
use std::{fs, io};

use flick_core::diagnostics::Diagnostic;
use flick_core::implicit_packages::is_official_package;
use flick_core::project::{
    self, CachedModule, Compilation, Fresh, Host, ModuleCache, PackageCache, Project,
    TargetOverride, store,
};
use flick_core::source::SourceMap;
use sha2::{Digest, Sha256};
use tracing::{Level, debug, enabled};

use crate::cache::files_under;
use crate::{builtins, fetch, saved, timings, toolchain};
pub(crate) use objects::Objects;
#[cfg(feature = "vm")]
pub(crate) use server::{HttpHost, agent as remote_agent, plain_endpoint};

use graphs::Graphs;

mod graphs;
mod objects;
mod packages;
mod remote;
mod server;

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

/// How many packages the cache directory has records of: those written last.
const KEPT: usize = 1024;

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
    saved.objects.tell();
    if let Some(replica) = REMOTE.get() {
        replica.objects.tell();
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
        compile(host, sources, project, roots, target, kept, current)
    })
}

/// Compiles modules of which some are no files of the project: what is found
/// is not kept among what its checks found, except for fetched packages.
pub(crate) fn compile_overlaid(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
    target: &TargetOverride,
) -> (Vec<Diagnostic>, Compilation) {
    with_modules_at(None, Some(&|| false), |kept| {
        compile(host, sources, project, roots, Some(target), kept, None)
    })
}

fn compile(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
    target: Option<&TargetOverride>,
    kept: Option<&mut ModuleCache>,
    current: Option<&dyn Fn() -> bool>,
) -> (Vec<Diagnostic>, Compilation) {
    with_saved_from(
        |path| host.read(path),
        current,
        |saved| {
            let (diagnostics, compilation, fresh) =
                project::compile_for(host, sources, project, roots, saved, target, kept);
            ((diagnostics, compilation), fresh)
        },
    )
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
    let graphs = Graphs::new(&saved.root, &saved.fingerprint);
    let mut cache = graphs.cache(saved.fingerprint);
    cache.explain(enabled!(Level::DEBUG));
    let result = run(Some(&mut cache));
    explain(&cache);
    graphs.publish(|| current.is_none_or(|valid| valid()));
    result
}

/// What the last run on the project at `root` recorded of its checks.
pub fn last_graph(root: &Path) -> Option<Vec<u8>> {
    let saved = Saved::new()?;
    Graphs::new(&saved.root, &saved.fingerprint).last_of(root)
}

/// Says for `--timings` what the run did with each module of the project;
/// a cache records that only while someone listens.
fn explain(cache: &ModuleCache) {
    for (module, reason) in cache.reasons() {
        debug!(module = %module, reason = %reason, "module cache");
    }
    if let Some(report) = cache.report() {
        timings::check(report.clone());
    }
}

/// Where this compiler keeps the modules of packages, and what keys them
/// besides each package.
struct Saved {
    root: PathBuf,
    dir: PathBuf,
    objects: Objects,
    fingerprint: String,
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
            root = remote::scoped(&root, scope);
        }
        Some(Saved {
            dir: root.join("packages"),
            objects: Objects::under(&root, Arc::default()),
            root,
            binary: format!("{PREFIX}{fingerprint}-"),
            salt: format!("{fingerprint} {}", builtins::implicit_hash()),
            fingerprint: fingerprint.clone(),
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
            let entry = self.objects.found(packages::find(&index, key));
            (entry.and_then(|entry| entry.read(&self.objects)))
                .or_else(|| REMOTE.get()?.load(&index, key))
        };
        f(&PackageCache {
            salt: &self.salt,
            identity: &|name, dir, checksum| identity(name, dir, checksum, &read),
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
        for Fresh { key, modules } in fresh {
            packages::save(&self.path(&key), &self.objects, &key, &modules);
        }
        saved::keep_newest(&self.dir, KEPT);
    }

    fn path(&self, key: &str) -> PathBuf {
        self.dir.join(format!("{}{key}.json", self.binary))
    }
}

/// A fetched package by the checksum `flick.lock` pins, which names its
/// directory in the package store, where it never changes; an official one,
/// which any of them may use, by the names and texts of the modules under its
/// source directory `dir`. The modules of another package may change one by
/// one.
fn identity(
    name: &str,
    dir: &Path,
    checksum: Option<&str>,
    read: &dyn Fn(&Path) -> io::Result<Vec<u8>>,
) -> Option<String> {
    if let Some(checksum) = checksum {
        return Some(checksum.to_owned());
    }
    if !is_official_package(name) {
        return None;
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
