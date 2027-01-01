//! The build cache in `.flick/cache/`: a build's artifacts by a key over
//! everything that decides them (sources, effective configuration, profile
//! and emit settings, compiler and runtime versions, the lockfile and the
//! interfaces and sources of dependencies), and the manifest of what each
//! build wrote, which `flick clean` follows.

use crate::{fetch, package_cache};
use std::collections::HashSet;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::{env, fs, io};

use flick_core::iface::IFACE_VERSION;
use flick_core::parallel::parallel;
use flick_core::plugin::reach::{SNAPSHOTS, hash};
use flick_core::project::cache::{self, Key, Manifest};
use flick_core::project::lock::{LOCK_FILE, Lock};
use flick_core::project::{self, Project, config, store};
use flick_core::source::{FileId, SourceMap};

use crate::artifact::{self, Artifact};
#[cfg(feature = "wasm-backends")]
use crate::backends;
use crate::backends::options::{ResolvedOptions, resolve_target};
use crate::builtins;
use crate::commands::inputs::{declared_name, sibling_root};
use crate::publish;
use crate::saved;
use crate::toolchain;

mod builds;
mod cleanup;
#[cfg(feature = "wasm-backends")]
pub(crate) mod go_templates;
#[cfg(any(feature = "vm", feature = "wasm-backends"))]
pub(crate) mod packs;
mod said;
mod signed;
#[cfg(feature = "wasm-backends")]
pub(crate) mod step_cache;
pub(crate) mod trivia;
pub(crate) mod verified;
pub use cleanup::{remove_recorded, validate_record};

pub use said::Said;
pub use signed::{Signed, missed, path as inputs_path};

/// Files under `dir`, recursively, in a stable order.
pub fn files_under(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<(OsString, bool)> = (entries.flatten())
        .map(|entry| {
            // only a link has to be followed to know
            let is_dir = match entry.file_type() {
                Ok(kind) if !kind.is_symlink() => kind.is_dir(),
                _ => entry.path().is_dir(),
            };
            (entry.file_name(), is_dir)
        })
        .collect();
    entries.sort();
    for (name, is_dir) in entries {
        let entry = dir.join(name);
        if is_dir {
            files_under(&entry, out);
        } else {
            out.push(entry);
        }
    }
}

/// The key of a build of `project` with `settings`, a description of the
/// command-line settings that change its output.
pub fn key(
    project: &Project,
    roots: &[PathBuf],
    settings: &str,
    target_override: Option<&str>,
    backend_options: &ResolvedOptions,
) -> Signed {
    key_from(
        project,
        roots,
        settings,
        target_override,
        backend_options,
        |path| fs::read(path),
    )
}

/// Compute the build key from the same file view as the compiler.
pub fn key_from(
    project: &Project,
    roots: &[PathBuf],
    settings: &str,
    target_override: Option<&str>,
    backend_options: &ResolvedOptions,
    read: impl Fn(&Path) -> io::Result<Vec<u8>> + Sync,
) -> Signed {
    let mut key = Key::default();
    key.add("settings", settings);
    let selected = selected(roots);
    for path in &selected {
        key.add("selected-root", path.to_string_lossy().as_bytes());
    }
    key.add("config", format!("{:?}", project.config));
    if let Some(scope) = package_cache::trust_scope() {
        key.add("checked package trust", scope.as_bytes());
    }
    key.add("compiler", toolchain::COMPILER);
    key.add("iface-version", IFACE_VERSION.to_le_bytes());
    key.add("implicit packages", builtins::implicit_hash());
    key.add(
        "compiler-binary",
        toolchain::fingerprint().unwrap_or_default(),
    );
    // a variable a plugin may read
    for name in project.config.plugins.values().flat_map(|g| &g.env) {
        let value = env::var(name).ok();
        key.add(
            format!("env {name}"),
            hash(value.as_deref().map(str::as_bytes)),
        );
    }
    let inputs = input_files_for(project, &selected, target_override, Some(backend_options));
    let lock = project::normalize(&project.root.join(LOCK_FILE));
    let all: Vec<usize> = (0..inputs.files.len()).collect();
    let texts = parallel(&all, |i| read(&inputs.files[i]));
    for (path, text) in inputs.files.iter().zip(texts) {
        match text {
            Ok(bytes) => {
                if *path == lock
                    && !inputs.raw_lock
                    && let Some(projection) = selected_lock(&bytes, project, target_override)
                {
                    key.add("selected package lock", projection);
                } else {
                    key.add(format!("input {}", path.display()), bytes);
                }
            }
            Err(error) => key.add(
                format!("unavailable {}", path.display()),
                error.kind().to_string(),
            ),
        }
    }
    Signed::new(key, settings, inputs.files)
}

/// Whether a build with `settings` would still read the files that `key` is of.
/// Their bytes are not looked at.
pub fn same_files(
    key: &Signed,
    project: &Project,
    roots: &[PathBuf],
    (settings, target_override): (&str, Option<&str>),
    backend_options: &ResolvedOptions,
) -> bool {
    let files = || {
        input_files_for(
            project,
            &selected(roots),
            target_override,
            Some(backend_options),
        )
    };
    key.is_of(settings, || files().files)
}

fn selected(roots: &[PathBuf]) -> Vec<PathBuf> {
    let mut selected: Vec<PathBuf> = roots.iter().map(|p| project::normalize(p)).collect();
    selected.sort();
    selected.dedup();
    selected
}

/// Keep package, plugin and template entries in their original lookup order.
/// Any backend or plugin observing the lockfile itself still keys its exact bytes.
fn selected_lock(bytes: &[u8], project: &Project, target_override: Option<&str>) -> Option<String> {
    let (choice, _) = resolve_target(target_override, Some(project)).ok()?;
    let mut lock = Lock::parse(str::from_utf8(bytes).ok()?, FileId::default()).ok()?;
    lock.backends.retain(|entry| entry.id == choice.id());
    Some(format!("{lock:?}"))
}

/// Whether each input the compiler read still has the bytes it compiled.
/// The key is computed from the disk after the build, so a file saved
/// meanwhile would file the artifacts under sources they were not built
/// from; such a build is not cached. Display paths are relative to `cwd`.
pub fn read_unchanged(
    project: &Project,
    roots: &[PathBuf],
    cwd: &Path,
    sources: &SourceMap,
    target_override: Option<&str>,
) -> bool {
    let inputs: HashSet<PathBuf> = input_files_for_target(project, roots, target_override)
        .into_iter()
        .collect();
    sources.files().all(|file| {
        let path = project::normalize(&cwd.join(&file.path));
        !inputs.contains(&path) || fs::read(&path).is_ok_and(|bytes| bytes == file.text.as_bytes())
    })
}

/// Files that affect a build, including absent manifests whose creation matters.
#[cfg_attr(not(test), allow(dead_code))]
pub fn input_files(project: &Project, roots: &[PathBuf]) -> Vec<PathBuf> {
    input_files_for(project, roots, None, None).files
}

/// Like [`input_files`], honoring an explicit `--target` override when present.
pub fn input_files_for_target(
    project: &Project,
    roots: &[PathBuf],
    target_override: Option<&str>,
) -> Vec<PathBuf> {
    input_files_for(project, roots, target_override, None).files
}

struct InputFiles {
    files: Vec<PathBuf>,
    raw_lock: bool,
}

fn input_files_for(
    project: &Project,
    roots: &[PathBuf],
    target_override: Option<&str>,
    backend_options: Option<&ResolvedOptions>,
) -> InputFiles {
    #[cfg(feature = "wasm-backends")]
    let foreign_suffixes = backends::foreign_suffixes_for(project, target_override);
    #[cfg(not(feature = "wasm-backends"))]
    let foreign_suffixes: Vec<String> = Vec::new();
    let mut files = Vec::new();
    for root in [project.source_root(), project.test_root()] {
        files_under(&root, &mut files);
    }
    // a test companion is an input only of a run that selects it, as `flick test` does
    files.retain(|path| !project::is_companion(path));
    files.extend(roots.iter().cloned());
    // a module outside the project's roots imports its siblings, which the loader finds
    let project_roots = [project.source_root(), project.test_root()];
    for root in roots
        .iter()
        .filter(|r| !project_roots.iter().any(|p| r.starts_with(p)))
    {
        if let Some(name) = fs::read_to_string(root)
            .ok()
            .as_deref()
            .and_then(declared_name)
        {
            files_under(&sibling_root(root, &name), &mut files);
        }
    }
    // the files of other languages the plugins of the libraries load are modules too
    let (mut libraries, mut loaded) = (Vec::new(), Vec::new());
    library_files(
        &project.root,
        &project.config.dependencies,
        &foreign_suffixes,
        &mut libraries,
        &mut loaded,
    );
    files.retain(|p| {
        let name = p.to_string_lossy();
        foreign_suffixes.iter().any(|s| name.ends_with(s))
            || p.extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e == "fl" || loaded.iter().any(|l| l == e))
    });
    files.push(project.root.join(project::CONFIG_FILE));
    if let Some(backend) = &project.config.build.backend {
        files.push(project.root.join(&backend.component));
    }
    files.extend(project.workspace.clone());
    #[cfg(feature = "wasm-backends")]
    {
        let wire = backend_options.map_or_else(
            || backends::options::project_wire_options(project, target_override),
            ResolvedOptions::to_wire,
        );
        files.extend(backends::package_inputs(project, target_override, &wire));
        files.extend(backends::path_option_files(
            project,
            target_override,
            backend_options,
        ));
    }
    #[cfg(not(feature = "wasm-backends"))]
    let _ = (target_override, backend_options);
    files.extend(libraries);
    // what plugins read: the files the project grants them, and snapshots
    files_under(&project.root.join(SNAPSHOTS), &mut files);
    let granted = project.config.plugins.values().flat_map(|g| &g.fs_read);
    for path in granted.map(|p| project.root.join(p)) {
        if path.is_dir() {
            files_under(&path, &mut files);
        } else {
            files.push(path);
        }
    }
    for path in &mut files {
        *path = project::normalize(path);
    }
    let lock = project::normalize(&project.root.join(LOCK_FILE));
    let raw_lock = files.contains(&lock);
    if let Some(storage) = store::store_dir()
        && let Ok(pins) = fetch::lock_of(&project.root)
    {
        files.extend(
            pins.plugins
                .iter()
                .filter_map(|pin| store::plugin_component(&storage, &pin.checksum)),
        );
    }
    files.push(lock);
    files.sort();
    files.dedup();
    InputFiles { files, raw_lock }
}

/// The configuration and modules of the libraries `dependencies` of the
/// manifest in `dir` name by path, and of theirs, and into `loaded` the
/// extensions of the files their plugins load; a fetched library never
/// changes but with `flick.lock`.
// shortcut: a fetched library's `load` is not read, so a file it loads changes
// no build until `flick.lock` does; read fetched manifests when one loads files
fn library_files(
    dir: &Path,
    dependencies: &[config::Dependency],
    foreign_suffixes: &[String],
    out: &mut Vec<PathBuf>,
    loaded: &mut Vec<String>,
) {
    for dependency in dependencies {
        let Some(path) = dependency.path() else {
            continue;
        };
        let at = project::normalize(&dir.join(path));
        let file = at.join(project::CONFIG_FILE);
        if out.contains(&file) {
            continue;
        }
        out.push(file.clone());
        let Ok(text) = fs::read_to_string(&file) else {
            continue;
        };
        let mut sources = SourceMap::default();
        let id = sources.add(file.display().to_string(), text.clone());
        let Ok(library) = config::parse(&text, id) else {
            continue;
        };
        // a plugin's component expands blocks, so a new build of it is an input
        let component = library.package.as_ref().and_then(|p| p.plugin.as_ref());
        out.extend(component.map(|c| at.join(c)));
        // an image carries the plugin of the VM
        if let Some(dir) = (library.package.as_ref()).and_then(|p| p.vm_plugin.as_ref()) {
            out.extend(["component.wasm", "vm-plugin.json"].map(|file| at.join(dir).join(file)));
        }
        loaded.extend(library.package.iter().flat_map(|p| p.load.iter().cloned()));
        // the foreign files a build ships or compiles are inputs as its modules are
        let mut modules = Vec::new();
        files_under(&at.join(&library.source_dir), &mut modules);
        out.extend(modules.into_iter().filter(|p| {
            let name = p.to_string_lossy();
            foreign_suffixes.iter().any(|s| name.ends_with(s))
                || p.extension().is_some_and(|e| e == "fl")
        }));
        library_files(&at, &library.dependencies, foreign_suffixes, out, loaded);
    }
}

fn entry_path(root: &Path, key: &str) -> PathBuf {
    root.join(cache::DIR)
        .join("cache")
        .join(format!("{key}.entry"))
}

pub(crate) const TRIVIA_DIR: &str = "trivia-cache";

fn trivia_entry_path(root: &Path, key: &str) -> PathBuf {
    root.join(cache::DIR)
        .join(TRIVIA_DIR)
        .join(format!("{key}.entry"))
}

/// What a build wrote and the warnings it gave.
pub type Built = (Vec<Artifact>, Said);

/// The build cached under `key`.
pub fn load(root: &Path, key: &str) -> Option<Built> {
    builds::read(&entry_path(root, key), key)
}

/// Whether an exact cache file exists for `key` (even if damaged), so callers
/// do not mask a corrupted exact entry with a trivia-invariant fallback.
pub(crate) fn entry_exists(root: &Path, key: &str) -> bool {
    entry_path(root, key).exists()
}

/// The build cached under a trivia-invariant fallback key (`#2550`).
pub(crate) fn load_trivia(root: &Path, key: &str) -> Option<Built> {
    builds::read(&trivia_entry_path(root, key), key)
}

/// How many files of builds a project keeps: each state of its inputs
/// leaves a whole copy of what it built.
const KEPT: usize = 16;

/// Caches `built` under `key` when the build read the inputs the key is of: `before` is the key from before it ran, and `read` the roots, the
/// working directory and the sources it compiled. Says whether it did.
pub fn store_built(
    project: &Project,
    read: (&[PathBuf], &Path, &SourceMap),
    target_override: Option<&str>,
    before: &Signed,
    key: &Signed,
    built: (&[Artifact], &Said),
) -> bool {
    let (roots, cwd, sources) = read;
    let current = before == key && read_unchanged(project, roots, cwd, sources, target_override);
    if current {
        store(&project.root, key, built);
    }
    current
}

fn store_at(
    root: &Path,
    path: &Path,
    key: &Signed,
    built: (&[Artifact], &Said),
    record_signed: bool,
) {
    if artifact::validate(built.0).is_err() {
        return;
    }
    if builds::write(path, key, built).is_some() {
        if record_signed {
            signed::save(root, key);
        }
        if let Some(dir) = path.parent() {
            saved::keep_newest(dir, KEPT);
        }
    }
}

/// Caches `built` under `key`; a cache that cannot be written is only
/// slower.
pub fn store(root: &Path, key: &Signed, built: (&[Artifact], &Said)) {
    let path = entry_path(root, key);
    store_at(root, &path, key, built, true);
}

/// Caches `built` under a trivia-invariant fallback key in `.flick/trivia-cache/`
/// so `.flick/cache/` keeps exact 1:1 entries per exact build key (`#2550`).
/// A comment moves the places of warnings, so a build that gave any has none.
pub(crate) fn store_trivia(root: &Path, key: &Signed, built: (&[Artifact], &Said)) {
    if built.1.is_empty() {
        let path = trivia_entry_path(root, key);
        store_at(root, &path, key, built, false);
    }
}

/// Whether all cached files still have the bytes we published.
pub fn artifacts_current(out_dir: &Path, artifacts: &[Artifact]) -> bool {
    let all: Vec<usize> = (0..artifacts.len()).collect();
    artifact::validate_destination(out_dir, artifacts).is_ok()
        && parallel(&all, |i| {
            artifacts[i].current(&out_dir.join(&artifacts[i].path))
        })
        .into_iter()
        .all(|current| current)
}

/// The obsolete build-owned files of `out_dir`, and the project manifest
/// that records `files` as its outputs: what a publication removes and writes.
pub fn recorded(
    root: &Path,
    out_dir: &Path,
    files: Vec<String>,
) -> io::Result<(Vec<String>, PathBuf, Vec<u8>)> {
    let resolved = artifact::resolve_root(root, &project::normalize(out_dir));
    let trusted = artifact::resolve_root(root, root);
    let (root, out_dir) = (trusted.as_path(), resolved.as_path());
    let stale = validate_record(root, out_dir, &files)?;
    let mut manifest = manifest(root);
    let dir = out_dir.strip_prefix(root).unwrap_or(out_dir);
    manifest.record(&dir.to_string_lossy(), files);
    let json = serde_json::to_string_pretty(&manifest).map_err(io::Error::other)?;
    Ok((stale, root.join(cache::MANIFEST), json.into_bytes()))
}

/// Removes obsolete build-owned files and records a successful publication.
pub fn record(root: &Path, out_dir: &Path, files: Vec<String>) -> io::Result<()> {
    record_if(root, out_dir, files, &|| Ok(()))
}

pub fn record_if(
    root: &Path,
    out_dir: &Path,
    files: Vec<String>,
    current: &dyn Fn() -> io::Result<()>,
) -> io::Result<()> {
    let (stale, path, manifest) = recorded(root, out_dir, files)?;
    publish::commit_if(out_dir, &[], &stale, Some((path, manifest)), current)
}

/// Removes the directories of `path` up to `top` that are left empty.
pub fn remove_empty_parents(path: &Path, top: &Path) {
    let mut dir = path.parent();
    while let Some(d) = dir {
        if d == top || fs::remove_dir(d).is_err() {
            break;
        }
        dir = d.parent();
    }
}

/// The manifest of the project.
pub fn manifest(root: &Path) -> Manifest {
    fs::read_to_string(root.join(cache::MANIFEST))
        .ok()
        .and_then(|t| serde_json::from_str(&t).ok())
        .unwrap_or_default()
}

pub fn outputs_current(root: &Path, out_dir: &Path, files: &[String]) -> bool {
    let resolved = artifact::resolve_root(root, out_dir);
    let trusted = artifact::resolve_root(root, root);
    let (root, out_dir) = (trusted.as_path(), resolved.as_path());
    let dir = out_dir
        .strip_prefix(root)
        .unwrap_or(out_dir)
        .to_string_lossy();
    manifest(root)
        .outputs
        .iter()
        .any(|(output, recorded)| output == &dir && recorded == files)
}

#[cfg(test)]
mod tests;
