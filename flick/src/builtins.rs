//! The interfaces of the built-in modules, saved in the user's cache
//! directory: checking them takes longer than any project, so each binary
//! checks them once for each `std` it is given, and later runs read what it
//! saved.

use std::num::NonZero;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::Instant;
use std::{env, fs};

use flick_core::build::{self, BuiltinModules, BuiltinPreflight, BuiltinStore};
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::iface::{IFACE_VERSION, Interface};
use flick_core::implicit_packages::IMPLICIT_PACKAGES;
use flick_core::types::{self, BuiltinRead};
use flick_core::world::PerWorld;

use crate::cache::verified;
use crate::fetch;
use crate::saved;
use crate::stdlib;
use crate::timings;
use crate::toolchain;
use flick_core::project::store;
use sha2::{Digest, Sha256};
use tracing::debug;

const PREFIX: &str = "builtins-";

/// The kinds of the saved files of the built-in modules, which a checksum
/// binds to their names: their interfaces and their preflight.
const INTERFACES_RECORD: &str = "builtin-interfaces-jsonl-v1";
const PREFLIGHT_RECORD: &str = "builtin-preflight-cbor-v1";

/// Their extensions.
const INTERFACES: &str = "jsonl";
const PREFLIGHT: &str = "preflight.cbor";
pub(super) const INDEXED_MODULES: &str = "ir.v2.cbor";

/// The size past which a saved file is no file of the built-in modules.
const SAVED_LIMIT: usize = 512 << 20;

/// Where a release keeps the saved files, under the directory of its packages.
pub(super) const SEED: &str = "builtins";

/// What the saved file at `path` holds, checked against `kind` and its name.
fn read_saved(path: &Path, kind: &str) -> Option<Vec<u8>> {
    let name = path.file_name()?.to_string_lossy();
    verified::read(path, kind, &name, SAVED_LIMIT)
}

/// Saves `bytes` at `path` with their checksum; a failure only means the
/// next run makes them again.
fn write_saved(path: &Path, kind: &str, bytes: Vec<u8>) {
    if let Some(name) = path.file_name() {
        let _ = verified::write(path, kind, &name.to_string_lossy(), bytes);
    }
}

/// The record of `kind` for this binary and these implicit packages: the one
/// an earlier run saved, or else the one the release brings.
fn stored(stages_by_class: bool, extension: &str, kind: &str) -> Option<Vec<u8>> {
    let saved = || {
        let (dir, _, name) = location(stages_by_class)?;
        read_saved(&dir.join(name).with_extension(extension), kind)
    };
    saved().or_else(|| {
        let name = seed_name(stages_by_class)?.with_extension(extension);
        (fetch::seed::dirs().iter()).find_map(|dir| read_saved(&dir.join(SEED).join(&name), kind))
    })
}

/// Writes the files a release brings for this binary to `dir`, for both ways
/// to check, so a first run reads the built-in modules instead of checking
/// them.
pub fn write_seed(dir: &Path) -> Result<(), String> {
    for stages_by_class in [false, true] {
        prepare_to_lower(stages_by_class).map_err(|problem| problem.message)?;
        let bundle = build::builtin_bundle_of(stages_by_class);
        build::builtin_preflight_of(stages_by_class);
        let name = seed_name(stages_by_class).ok_or("cannot read the executable of flick")?;
        for (extension, kind) in [
            (INTERFACES, INTERFACES_RECORD),
            (PREFLIGHT, PREFLIGHT_RECORD),
        ] {
            let name = name.with_extension(extension);
            let bytes = stored(stages_by_class, extension, kind)
                .ok_or_else(|| format!("`{}` was not saved to the cache", name.display()))?;
            let path = dir.join(&name);
            verified::write(&path, kind, &name.to_string_lossy(), bytes)
                .map_err(|e| format!("cannot write `{}`: {e}", path.display()))?;
        }
        bundle::write_indexed_seed(dir, stages_by_class, bundle)?;
    }
    let seed_root = if dir.file_name().is_some_and(|n| n == SEED) {
        dir.parent().unwrap_or(dir)
    } else {
        dir
    };
    let _ = runtime_archive::write_runtime_seed(seed_root)?;
    Ok(())
}

mod bundle;
mod bundle_index;
mod bundle_write;
pub(crate) mod runtime_archive;

/// Warms only the compact indexed stdlib IR header without decoding module bodies.
#[cfg(feature = "wasm-backends")]
pub(crate) fn warm_index(stages_by_class: bool) {
    bundle::warm_index(stages_by_class);
}

/// Installs the saved interfaces, or checks the built-in modules and saves
/// them. A failure to read or save only means they are checked again; an
/// implicit package whose `[package] flick` range excludes this compiler is
/// `FLICK-P033`, one that declares its roles for another version of them is
/// `FLICK-P068`, and one that does not check with this compiler, or whose
/// roles do not fit it, is `FLICK-P043`.
pub fn prepare() -> Result<(), Diagnostic> {
    prepare_in(false)
}

/// Check the language server's fallback packages at startup. A verified
/// cache record belongs to this binary and these exact package sources.
/// Wait for a document to select this world before keeping its interfaces
/// for the lifetime of the server. A cold or damaged cache still needs a
/// full check here so an incompatible std fails before initialization: in
/// another process, since the memory it takes would stay with the server.
/// When that saves nothing, this one checks and says why.
pub fn validate_fallback() -> Result<(), Diagnostic> {
    roles_fit()?;
    let saved = || stored(false, INTERFACES, INTERFACES_RECORD).is_some();
    if saved() || (prepare_apart() && saved()) {
        return Ok(());
    }
    prepare()
}

/// The hidden command that only prepares the built-in modules.
pub const PREPARE_COMMAND: &str = "prepare-builtins";

/// Checks and saves the interfaces in a process of its own, which talks to
/// nobody; false when it failed.
fn prepare_apart() -> bool {
    env::current_exe().is_ok_and(|flick| {
        Command::new(flick)
            .arg(PREPARE_COMMAND)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .is_ok_and(|status| status.success())
    })
}

/// [`prepare`], for checks with `stages_by_class` or without, each with a file
/// of its own. Once a process for each: a watching command, the passes of
/// `--fix` and a build inside `run` ask again.
pub fn prepare_in(stages_by_class: bool) -> Result<(), Diagnostic> {
    prepare_with(stages_by_class, false)
}

/// [`prepare_in`] for a command that goes on to read the IR of the built-in
/// modules: when they are not saved, the check that lowers them is the only
/// full one.
pub fn prepare_to_lower(stages_by_class: bool) -> Result<(), Diagnostic> {
    prepare_with(stages_by_class, true)
}

fn prepare_with(stages_by_class: bool, lower: bool) -> Result<(), Diagnostic> {
    static PREPARED: [PerWorld<Result<(), Diagnostic>>; 2] = [PerWorld::new(), PerWorld::new()];
    PREPARED[usize::from(stages_by_class)]
        .get_or_init(|| roles_fit().and_then(|()| read_or_check(stages_by_class, lower)))
        .clone()
}

/// Whether the implicit packages fit this compiler: their `[package] flick`
/// requirement accepts its version, their roles version is its own, and the
/// role table they make has no problem. Checked before anything else reads the
/// role table.
fn roles_fit() -> Result<(), Diagnostic> {
    if let Some((package, requirement)) = types::flick_version_mismatch(toolchain::COMPILER) {
        let message = format!(
            "official package `{package}` needs flick {requirement}, and this is flick {}",
            toolchain::COMPILER
        );
        return Err(
            Diagnostic::new(codes::P033, Severity::Error, message).with_fix(|| {
                (
                    "use a release of the package that supports this compiler, or upgrade flick",
                    Vec::new(),
                )
            }),
        );
    }
    if let Some((package, declared)) = types::roles_mismatch() {
        let declared = declared.map_or_else(
            || "names no version of its roles".to_owned(),
            |version| format!("declares its roles for version {version}"),
        );
        let from =
            stdlib::std_dir().map_or_else(String::new, |d| format!(" beside `{}`", d.display()));
        let message = format!(
            "the official package `{package}`{from} {declared}, and flick {} reads version {} of them",
            toolchain::COMPILER,
            types::lang::ROLES_ABI
        );
        return Err(Diagnostic::new(codes::P068, Severity::Error, message).with_fix(|| {
            (
                "use the release of the package made for this compiler, or the packages of its checkout",
                Vec::new(),
            )
        }));
    }
    match types::lang::problems().first() {
        Some(problem) => Err(unfit(problem)),
        None => Ok(()),
    }
}

fn read_or_check(stages_by_class: bool, lower: bool) -> Result<(), Diagnostic> {
    let started = Instant::now();
    if let Some(modules) = stored(stages_by_class, INTERFACES, INTERFACES_RECORD)
        .and_then(|bytes| saved(&bytes))
        .filter(|modules| modules.len() == types::builtin_sources().len())
    {
        timings::phase(
            "built-in interfaces read from their cache",
            started.elapsed(),
        );
        types::install_builtins_read(stages_by_class, modules);
        if lower {
            // without an earlier file, a build lowers those it asks for
            let _ = bundle::again(stages_by_class);
        }
        return Ok(());
    }
    let kept = earlier(stages_by_class, INTERFACES)
        .and_then(|path| read_saved(&path, INTERFACES_RECORD))
        .and_then(|bytes| saved(&bytes));
    let stale = types::take_builtins(stages_by_class, kept.unwrap_or_default());
    debug!(
        counter = "built-in modules checked",
        count = stale.len() as u64
    );
    let checked = match lower {
        true => bundle::lower(stages_by_class),
        false => types::check_builtins_at(stages_by_class, &stale),
    };
    checked.map_err(|p| unfit(&p))?;
    timings::phase("built-in modules checked", started.elapsed());
    save_interfaces(stages_by_class);
    Ok(())
}

/// A failure to save only means the next run checks them again.
fn save_interfaces(stages_by_class: bool) -> Option<()> {
    let (dir, binary, name) = location(stages_by_class)?;
    let reads = types::builtin_reads(stages_by_class)?;
    let mut json = Vec::new();
    for module in reads.iter().zip(types::builtins_of(stages_by_class)) {
        serde_json::to_writer(&mut json, &module).ok()?;
        json.push(b'\n');
    }
    // other binaries' files are stale once this one runs; its files for
    // other implicit packages serve other projects
    saved::evict_others(&dir, PREFIX, &binary);
    write_saved(&dir.join(name), INTERFACES_RECORD, json);
    Some(())
}

/// The file with `extension` that this binary wrote last for other implicit
/// packages, in the same mode.
fn earlier(stages_by_class: bool, extension: &str) -> Option<PathBuf> {
    let (dir, binary, own) = location(stages_by_class)?;
    let own = Path::new(&own).with_extension(extension);
    let mode = format!("{}.{extension}", mode(stages_by_class));
    let entries = fs::read_dir(dir).ok()?;
    (entries.flatten())
        .filter(|entry| {
            let name = entry.file_name();
            let text = name.to_string_lossy();
            Path::new(&name) != own
                && text.starts_with(&binary)
                && text.ends_with(&mode)
                && (stages_by_class || !text.ends_with(&format!("{BY_CLASS}.{extension}")))
        })
        .filter_map(|entry| Some((entry.metadata().ok()?.modified().ok()?, entry.path())))
        .max()
        .map(|(_, path)| path)
}

/// How many threads read the saved interfaces at most.
const READERS: usize = 8;

/// The modules of a saved file, one JSON document a line: what the check of
/// each read, and its interface; nothing when a line does not read. Reading
/// them is most of what a small check takes, so several threads share the
/// lines, which a string of JSON never breaks.
fn saved(bytes: &[u8]) -> Option<Vec<(BuiltinRead, Interface)>> {
    let lines: Vec<&[u8]> = bytes
        .split(|byte| *byte == b'\n')
        .filter(|line| !line.is_empty())
        .collect();
    let available = thread::available_parallelism().map_or(1, NonZero::get);
    let readers = available.min(READERS).min(lines.len()).max(1);
    let lines = &lines;
    // every `readers`-th line each: the big modules stand together
    let read = move |first: usize| {
        (lines.iter().skip(first).step_by(readers))
            .map(|line| {
                let (read, mut interface) =
                    serde_json::from_slice::<(BuiltinRead, Interface)>(line).ok()?;
                // a process keeps them for good, and reading grows by doubling
                interface.exports.shrink_to_fit();
                Some((read, interface))
            })
            .collect::<Option<Vec<_>>>()
    };
    thread::scope(|scope| {
        let parts: Vec<_> = (0..readers)
            .map(|first| {
                let reader = thread::Builder::new().spawn_scoped(scope, move || read(first));
                reader.map_err(|_| first)
            })
            .collect();
        let mut parts = parts
            .into_iter()
            .map(|part| {
                let read = match part {
                    Ok(reader) => reader.join().ok()?,
                    // a thread the system refuses is work this one does
                    Err(first) => read(first),
                };
                Some(read?.into_iter())
            })
            .collect::<Option<Vec<_>>>()?;
        (0..lines.len())
            .map(|line| parts[line % readers].next())
            .collect()
    })
}

/// Keeps the lowered built-in modules beside their interfaces, as a program
/// in the IR's CBOR: only the first build of a compiler with a `std` checks
/// and lowers them, and a command that builds nothing reads none of it.
pub fn keep_modules() {
    build::keep_builtin_modules(BuiltinStore {
        load: bundle::load_all_indexed,
        save: save_modules,
        load_one: Some(bundle::load_one_module),
        load_edges: Some(bundle::load_edges),
        load_preflight: saved_preflight,
        save_preflight,
    });
}

/// What environment preflight reads of the lowered built-in modules, beside
/// them: an editor reads this instead of the whole bundle.
fn preflight_path(stages_by_class: bool) -> Option<PathBuf> {
    let (dir, _, name) = location(stages_by_class)?;
    Some(dir.join(name).with_extension(PREFLIGHT))
}

fn saved_preflight(stages_by_class: bool) -> Option<BuiltinPreflight> {
    let bytes = stored(stages_by_class, PREFLIGHT, PREFLIGHT_RECORD)?;
    flick_ir::from_cbor(&bytes).ok()
}

/// A failure to save only means the next preflight reads the bundle again.
fn save_preflight(stages_by_class: bool, preflight: &BuiltinPreflight) {
    let Some(path) = preflight_path(stages_by_class) else {
        return;
    };
    let mut bytes = Vec::new();
    if ciborium::into_writer(preflight, &mut bytes).is_ok() {
        write_saved(&path, PREFLIGHT_RECORD, bytes);
    }
}

/// A failure to save only means the next build lowers them again.
fn save_modules(stages_by_class: bool, bundle: &BuiltinModules) {
    bundle::save_indexed_bundle(stages_by_class, bundle);
}

/// What `problem`, the first error of an implicit module, means for the run.
fn unfit(problem: &str) -> Diagnostic {
    let from = stdlib::std_dir().map_or_else(String::new, |d| format!(" at `{}`", d.display()));
    let message = format!(
        "the `std`{from} does not fit flick {}: {problem}",
        toolchain::COMPILER
    );
    Diagnostic::new(codes::P043, Severity::Error, message)
}

/// The cache directory, the prefix of this binary's files and the file
/// name for its implicit packages: the interfaces depend on the checker as
/// much as on the sources, so the name follows the executable, not only the
/// version, and the hash of the sources of those packages, which a project picks.
pub(super) fn location(stages_by_class: bool) -> Option<(PathBuf, String, String)> {
    let dir = store::cache_dir()?;
    let binary = format!("{PREFIX}{}-", toolchain::fingerprint()?);
    let name = format!("{binary}{}", packages_name(stages_by_class));
    Some((dir, binary, name))
}

/// The name of the interfaces a release brings for this binary.
pub(super) fn seed_name(stages_by_class: bool) -> Option<PathBuf> {
    let release = toolchain::release()?;
    let packages = packages_name(stages_by_class);
    Some(PathBuf::from(format!("{PREFIX}{release}-{packages}")))
}

const BY_CLASS: &str = "-by-class";

fn mode(stages_by_class: bool) -> &'static str {
    if stages_by_class { BY_CLASS } else { "" }
}

/// The part of a file name that says which implicit packages it is of.
fn packages_name(stages_by_class: bool) -> String {
    let mode = mode(stages_by_class);
    format!(
        "v{IFACE_VERSION}-{}{mode}.{INTERFACES}",
        &implicit_hash()[..16]
    )
}

/// The go binding tables of the run's packages, each a resource of its
/// package named `go/bindings/<package>/<file>`: a build and a REPL session
/// hand them to the go backend alike.
pub fn go_binding_tables() -> impl Iterator<Item = (String, &'static str)> {
    (types::implicit_go_bindings())
        .map(|(package, file, text)| (format!("go/bindings/{package}/{file}"), text))
}

/// The hash of the names and texts of the built-in modules of every implicit
/// package, of the tables that bind them on go, each with its package, of
/// what their manifests require and of which packages are trusted: the
/// providers and the role table of the run, what a cache of anything checked
/// or emitted against them keys on.
pub fn implicit_hash() -> &'static str {
    static HASH: PerWorld<String> = PerWorld::new();
    HASH.get_or_init(|| {
        let mut hasher = Sha256::new();
        for (name, text) in types::builtin_sources() {
            hasher.update(
                types::implicit_package_of(name)
                    .unwrap_or("core")
                    .as_bytes(),
            );
            hasher.update([0]);
            hasher.update(name.as_bytes());
            hasher.update([0]);
            hasher.update(text.as_bytes());
            hasher.update([0]);
        }
        for (package, file, text) in types::implicit_go_bindings() {
            for part in [package, file, text] {
                hasher.update(part.as_bytes());
                hasher.update([0]);
            }
        }
        for (package, target, name, version) in types::implicit_target_dependencies() {
            for part in [package, target, name, version] {
                hasher.update(part.as_bytes());
                hasher.update([0]);
            }
        }
        // the providers of the run: an untrusted official package loads as an
        // ordinary one, and its roles are no longer the compiler's
        for name in IMPLICIT_PACKAGES {
            hasher.update([u8::from(types::is_untrusted_package(name))]);
        }
        // what the package check reads of them
        for package in IMPLICIT_PACKAGES {
            let Some((abi, when)) = types::implicit_package_abi(package) else {
                continue;
            };
            for part in abi.iter().flat_map(|(abi, req)| [abi, req]) {
                hasher.update(part.as_bytes());
                hasher.update([0]);
            }
            hasher.update(when.unwrap_or_default().as_bytes());
            hasher.update([0]);
        }
        fetch::hex(&hasher.finalize())
    })
}
