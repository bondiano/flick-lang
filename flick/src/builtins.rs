//! The interfaces of the built-in modules, saved in the user's cache
//! directory: checking them takes longer than any project, so each binary
//! checks them once for each `std` it is given, and later runs read what it
//! saved.

use std::num::NonZero;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Instant;
use std::{fs, thread};

use flick_core::build::{self, BuiltinModules, BuiltinPreflight, BuiltinSource, BuiltinStore};
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::iface::{IFACE_VERSION, Interface};
use flick_core::implicit_packages::IMPLICIT_PACKAGES;
use flick_core::ir;
use flick_core::types;
use flick_core::world::PerWorld;
use flick_ir::{FileMap, ModuleView, Program, ProgramView};
use serde::{Deserialize, Serialize};
use serde_bytes::{ByteBuf, Bytes};

use crate::fetch;
use crate::saved;
use crate::stdlib;
use crate::timings;
use crate::toolchain;
use flick_core::project::store;
use sha2::{Digest, Sha256};

const PREFIX: &str = "builtins-";

#[cfg(test)]
mod tests;

/// Installs the saved interfaces, or checks the built-in modules and saves
/// them. A failure to read or save only means they are checked again; an
/// implicit package whose `[package] flick` range excludes this compiler is
/// `FLICK-P033`, one that declares its roles for another version of them is
/// `FLICK-P068`, and one that does not check with this compiler, or whose
/// roles do not fit it, is `FLICK-P043`.
pub fn prepare() -> Result<(), Diagnostic> {
    prepare_in(false)
}

/// [`prepare`], for checks with `stages_by_class` or without, each with a file
/// of its own. Once a process for each: a watching command, the passes of
/// `--fix` and a build inside `run` ask again.
pub fn prepare_in(stages_by_class: bool) -> Result<(), Diagnostic> {
    static PREPARED: [PerWorld<Result<(), Diagnostic>>; 2] = [PerWorld::new(), PerWorld::new()];
    PREPARED[usize::from(stages_by_class)]
        .get_or_init(|| roles_fit().and_then(|()| read_or_check(stages_by_class)))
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

fn read_or_check(stages_by_class: bool) -> Result<(), Diagnostic> {
    let Some((dir, binary, name)) = location(stages_by_class) else {
        return types::try_builtins(stages_by_class)
            .map(drop)
            .map_err(|p| unfit(&p));
    };
    let path = dir.join(&name);
    let started = Instant::now();
    if let Some(interfaces) = fs::read(&path).ok().and_then(|bytes| saved(&bytes)) {
        timings::phase(
            "built-in interfaces read from their cache",
            started.elapsed(),
        );
        types::install_builtins(stages_by_class, interfaces);
        return Ok(());
    }
    let checked = types::try_builtins(stages_by_class).map_err(|p| unfit(&p))?;
    timings::phase("built-in modules checked", started.elapsed());
    let mut json = Vec::new();
    for interface in checked {
        if serde_json::to_writer(&mut json, interface).is_err() {
            return Ok(());
        }
        json.push(b'\n');
    }
    // other binaries' files are stale once this one runs; its files for
    // other implicit packages serve other projects
    saved::evict_others(&dir, PREFIX, &binary);
    let _ = saved::write(&path, &json);
    Ok(())
}

/// How many threads read the saved interfaces at most.
const READERS: usize = 8;

/// The interfaces of a saved file, one JSON document a line: all of them,
/// or nothing when a line does not read or the file holds another number of
/// them than there are built-in modules, as one cut short does. Reading
/// them is most of what a small check takes, so several threads share the
/// lines, which a string of JSON never breaks.
fn saved(bytes: &[u8]) -> Option<Vec<Interface>> {
    let lines: Vec<&[u8]> = bytes
        .split(|byte| *byte == b'\n')
        .filter(|line| !line.is_empty())
        .collect();
    if lines.len() != types::builtin_sources().len() {
        return None;
    }
    let available = thread::available_parallelism().map_or(1, NonZero::get);
    let readers = available.min(READERS).min(lines.len()).max(1);
    let lines = &lines;
    // every `readers`-th line each: the big modules stand together
    let read = move |first: usize| {
        (lines.iter().skip(first).step_by(readers))
            .map(|line| serde_json::from_slice::<Interface>(line).ok())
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
        load: saved_modules,
        save: save_modules,
        load_preflight: saved_preflight,
        save_preflight,
    });
}

/// What environment preflight reads of the lowered built-in modules, beside
/// them: an editor reads this instead of the whole bundle.
fn preflight_path(stages_by_class: bool) -> Option<PathBuf> {
    let (dir, _, name) = location(stages_by_class)?;
    Some(dir.join(name).with_extension("preflight.cbor"))
}

fn saved_preflight(stages_by_class: bool) -> Option<BuiltinPreflight> {
    let bytes = fs::read(preflight_path(stages_by_class)?).ok()?;
    flick_ir::from_cbor(&bytes).ok()
}

/// A failure to save only means the next preflight reads the bundle again.
fn save_preflight(stages_by_class: bool, preflight: &BuiltinPreflight) {
    let Some(path) = preflight_path(stages_by_class) else {
        return;
    };
    let mut bytes = Vec::new();
    if ciborium::into_writer(preflight, &mut bytes).is_ok() {
        let _ = saved::write(&path, &bytes);
    }
}

fn modules_path(stages_by_class: bool) -> Option<PathBuf> {
    let (dir, _, name) = location(stages_by_class)?;
    Some(dir.join(name).with_extension("ir.cbor"))
}

fn saved_modules(stages_by_class: bool) -> Option<BuiltinModules> {
    let started = Instant::now();
    let bytes = fs::read(modules_path(stages_by_class)?).ok()?;
    // a file of another version of the IR is lowered again and replaced
    let bundle = decode_modules(&bytes)?;
    timings::phase("built-in modules read from their cache", started.elapsed());
    Some(bundle)
}

#[derive(Serialize)]
struct CachedArchiveOut<'a> {
    ir_version: &'a str,
    compiler: &'a str,
    count: usize,
    chunks: Vec<ByteBuf>,
}

#[derive(Deserialize)]
struct CachedArchiveIn<'a> {
    ir_version: &'a str,
    compiler: &'a str,
    count: usize,
    #[serde(borrow)]
    chunks: Vec<&'a Bytes>,
}

#[derive(Serialize)]
struct CachedChunkOut<'a> {
    program: ProgramView<'a>,
    sources: Vec<&'a str>,
    alternatives: Vec<&'a [ir::NativeAlternative]>,
    declarations: Vec<&'a Interface>,
}

#[derive(Serialize, Deserialize)]
struct CachedChunk {
    program: Program,
    sources: Vec<String>,
    alternatives: Vec<Vec<ir::NativeAlternative>>,
    declarations: Vec<Interface>,
}

impl CachedChunk {
    fn checked(self, stride: usize, offset: usize) -> Option<Self> {
        let declared = self.declarations.iter().map(|d| &d.module);
        if self.program.ir_version != flick_ir::VERSION
            || self.program.compiler != toolchain::COMPILER
            || self.program.files.len() != self.sources.len()
            || self.program.files.len() != self.program.modules.len()
            || self.alternatives.len() != self.program.modules.len()
            || !declared.eq(self.program.modules.iter().map(|m| &m.name))
        {
            return None;
        }
        for (local, module) in self.program.modules.iter().enumerate() {
            let expected_file = local * stride + offset;
            let text = self.sources.get(local)?;
            let mut valid = true;
            module.each_span(&mut |span| {
                valid &= span.file.index() as usize == expected_file
                    && span.start <= span.end
                    && text.get(span.range()).is_some();
            });
            if !valid {
                return None;
            }
        }
        Some(self)
    }
}

fn encode_modules(bundle: &BuiltinModules) -> Option<Vec<u8>> {
    let count = bundle.modules.len();
    let stride = count.clamp(1, READERS);
    let lang = ir::lang_items();
    let encode_chunk = |offset: usize| -> Option<ByteBuf> {
        let mut files = Vec::new();
        let mut modules = Vec::new();
        let mut sources = Vec::new();
        let mut alternatives = Vec::new();
        let mut declarations = Vec::new();
        for idx in (offset..count).step_by(stride) {
            files.push(bundle.sources[idx].name.clone());
            modules.push(ModuleView {
                module: &bundle.modules[idx],
                builtin: bundle.modules[idx].builtin,
                files: FileMap::Identity,
            });
            sources.push(bundle.sources[idx].text.as_str());
            alternatives.push(bundle.alternatives[idx].as_slice());
            declarations.push(bundle.declarations[idx].as_ref());
        }
        let chunk = CachedChunkOut {
            program: ProgramView {
                ir_version: flick_ir::VERSION.into(),
                compiler: toolchain::COMPILER.into(),
                files,
                modules,
                lang: if offset == 0 {
                    lang.clone()
                } else {
                    Vec::new()
                },
            },
            sources,
            alternatives,
            declarations,
        };
        let mut bytes = Vec::new();
        ciborium::into_writer(&chunk, &mut bytes).ok()?;
        Some(ByteBuf::from(bytes))
    };

    let chunks = thread::scope(|scope| {
        let handles: Vec<_> = (0..stride)
            .map(|offset| {
                thread::Builder::new()
                    .spawn_scoped(scope, move || encode_chunk(offset))
                    .map_err(|_| offset)
            })
            .collect();
        handles
            .into_iter()
            .map(|handle| match handle {
                Ok(reader) => reader.join().ok()?,
                Err(offset) => encode_chunk(offset),
            })
            .collect::<Option<Vec<_>>>()
    })?;

    let archive = CachedArchiveOut {
        ir_version: flick_ir::VERSION,
        compiler: toolchain::COMPILER,
        count,
        chunks,
    };
    let mut bytes = Vec::new();
    ciborium::into_writer(&archive, &mut bytes).ok()?;
    Some(bytes)
}

fn decode_modules(bytes: &[u8]) -> Option<BuiltinModules> {
    let archive: CachedArchiveIn<'_> = flick_ir::from_cbor_slice(bytes).ok()?;
    if archive.ir_version != flick_ir::VERSION
        || archive.compiler != toolchain::COMPILER
        || archive.chunks.is_empty()
    {
        return None;
    }
    let stride = archive.chunks.len();
    let count = archive.count;
    let decode_chunk = |offset: usize, slice: &[u8]| -> Option<CachedChunk> {
        let chunk: CachedChunk = flick_ir::from_cbor_slice(slice).ok()?;
        chunk.checked(stride, offset)
    };
    let decoded: Vec<CachedChunk> = thread::scope(|scope| {
        let handles: Vec<_> = archive
            .chunks
            .iter()
            .enumerate()
            .map(|(offset, slice)| {
                let slice: &[u8] = slice.as_ref();
                thread::Builder::new()
                    .spawn_scoped(scope, move || decode_chunk(offset, slice))
                    .map_err(|_| (offset, slice))
            })
            .collect();
        handles
            .into_iter()
            .map(|handle| match handle {
                Ok(reader) => reader.join().ok()?,
                Err((offset, slice)) => decode_chunk(offset, slice),
            })
            .collect::<Option<Vec<_>>>()
    })?;

    let total: usize = decoded.iter().map(|c| c.program.modules.len()).sum();
    if total != count {
        return None;
    }

    let mut modules = Vec::with_capacity(count);
    let mut sources = Vec::with_capacity(count);
    let mut alternatives = Vec::with_capacity(count);
    let mut declarations = Vec::with_capacity(count);
    let mut iters: Vec<_> = decoded
        .into_iter()
        .map(|chunk| {
            (
                chunk.program.modules.into_iter(),
                chunk.program.files.into_iter(),
                chunk.sources.into_iter(),
                chunk.alternatives.into_iter(),
                chunk.declarations.into_iter(),
            )
        })
        .collect();
    for idx in 0..count {
        let slot = &mut iters[idx % stride];
        modules.push(slot.0.next()?);
        sources.push(BuiltinSource {
            name: slot.1.next()?,
            text: slot.2.next()?,
        });
        alternatives.push(slot.3.next()?);
        declarations.push(Arc::new(slot.4.next()?));
    }

    Some(BuiltinModules {
        modules,
        sources,
        alternatives,
        declarations,
    })
}

/// A failure to save only means the next build lowers them again.
fn save_modules(stages_by_class: bool, bundle: &BuiltinModules) {
    let Some(path) = modules_path(stages_by_class) else {
        return;
    };
    if let Some(bytes) = encode_modules(bundle) {
        let _ = saved::write(&path, &bytes);
    }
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
fn location(stages_by_class: bool) -> Option<(PathBuf, String, String)> {
    let dir = store::cache_dir()?;
    let binary = format!("{PREFIX}{}-", toolchain::fingerprint()?);
    let mode = if stages_by_class { "-by-class" } else { "" };
    let name = format!(
        "{binary}v{IFACE_VERSION}-{}{mode}.jsonl",
        &implicit_hash()[..16]
    );
    Some((dir, binary, name))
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
