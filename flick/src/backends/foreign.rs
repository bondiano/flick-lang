//! What the backend of a project reports of its ecosystem's packages, for
//! the compiler, which finds the Flick modules they ship through it. The
//! backend is taken without the network: a project's own pin, or an
//! official one a checkout or the store holds; without one there is none.

use std::fs::File;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use flick_backend::command::Dependency;
use flick_backend::host::{Budget, WasmBackend};
use flick_backend::{Backend, BackendId, BackendPin, Limits, OptionValue};
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::project::config::BackendEnvironment;
use flick_core::project::target::Wanted;
use flick_core::project::{Foreign, ForeignPackage, Project, store};
use flick_core::source::{FileId, Span};

use super::component::{Lazy, Source};
use super::options::{self, TargetChoice};
use super::{foreign_cache, native, official, packages, runtimes};
use crate::cache::verified;
use crate::{cache, component, toolchain};

pub(crate) fn foreign(project: &Project) -> Foreign {
    let Some((pin, patterns, backend)) = packages_backend(project) else {
        return Foreign::default();
    };
    let canonical_root = PathBuf::from(real_path(&project.root));
    if let Some(hit) = foreign_cache::get_foreign(&canonical_root, &pin.sha256) {
        return hit;
    }
    let options = [
        OptionValue {
            key: "root".into(),
            value: real_path(&project.root),
        },
        OptionValue {
            key: "skip-runtime".into(),
            value: "true".into(),
        },
    ];
    match packages::report(&*backend, &project.root, &[], &options) {
        Ok(report) => {
            let foreign = Foreign {
                name: report.name,
                version: report.version,
                declared: report.declared,
                packages: (report.sources.into_iter())
                    .map(|p| ForeignPackage {
                        name: p.package,
                        version: Some(p.version).filter(|v| !v.is_empty()),
                        source_dir: Some(p.root)
                            .filter(|r| packages::is_safe_relative(r))
                            .map(PathBuf::from),
                    })
                    .collect(),
                diagnostics: (report.diagnostics.iter())
                    .map(|d| {
                        let code = codes::lookup(&format!("FLICK-{}", d.code))
                            .map_or(codes::P013, |i| i.code);
                        Diagnostic::new(code, Severity::Error, d.message.clone())
                    })
                    .collect(),
            };
            foreign_cache::put_foreign(
                &canonical_root,
                &pin.sha256,
                &patterns,
                &report.inputs,
                &foreign,
            );
            foreign
        }
        Err(why) => Foreign {
            diagnostics: vec![Diagnostic::new(
                codes::P013,
                Severity::Error,
                format!("the backend's packages: {why}"),
            )],
            ..Foreign::default()
        },
    }
}

/// Whether `project`'s selected target backend uses class-derived built-in stages.
pub(crate) fn stages_by_class(project: &Project) -> bool {
    options::descriptor_for_project(project).map_or_else(
        || options::project_stages_by_class_cached(project),
        |d| options::project_stages_by_class(&d, project),
    )
}

/// Like [`stages_by_class`], without ever loading or instantiating a backend component.
pub(crate) fn stages_by_class_cached(project: &Project) -> bool {
    options::project_stages_by_class_cached(project)
}

/// Whether the target backend selected by `environment` (or `project`)
/// declares a root handler for `service` in `environment`; `None` when no
/// backend descriptor is available offline.
pub(crate) fn handles_service(
    project: &Project,
    environment: &BackendEnvironment,
    service: &str,
) -> Option<bool> {
    let descriptor = options::descriptor_for_target(project, Some(&environment.backend))?;
    let mut saw_env = false;
    for entry in &descriptor.handled_services {
        if entry.environment.backend == environment.backend
            && entry.environment.platform == environment.platform
        {
            saw_env = true;
            if entry.services.iter().any(|s| s == service) {
                return Some(true);
            }
        }
    }
    saw_env.then_some(false)
}

/// Alternate file extension the project's selected target backend uses for local
/// foreign bindings, if any.
pub(crate) fn foreign_extension(project: &Project) -> Option<String> {
    options::descriptor_for_project(project).and_then(|d| d.foreign_extension)
}

/// Foreign file suffixes tracked as build cache inputs for `project`'s selected
/// backend (honoring an explicit `--target` override when present).
pub(crate) fn foreign_suffixes_for(
    project: &Project,
    target_override: Option<&str>,
) -> Vec<String> {
    options::descriptor_for_target(project, target_override).map_or_default(|d| d.foreign_suffixes)
}

/// The files a build of `project` depends on through its backend's
/// packages: those the backend reports in `inputs` (or matches via its
/// patterns), and the modules of the packages that ship Flick sources.
pub(crate) fn package_inputs(
    project: &Project,
    target_override: Option<&str>,
    backend_options: &[OptionValue],
) -> Vec<PathBuf> {
    let Some(backend) = selected_component(project, target_override) else {
        return Vec::new();
    };
    let patterns = backend.package_files();
    if patterns.is_empty() {
        return Vec::new();
    }
    let mut options = Vec::with_capacity(backend_options.len() + 2);
    options.push(OptionValue {
        key: "root".into(),
        value: real_path(&project.root),
    });
    options.push(OptionValue {
        key: "skip-runtime".into(),
        value: "true".into(),
    });
    options.extend(backend_options.iter().cloned());
    // one that cannot be read now is still an input
    let (inputs, sources) = packages::report(&backend, &project.root, &[], &options)
        .map_or_default(|report| (report.inputs, report.sources));
    let mut files: Vec<PathBuf> = if inputs.is_empty() {
        packages::named(&project.root, &patterns)
            .into_iter()
            .map(|p| project.root.join(p))
            .collect()
    } else {
        (inputs.into_iter()).map(|p| project.root.join(p)).collect()
    };
    for package in sources {
        if packages::is_safe_relative(&package.root) {
            let dir = project.root.join(&package.root);
            let mut sources = Vec::new();
            cache::files_under(&dir, &mut sources);
            files.extend(sources.into_iter().filter(|p| {
                p.strip_prefix(&dir).is_ok_and(|rel| {
                    rel.components()
                        .all(|c| !c.as_os_str().to_str().is_some_and(|s| s.starts_with('.')))
                })
            }));
        }
    }
    files
}

/// Top-level package directories the backend of `project` reads.
pub(crate) fn package_dirs(project: &Project) -> Vec<String> {
    let Some(backend) = selected_component(project, None) else {
        return Vec::new();
    };
    packages::top_dirs(&backend.package_files())
}

/// The files at the project's root in which the package manager of its backend
/// is told what to install.
pub(crate) fn package_manifests(project: &Project) -> Vec<String> {
    let mut files = selected_component(project, None).map_or_default(|b| b.package_files());
    files.retain(|file| !file.contains('/'));
    files
}

/// The name of the `[target]` of the backend `project` selects: the last
/// part of its id.
pub(crate) fn target_name(project: &Project) -> Option<String> {
    selected_choice(project, None).map(|c| c.short().to_owned())
}

/// What the closure asks of the ecosystem of the backend `project` selects,
/// as that backend takes it.
pub(crate) fn asked(project: &Project, wanted: &[Wanted]) -> Vec<Dependency> {
    let target = target_name(project);
    asked_for(target.as_deref(), wanted)
}

fn asked_for(target: Option<&str>, wanted: &[Wanted]) -> Vec<Dependency> {
    (wanted.iter())
        .filter(|w| Some(w.target.as_str()) == target)
        .map(|w| Dependency {
            name: w.name.clone(),
            version: w.version.clone(),
            by: w.by.clone(),
        })
        .collect()
}

/// What the backend of `project` finds wrong with what `wanted` asks of its
/// ecosystem and, with `installed`, what of it is not installed.
pub(crate) fn verify(project: &Project, wanted: &[Wanted], installed: bool) -> Vec<Diagnostic> {
    verify_for_target(project, None, wanted, installed)
}

/// Like [`verify`], for an explicit `--target` override when present.
pub(crate) fn verify_for_target(
    project: &Project,
    target_override: Option<&str>,
    wanted: &[Wanted],
    installed: bool,
) -> Vec<Diagnostic> {
    let target = selected_choice(project, target_override).map(|c| c.short().to_owned());
    let mine: Vec<&Wanted> = (wanted.iter())
        .filter(|w| Some(&w.target) == target.as_ref())
        .collect();
    if mine.is_empty() {
        return Vec::new();
    }
    let unavailable = |why: String| {
        vec![Diagnostic::new(
            codes::P013,
            Severity::Error,
            format!("cannot check the packages `[target]` asks for: {why}"),
        )]
    };
    let Some(backend) = selected_component(project, target_override) else {
        return unavailable("the project's backend is not available offline".into());
    };
    let mut options = vec![
        OptionValue {
            key: "root".into(),
            value: real_path(&project.root),
        },
        OptionValue {
            key: "skip-runtime".into(),
            value: "true".into(),
        },
    ];
    if installed {
        options.push(OptionValue {
            key: "verify".into(),
            value: "installed".into(),
        });
    }
    let dependencies = asked_for(target.as_deref(), wanted);
    match packages::report(&backend, &project.root, &dependencies, &options) {
        Ok(report) => (report.diagnostics.iter())
            .map(|d| {
                let code =
                    codes::lookup(&format!("FLICK-{}", d.code)).map_or(codes::P013, |i| i.code);
                let mut mapped = Diagnostic::new(code, Severity::Error, d.message.clone());
                // a diagnostic about one of them names it by its index
                let at = d.span.and_then(|s| mine.get(s.file as usize));
                if let Some(w) = at.filter(|w| w.span != Span::new(FileId::default(), 0, 0)) {
                    mapped = mapped.with_span(w.span);
                }
                for note in &d.notes {
                    mapped = mapped.with_fix(|| (note.clone(), Vec::new()));
                }
                mapped
            })
            .collect(),
        Err(why) => unavailable(why),
    }
}

/// Checks the runtime ABI and adapter contract through `backend`'s `packages` export.
pub(crate) fn check_runtime_with(
    backend: &dyn Backend,
    root: &Path,
    backend_options: &[OptionValue],
) -> Option<Diagnostic> {
    let mut options = Vec::with_capacity(backend_options.len() + 3);
    options.push(OptionValue {
        key: "check-runtime".into(),
        value: "true".into(),
    });
    options.push(OptionValue {
        key: "compiler".into(),
        value: toolchain::COMPILER.into(),
    });
    options.push(OptionValue {
        key: "root".into(),
        value: real_path(root),
    });
    options.extend(backend_options.iter().cloned());
    let report = match packages::report(backend, root, &[], &options) {
        Ok(report) => report,
        Err(why) => {
            return Some(Diagnostic::new(
                codes::P013,
                Severity::Error,
                format!("cannot check the runtime of the project: {why}"),
            ));
        }
    };
    report
        .diagnostics
        .into_iter()
        .find(|d| d.severity == flick_backend::Severity::Error)
        .map(|d| {
            let code = codes::lookup(&format!("FLICK-{}", d.code)).map_or(codes::P015, |i| i.code);
            Diagnostic::new(code, Severity::Error, d.message)
        })
}

/// Checks the runtime contract of `project` using its selected backend.
pub(crate) fn check_runtime_project(project: &Project) -> Option<Diagnostic> {
    let backend = selected_component(project, None)?;
    let wire = options::project_wire_options(project, None);
    check_runtime_with(&backend, &project.root, &wire)
}

/// Backend-owned installed package checks for `flick doctor`: `(ok, what, detail)`.
pub(crate) fn doctor_packages(
    backend: &dyn Backend,
    root: &Path,
) -> Vec<(Option<bool>, String, String)> {
    if backend.package_files().is_empty() {
        return Vec::new();
    }
    let options = [
        OptionValue {
            key: "inspect".into(),
            value: "doctor-packages".into(),
        },
        OptionValue {
            key: "compiler".into(),
            value: toolchain::COMPILER.into(),
        },
        OptionValue {
            key: "root".into(),
            value: real_path(root),
        },
    ];
    let report = match packages::report(backend, root, &[], &options) {
        Ok(report) => report,
        Err(why) => return vec![(Some(false), "packages".into(), why)],
    };
    report
        .diagnostics
        .into_iter()
        .filter_map(|d| {
            let ok = match d.code.as_str() {
                "doctor-ok" => Some(true),
                "doctor-fail" => Some(false),
                "doctor-note" => None,
                _ => return None,
            };
            let (what, detail) = d.message.split_once('\n')?;
            Some((ok, what.to_owned(), detail.to_owned()))
        })
        .collect()
}

fn real_path(path: &Path) -> String {
    packages::canonical_slashed(path)
}

fn selected_choice(project: &Project, target_override: Option<&str>) -> Option<TargetChoice> {
    options::resolve_target(target_override, Some(project))
        .ok()
        .map(|(choice, _)| choice)
}

/// The backend that reports the packages of `project`: the official one
/// built from these sources in process, any other as its component; `None`
/// without one, or when the project has none of the files its packages are in.
fn packages_backend(project: &Project) -> Option<(BackendPin, Vec<String>, Arc<dyn Backend>)> {
    let pin = selected_pin(project, None)?;
    // the backend's patterns, kept by its digest: a project with none of
    // those files needs no backend loaded
    let cached_patterns = cached(&pin.sha256);
    if let Some(patterns) = &cached_patterns
        && !packages::any_match(&project.root, patterns)
    {
        return None;
    }
    if let Some(own) = native::backend(&pin) {
        let patterns = cached_patterns.unwrap_or_else(|| {
            let files = own.package_files();
            keep(&pin.sha256, &files);
            files
        });
        return Some((pin, patterns, own));
    }
    let backend = selected_component(project, None)?;
    let patterns = backend.package_files();
    Some((pin, patterns, Arc::new(backend)))
}

/// The component `project` selects, read and loaded only when a call needs
/// it: its descriptor and its answers about packages come from the store.
fn selected_component(project: &Project, target_override: Option<&str>) -> Option<Lazy> {
    let pin = selected_pin(project, target_override)?;
    let source = match selected_choice(project, target_override)? {
        TargetChoice::Pinned { package, .. } => Source::File(project.root.join(&package.component)),
        TargetChoice::Vm => return None,
        TargetChoice::Official { id, .. } => official::local_source(id, Some(project))?,
    };
    Lazy::new(pin, source).ok()
}

/// The pin of the component `project` selects, read without its bytes: the
/// pin [`selected_bytes`] would find them of.
fn selected_pin(project: &Project, target_override: Option<&str>) -> Option<BackendPin> {
    match selected_choice(project, target_override)? {
        TargetChoice::Pinned { package, .. } => project
            .root
            .join(&package.component)
            .is_file()
            .then(|| BackendPin {
                identity: BackendId {
                    id: package.id.clone(),
                    version: package.version.clone(),
                },
                sha256: package.sha256.clone(),
            }),
        TargetChoice::Vm => None,
        TargetChoice::Official { id, .. } => official::local_pin(id, Some(project)),
    }
}

/// The component `project` selects and its pin, without the network.
pub(super) fn selected_bytes(
    project: &Project,
    target_override: Option<&str>,
) -> Option<(BackendPin, Vec<u8>)> {
    match selected_choice(project, target_override)? {
        TargetChoice::Pinned { package, .. } => {
            let pin = BackendPin {
                identity: BackendId {
                    id: package.id.clone(),
                    version: package.version.clone(),
                },
                sha256: package.sha256.clone(),
            };
            let limit = Limits::default().artifact_bytes;
            let mut bytes = Vec::new();
            File::open(project.root.join(&package.component))
                .and_then(|f| {
                    f.take(u64::try_from(limit).unwrap_or(u64::MAX) + 1)
                        .read_to_end(&mut bytes)
                })
                .ok()?;
            (bytes.len() <= limit).then_some((pin, bytes))
        }
        TargetChoice::Vm => None,
        TargetChoice::Official { id, .. } => official::local_bytes(id, Some(project)),
    }
}

/// The backend of `pin`, loaded once a process.
pub(super) fn load(pin: &BackendPin, bytes: &[u8]) -> Option<Arc<WasmBackend>> {
    if let Some(loaded) = runtimes::find(pin) {
        return Some(loaded);
    }
    let cancel = component::cancellation().ok()?.clone();
    let engine = component::engine().ok()?;
    let backend =
        WasmBackend::load_with_cancellation(engine, pin.clone(), bytes, Budget::default(), cancel);
    let backend = Arc::new(backend.ok()?);
    runtimes::loaded(pin, &backend);
    Some(backend)
}

/// The kind of a backend's kept patterns, which a checksum binds to its digest.
const PATTERNS_RECORD: &str = "backend-package-files-json-v1";

/// The size past which a file holds no patterns of a backend.
const PATTERNS_LIMIT: usize = 16 << 20;

fn patterns_path(sha256: &str) -> Option<PathBuf> {
    store::store_dir().map(|d| d.join("backends").join(format!("{sha256}.files.json")))
}

pub(super) fn cached(sha256: &str) -> Option<Vec<String>> {
    if let Some(patterns) = foreign_cache::get_patterns(sha256) {
        return Some(patterns);
    }
    let path = patterns_path(sha256)?;
    let bytes = verified::read(&path, PATTERNS_RECORD, sha256, PATTERNS_LIMIT)?;
    let patterns: Vec<String> = serde_json::from_slice(&bytes).ok()?;
    foreign_cache::put_patterns(sha256, &patterns);
    Some(patterns)
}

/// The package file patterns of `backend`, kept by its digest only when it
/// answered: a failed call is not an answer that it reads no files.
pub(super) fn package_patterns(pin: &BackendPin, backend: &WasmBackend) -> Option<Vec<String>> {
    let patterns = backend.try_package_files().ok()?;
    keep(&pin.sha256, &patterns);
    Some(patterns)
}

fn keep(sha256: &str, patterns: &[String]) {
    foreign_cache::put_patterns(sha256, patterns);
    if let (Some(path), Ok(bytes)) = (patterns_path(sha256), serde_json::to_vec(patterns)) {
        let _ = verified::write(&path, PATTERNS_RECORD, sha256, bytes);
    }
}

#[cfg(test)]
mod tests;
