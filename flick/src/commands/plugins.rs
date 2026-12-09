//! `flick plugins`: the plugins a project gets, where each comes from, and
//! whether `flick.lock` pins the build of its component.

use std::fmt::Write;
use std::fs;
use std::path::Path;
#[cfg(feature = "wasm-backends")]
use std::path::PathBuf;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::plugin::first_party;
use flick_core::project::config::{self, Dependency, Source};
use flick_core::project::lock::Lock;
use flick_core::project::{self, Project, store};
use flick_core::source::{FileId, SourceMap};
use sha2::{Digest, Sha256};

use super::run::find_project;
use crate::args::GlobalArguments;
use crate::command::Outcome;
#[cfg(feature = "wasm-plugins")]
use crate::plugins as plugin_host;
use crate::sources::FsHost;
use crate::{fetch, stdlib};

/// Lists the plugins of the project, one a line, the compiler's own first.
pub fn plugins(global: &GlobalArguments) -> Outcome {
    let project = match find_project(global) {
        Ok(project) => project,
        Err((sources, diagnostics)) => {
            return Outcome {
                sources,
                diagnostics,
            };
        }
    };
    let lock = match fetch::lock_of(&project.root) {
        Ok(lock) => lock,
        Err(message) => {
            return Outcome {
                sources: SourceMap::default(),
                diagnostics: vec![Diagnostic::new(codes::P034, Severity::Error, message)],
            };
        }
    };
    let store = store::store_dir();
    let inherited = inherited(&project);
    let mut listed = Vec::new();
    let mut diagnostics = Vec::new();
    // an official package `FLICK_STD_PATH` stands for is not locked, and has no plugin
    for dependency in (project.config.dependencies.iter()).filter(|d| !stdlib::stands_for(d)) {
        match plugin_of_dependency(&project.root, dependency, &lock, store.as_deref()) {
            Ok(Some(line)) => listed.push((dependency.name.clone(), line)),
            Ok(None) => {}
            Err(diagnostic) => diagnostics.push(diagnostic),
        }
    }
    if !diagnostics.is_empty() {
        return Outcome {
            sources: SourceMap::default(),
            diagnostics,
        };
    }
    let heads: Vec<&str> = first_party::metadata()
        .heads
        .iter()
        .map(|h| h.head.as_str())
        .collect();
    let mut out = format!(
        "{}: linked into flick, blocks {}\n",
        first_party::PACKAGE,
        heads.join(", ")
    );
    for (name, line) in listed {
        let from = if inherited.contains(&name) {
            " (from the workspace)"
        } else {
            ""
        };
        let _ = writeln!(out, "{name}{from}: {line}");
    }
    print!("{out}");
    Outcome::default()
}

/// The packages of the project's dependencies that provide a plugin, with
/// the path of its component, whether it is there or not.
#[cfg(feature = "wasm-backends")]
pub(crate) fn components(project: &Project) -> Vec<(String, Result<PathBuf, String>)> {
    let Ok(lock) = fetch::lock_of(&project.root) else {
        return Vec::new();
    };
    let store = store::store_dir();
    (project.config.dependencies.iter())
        .filter_map(|dependency| {
            let library =
                project::library_dir(&project.root, dependency, &lock, store.as_deref()).ok()?;
            let package = package_of(&library)?;
            let component = project::library_plugin(
                &FsHost::new(),
                &library,
                dependency,
                &package,
                &lock,
                store.as_deref(),
            )
            .transpose()?;
            Some((dependency.name.clone(), component))
        })
        .collect()
}

/// Offline plugin health checks for `flick doctor`.
pub(crate) fn doctor_lines(project: &Project) -> Vec<(Option<bool>, String, String)> {
    let lock = match fetch::lock_of(&project.root) {
        Ok(lock) => lock,
        Err(why) => {
            return vec![(
                Some(false),
                "plugins".to_owned(),
                format!("cannot read lockfile: {why}"),
            )];
        }
    };
    let store = store::store_dir();
    let mut lines = Vec::new();
    for dependency in &project.config.dependencies {
        let Ok(library) = project::library_dir(&project.root, dependency, &lock, store.as_deref())
        else {
            continue;
        };
        let Some(package) = package_of(&library) else {
            continue;
        };
        let what = format!("plugin {}", dependency.name);
        let path = match project::library_plugin(
            &FsHost::new(),
            &library,
            dependency,
            &package,
            &lock,
            store.as_deref(),
        ) {
            Ok(Some(path)) => path,
            Ok(None) => continue,
            Err(why) => {
                lines.push((Some(false), what, why));
                continue;
            }
        };
        let Ok(bytes) = fs::read(&path) else {
            lines.push((
                Some(false),
                what,
                format!(
                    "missing component `{}`",
                    fetch::relative(&project.root, &path)
                ),
            ));
            continue;
        };
        let checksum = format!("sha256:{}", fetch::hex(&Sha256::digest(&bytes)));
        #[cfg(feature = "wasm-plugins")]
        if let Err(why) = plugin_host::plugin(&dependency.name, Some(&path)) {
            lines.push((Some(false), what, format!("failed to load: {why}")));
            continue;
        }
        lines.push((Some(true), what, format!("loaded ({checksum})")));
    }
    if lines.is_empty() {
        lines.push((None, "plugins".to_owned(), "none declared".to_owned()));
    }
    lines
}

/// The listing line of the plugin `dependency` provides, if it provides one.
fn plugin_of_dependency(
    root: &Path,
    dependency: &Dependency,
    lock: &Lock,
    store: Option<&Path>,
) -> Result<Option<String>, Diagnostic> {
    let library = project::library_dir(root, dependency, lock, store)?;
    let Some(package) = package_of(&library) else {
        return Ok(None);
    };
    let Some(component) = package.plugin.as_ref() else {
        return Ok(None);
    };
    let path = project::normalize(&library.join(component));
    let path_source = matches!(dependency.source, Source::Path(_));
    let shown = if path_source {
        fetch::relative(root, &path)
    } else {
        let locked = lock
            .find(&dependency.name, &dependency.source)
            .expect("the library directory names a lock entry");
        format!("{} ({component})", locked.source)
    };
    let pinned = lock.plugins.iter().find(|p| p.name == dependency.name);
    let status = match project::library_plugin(
        &FsHost::new(),
        &library,
        dependency,
        &package,
        lock,
        store,
    ) {
        Ok(Some(resolved)) => match fs::read(resolved) {
            Ok(bytes) => {
                let checksum = format!("sha256:{}", fetch::hex(&Sha256::digest(&bytes)));
                match pinned {
                    None if path_source => {
                        format!("{checksum}, not in `flick.lock`: run `flick install`")
                    }
                    Some(pin) if pin.checksum != checksum => {
                        format!("{checksum}, another build than `flick.lock` pins")
                    }
                    _ => format!("{checksum}, pinned"),
                }
            }
            Err(_) if path_source => {
                "missing: build it, as `flick run plugin` in its package does".to_owned()
            }
            Err(_) => "missing: the package store does not have it".to_owned(),
        },
        Ok(None) => return Ok(None),
        Err(why) if pinned.is_some() && path_source && path.is_file() => {
            format!("{why}; another build than `flick.lock` pins")
        }
        Err(why) => why,
    };
    Ok(Some(format!("{shown}, {status}")))
}

/// The manifest package of the dependency at `dir`.
fn package_of(dir: &Path) -> Option<config::Package> {
    let text = fs::read_to_string(dir.join(project::CONFIG_FILE)).ok()?;
    config::parse(&text, FileId::default()).ok()?.package
}

/// The dependencies `project` has from its workspace, not from its manifest.
pub(super) fn inherited(project: &Project) -> Vec<String> {
    if project.workspace.is_none() {
        return Vec::new();
    }
    // a manifest that does not read tells nothing
    let Some(written) = fs::read_to_string(project.root.join(project::CONFIG_FILE))
        .ok()
        .and_then(|text| config::parse(&text, FileId::default()).ok())
    else {
        return Vec::new();
    };
    let own = |name: &str| written.dependencies.iter().any(|d| d.name == name);
    (project.config.dependencies.iter())
        .filter(|d| !own(&d.name))
        .map(|d| d.name.clone())
        .collect()
}
