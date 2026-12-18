//! REPL engine catalog for `:backend` (no argument): lists available engines,
//! their session mode (`live` or `replay`), version, and marks the active one.

#[cfg(feature = "wasm-backends")]
use std::env;
use std::fmt::Write as _;
#[cfg(feature = "wasm-backends")]
use std::path::PathBuf;

#[cfg(feature = "wasm-backends")]
use flick_backend::Environment;
#[cfg(feature = "wasm-backends")]
use flick_backend::session::{BackendSession as _, SessionCapability};
#[cfg(feature = "wasm-backends")]
use flick_core::project;
use flick_core::repl::PrintOptions;
#[cfg(feature = "wasm-backends")]
use flick_core::repl::render_diagnostics;
#[cfg(feature = "wasm-backends")]
use flick_core::source::SourceMap;

use super::backend_engine::BackendReplEngine;
#[cfg(feature = "wasm-backends")]
use super::backend_session::DEFAULT_INTERRUPT_GRACE;
#[cfg(feature = "wasm-backends")]
use super::backend_types::capability_label;
use super::config::ProjectContext;
#[cfg(feature = "wasm-backends")]
use crate::backends::{Selected, options};
#[cfg(feature = "wasm-backends")]
use crate::sources::FsHost;
#[cfg(any(feature = "vm", feature = "wasm-backends"))]
use crate::toolchain;

/// One row displayed by `:backend` with no arguments.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BackendEntry {
    pub name: String,
    pub mode: String,
    pub version: String,
    pub active: bool,
}

/// Collects locally available REPL engines without spawning external toolchains
/// or reaching the network, marking `active_name` as current.
#[must_use]
pub fn discover_backends(
    active_name: &str,
    active_mode: &str,
    active_version: &str,
    project_context: Option<&ProjectContext>,
) -> Vec<BackendEntry> {
    let mut entries: Vec<BackendEntry> = Vec::new();
    #[cfg(feature = "vm")]
    {
        entries.push(BackendEntry {
            name: "vm".to_owned(),
            mode: "live".to_owned(),
            version: toolchain::COMPILER.to_owned(),
            active: active_name == "vm",
        });
    }

    #[cfg(feature = "wasm-backends")]
    {
        collect_wasm_backends(active_name, project_context, &mut entries);
    }
    #[cfg(not(feature = "wasm-backends"))]
    {
        let _ = project_context;
    }

    if !entries.iter().any(|e| e.name == active_name) {
        entries.push(BackendEntry {
            name: active_name.to_owned(),
            mode: active_mode.to_owned(),
            version: active_version.to_owned(),
            active: true,
        });
    }
    entries
}

/// Formats `entries` into aligned lines with `* ` marking the active backend.
#[must_use]
pub fn format_backend_table(entries: &[BackendEntry]) -> String {
    let name_w = entries.iter().map(|e| e.name.len()).max().unwrap_or(2);
    let mode_w = entries.iter().map(|e| e.mode.len()).max().unwrap_or(4);
    let mut out = String::new();
    for (idx, entry) in entries.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        let marker = if entry.active { "*" } else { " " };
        let _ = write!(
            out,
            "{marker} {:<name_w$}  {:<mode_w$}  {}",
            entry.name, entry.mode, entry.version
        );
    }
    out
}

#[cfg(feature = "wasm-backends")]
fn collect_wasm_backends(
    active_name: &str,
    project_context: Option<&ProjectContext>,
    entries: &mut Vec<BackendEntry>,
) {
    let start_dir = project_context.map_or_else(
        || env::current_dir().unwrap_or_else(|_| PathBuf::from(".")),
        |ctx| ctx.start_dir.clone(),
    );
    let explicit = project_context.and_then(|ctx| ctx.explicit_project.as_deref());
    let host = FsHost::in_dir(start_dir);
    let mut sources = SourceMap::default();
    let found = project::discover(&host, &mut sources, &host.cwd, explicit)
        .ok()
        .flatten();
    let mut names = vec!["js".to_owned(), "go".to_owned()];
    if let Some(pkg) = found.as_ref().and_then(|p| p.config.build.backend.as_ref()) {
        let short = options::short_name(&pkg.id).to_owned();
        if !names.contains(&short) {
            names.push(short);
        }
    }
    for name in &names {
        let Ok((selected, _, _)) = Selected::load_target(&host, found.as_ref(), Some(name)) else {
            continue;
        };
        let Some(wasm) = selected.wasm_backend() else {
            continue;
        };
        let cap = wasm.session_capability();
        if cap == SessionCapability::None {
            continue;
        }
        let version = selected
            .pin()
            .map_or_else(|| toolchain::COMPILER.to_owned(), |p| p.identity.version);
        entries.push(BackendEntry {
            name: name.clone(),
            mode: capability_label(cap).to_owned(),
            version,
            active: active_name == name,
        });
    }
}

/// Resolves a CLI target name (`js`, `go`, or project-pinned target) into
/// an open [`BackendReplEngine`] when its component exports `flick:backend/session@0.1.0`.
#[allow(dead_code)]
pub fn resolve_cli_backend(
    name: &str,
    print_options: PrintOptions,
) -> Result<Box<BackendReplEngine>, String> {
    resolve_cli_backend_with_project(name, print_options, None)
}

/// Resolves a CLI target name using an optional [`ProjectContext`] (honoring
/// `--project <path>` and the launch working directory).
pub fn resolve_cli_backend_with_project(
    name: &str,
    print_options: PrintOptions,
    project_context: Option<&ProjectContext>,
) -> Result<Box<BackendReplEngine>, String> {
    #[cfg(not(feature = "wasm-backends"))]
    {
        let _ = (name, print_options, project_context);
        Err("this compiler was built without WebAssembly backend support".to_owned())
    }
    #[cfg(feature = "wasm-backends")]
    {
        let start_dir = project_context.map_or_else(
            || env::current_dir().unwrap_or_else(|_| PathBuf::from(".")),
            |ctx| ctx.start_dir.clone(),
        );
        let explicit = project_context.and_then(|ctx| ctx.explicit_project.as_deref());
        let host = FsHost::in_dir(start_dir);
        let mut sources = SourceMap::default();
        let found = match project::discover(&host, &mut sources, &host.cwd, explicit) {
            Ok(project) => project,
            Err(diag) if explicit.is_some() => {
                return Err(render_diagnostics(&sources, &[diag], print_options.color));
            }
            Err(_) => None,
        };
        let (selected, _, _) = Selected::load_target(&host, found.as_ref(), Some(name))
            .map_err(|diag| diag.message)?;
        let Some(wasm) = selected.wasm_backend() else {
            return Err(format!(
                "backend `{name}` is not a WebAssembly backend component"
            ));
        };
        let pin = selected
            .pin()
            .ok_or_else(|| format!("backend `{name}` has no component pin"))?;
        let descriptor = selected
            .descriptor()
            .ok_or_else(|| format!("backend `{name}` descriptor unavailable"))?;
        let short = options::short_name(&descriptor.identity.id).to_owned();
        let environment = if matches!(descriptor.identity.id.as_str(), "flick/js" | "flick/go") {
            descriptor
                .environments
                .into_iter()
                .next()
                .unwrap_or(Environment {
                    backend: short,
                    platform: "node".to_owned(),
                })
        } else {
            Environment {
                backend: short,
                platform: "repl".to_owned(),
            }
        };
        let project_root = found.as_ref().map(|p| p.root.as_path());
        let engine = BackendReplEngine::open_with_project(
            name,
            wasm,
            pin,
            environment,
            Vec::new(),
            print_options,
            DEFAULT_INTERRUPT_GRACE,
            project_root,
        )?;
        Ok(Box::new(engine))
    }
}
