//! REPL engine catalog for `:backend` (no argument): lists available engines,
//! their session mode (`live` or `replay`), version, and marks the active one.

use std::fmt::Write as _;

use flick_core::repl::PrintOptions;

use super::backend_engine::BackendReplEngine;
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
        collect_wasm_backends(active_name, &mut entries);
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
fn collect_wasm_backends(active_name: &str, entries: &mut Vec<BackendEntry>) {
    use flick_backend::session::{BackendSession as _, SessionCapability};
    use flick_core::project;
    use flick_core::source::SourceMap;

    use super::backend_types::capability_label;
    use crate::backends::Selected;
    use crate::sources::FsHost;

    let host = FsHost::new();
    let mut sources = SourceMap::default();
    let found = project::discover(&host, &mut sources, &host.cwd, None)
        .ok()
        .flatten();
    for name in ["js", "lua", "go"] {
        let selected = match Selected::load_target(&host, found.as_ref(), Some(name)) {
            Ok((selected, _, _)) => selected,
            Err(_) if found.is_none() && name == "lua" => {
                let Ok(selected) = Selected::load_checkout_lua(&host) else {
                    continue;
                };
                selected
            }
            Err(_) => continue,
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
            name: name.to_owned(),
            mode: capability_label(cap).to_owned(),
            version,
            active: active_name == name,
        });
    }
}

/// Resolves a CLI target name (`js`, `go`, `lua`, or project-pinned target) into
/// an open [`BackendReplEngine`] when its component exports `flick:backend/session@0.1.0`.
pub fn resolve_cli_backend(
    name: &str,
    print_options: PrintOptions,
) -> Result<Box<BackendReplEngine>, String> {
    #[cfg(not(feature = "wasm-backends"))]
    {
        let _ = (name, print_options);
        Err("this compiler was built without WebAssembly backend support".to_owned())
    }
    #[cfg(feature = "wasm-backends")]
    {
        use flick_backend::Environment;
        use flick_core::project;
        use flick_core::source::SourceMap;

        use super::backend_session::DEFAULT_INTERRUPT_GRACE;
        use crate::backends::Selected;
        use crate::sources::FsHost;

        let host = FsHost::new();
        let mut sources = SourceMap::default();
        let found = project::discover(&host, &mut sources, &host.cwd, None)
            .ok()
            .flatten();
        let selected = match Selected::load_target(&host, found.as_ref(), Some(name)) {
            Ok((selected, _, _)) => selected,
            Err(_) if found.is_none() && (name == "lua" || name == "flick/lua") => {
                Selected::load_checkout_lua(&host).map_err(|diag| diag.message)?
            }
            Err(diag) => return Err(diag.message),
        };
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
        let environment = if descriptor.identity.id == "flick/lua" {
            Environment {
                backend: "lua".to_owned(),
                platform: "repl".to_owned(),
            }
        } else {
            descriptor
                .environments
                .into_iter()
                .next()
                .unwrap_or(Environment {
                    backend: name.to_owned(),
                    platform: "node".to_owned(),
                })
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
