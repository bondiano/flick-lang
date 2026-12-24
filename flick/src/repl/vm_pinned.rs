//! A VM REPL session pinned to code by hash (`#1538`). The image that one
//! `build --target vm --store` records for its references is the base of
//! the session: it loads before anything else, so phrases call the pinned
//! code, and they check against the interfaces it pins instead of the
//! project's sources. The project revision, the code references and the
//! VM instance stay three things: `:reload` builds a new revision into the
//! store and starts a new instance on its references.

use std::env;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::slice;
use std::sync::Arc;

use flick_core::diagnostics::Diagnostic;
use flick_core::ir::identity::{CodeRef, code_text, parse_code};
use flick_core::ir::memory::Name;
use flick_core::project::Compilation;
use flick_core::repl::{
    AttachedModuleSpec, Session, lower_compilation_against_externals, render_diagnostics,
};
use flick_core::source::SourceMap;
use flick_vm::repl_host::{ReplHost, ReplHostConfig};
use flick_vm::sandbox::CapabilitySet;

use super::config::ProjectContext;
use super::vm_engine::VmReplEngine;
use crate::sources::FsHost;
use crate::vm::code;
use crate::vm::lower::{self, LoweredProgram};

/// The store, pinned code and sandbox preset a VM session starts with.
#[derive(Debug, Clone, Default)]
pub struct Pinning {
    /// The store that `:pin` and `:reload` pin into and the base loads from.
    pub store: Option<PathBuf>,
    /// The references of the base; empty while the session runs its sources.
    pub codes: Vec<CodeRef>,
    /// The `--capabilities` preset of phrases and the base; `None` is `all`.
    pub capabilities: Option<String>,
}

impl Pinning {
    /// The capabilities that phrases and the base run with.
    #[must_use]
    pub fn capability_set(&self) -> CapabilitySet {
        match self.capabilities.as_deref() {
            Some("pure") => CapabilitySet::pure(),
            Some("untrusted") => CapabilitySet::default_untrusted(),
            _ => CapabilitySet::all(),
        }
    }

    /// The transcript lines that restore this pinning before the first step;
    /// none for a session on its sources with every capability.
    #[must_use]
    pub fn header(&self) -> Vec<String> {
        let mut lines = Vec::new();
        if let Some(store) = self.store.as_ref().filter(|_| !self.codes.is_empty()) {
            lines.push(format!("-- store: {}", store.display()));
            lines.extend((self.codes.iter()).map(|&code| format!("-- code: {}", code_text(code))));
        }
        if let Some(preset) = self.capabilities.as_deref().filter(|&p| p != "all") {
            lines.push(format!("-- capabilities: {preset}"));
        }
        lines
    }
}

impl VmReplEngine {
    /// Starts the session on the base that `pinning` names instead of the
    /// project's sources. A base that does not load is fatal before any
    /// phrase runs.
    pub(super) fn start_pinned(&mut self, pinning: &Pinning, host: FsHost, color: bool) {
        let store = pinning.store.clone().unwrap_or_default();
        let resolved = code::resolve_all(&store, &pinning.codes, false);
        let loaded = resolved.and_then(|(base, entries)| {
            let session = self.host.session_mut();
            match session.load_image_for_entries(&base.image, &entries) {
                Ok(report) => Ok((base, entries, report.loaded_globals)),
                Err(error) => Err(code::failed(format!(
                    "cannot load the pinned code: {error}"
                ))),
            }
        });
        let (base, entries, globals) = match loaded {
            Ok(loaded) => loaded,
            Err(diagnostic) => return self.fail_pinned(diagnostic, color),
        };
        let specs: Vec<_> = (base.image.interfaces().iter())
            .filter(|record| base.modules.contains(&record.name))
            .map(|record| AttachedModuleSpec {
                name: record.name.clone(),
                package: None,
                interface: record.interface.clone(),
                declarations: record.interface.clone(),
            })
            .collect();
        let mut session = Session::with_host(Arc::new(host), "vm");
        session.seed_attached_modules(&specs);
        session.add_qualified_module_imports(&base.modules);
        self.session = session;
        self.project_state.pinned_globals = Some(globals.into_iter().collect());
        let names: Vec<_> = (entries.iter())
            .map(|entry| format!("{}.{}", entry.module, entry.name))
            .collect();
        self.project_state.startup_notice = Some(format!(
            "pinned {} value(s) from {}: {}",
            entries.len(),
            store.display(),
            names.join(", ")
        ));
    }

    fn fail_pinned(&mut self, diagnostic: Diagnostic, color: bool) {
        let rendered =
            render_diagnostics(&SourceMap::default(), slice::from_ref(&diagnostic), color);
        self.project_state.startup_diagnostics = vec![diagnostic];
        self.project_state.startup_error = Some(rendered.clone());
        self.project_state.startup_notice = Some(rendered);
        self.project_state.startup_fatal = true;
    }

    /// Lowers `entries` of a phrase's `compilation`; on a pinned base, the
    /// base's globals are external, since only the image holds their code.
    pub(super) fn lower_phrase(
        &self,
        compilation: &Compilation,
        entries: &[Name],
    ) -> Result<LoweredProgram, String> {
        match &self.project_state.pinned_globals {
            Some(globals) => {
                let declarations = self.session.attached_declarations();
                lower_compilation_against_externals(
                    compilation,
                    &declarations,
                    entries,
                    globals,
                    true,
                )
            }
            None => lower::lower(compilation, entries, false),
        }
        .map_err(|err| err.to_string())
    }

    /// Whether the session runs on pinned code.
    pub(super) fn is_pinned(&self) -> bool {
        (self.project_state.context.as_ref())
            .is_some_and(|context| !context.pinning.codes.is_empty())
    }
}

/// Checks that the base `codes` in `store` loads under the sandbox and
/// runtime of `context`, in a scratch VM, and returns each member's name.
pub(super) fn check_base(
    context: &ProjectContext,
    store: &Path,
    codes: &[CodeRef],
) -> Result<Vec<String>, Diagnostic> {
    let (base, entries) = code::resolve_all(store, codes, false)?;
    let mut config = ReplHostConfig::default();
    config.sandbox.capabilities = context.pinning.capability_set();
    let mut scratch = ReplHost::with_config(config);
    let session = scratch.session_mut();
    session.set_runtime(context.runtime);
    (session.load_image_for_entries(&base.image, &entries))
        .map_err(|error| code::failed(format!("cannot load the pinned code: {error}")))?;
    let _ = scratch.shutdown();
    Ok((entries.iter())
        .map(|entry| format!("{}.{}", entry.module, entry.name))
        .collect())
}

/// Builds the project of `context` into `store` as `flick build --target vm
/// --store` does, with this executable, and returns the references it pins.
pub(super) fn build_into(context: &ProjectContext, store: &Path) -> Result<Vec<CodeRef>, String> {
    let exe = env::current_exe().map_err(|error| format!("cannot find flick: {error}"))?;
    let mut command = Command::new(exe);
    if let Some(project) = &context.explicit_project {
        command.arg("--project").arg(project);
    }
    command
        .args([
            "--color",
            "never",
            "build",
            "--target",
            "vm",
            "--profile",
            "debug",
        ])
        .arg("--store")
        .arg(store)
        .current_dir(&context.start_dir);
    let out = command
        .output()
        .map_err(|error| format!("cannot run `flick build`: {error}"))?;
    let printed = String::from_utf8_lossy(&out.stdout);
    if !out.status.success() {
        let detail = String::from_utf8_lossy(&out.stderr);
        return Err(format!(
            "`flick build --target vm --store` failed:\n{}{}",
            printed.trim_end(),
            detail.trim_end()
        ));
    }
    let codes: Vec<_> = (printed.lines())
        .filter_map(|line| line.split_whitespace().nth(1).and_then(parse_code))
        .collect();
    if codes.is_empty() {
        return Err(
            "the build pins no value: pinned code needs an app whose entry module exports values"
                .to_owned(),
        );
    }
    Ok(codes)
}
