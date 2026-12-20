//! `:pin` and the `:reload` of a pinned session on [`SwitchingReplEngine`]
//! (`#1538`). Each starts a new VM instance on a base of pinned code and
//! restores the session's declarations on it, as `:restart` does.

use std::fs;
use std::path::{self, Path, PathBuf};
use std::slice;

use flick_core::diagnostics::Diagnostic;
use flick_core::ir::identity::{CodeRef, code_text, parse_code};
use flick_core::repl::render_diagnostics;
use flick_core::source::SourceMap;

use super::backend_switch::SwitchingReplEngine;
use super::engine::{EngineResponse, ReloadOutcome, ReplEngine};
use super::vm_pinned::{build_into, check_base};

const NO_STORE: &str =
    "no store to pin into: use `:pin <dir>` or start with `flick repl --store <dir>`";

impl SwitchingReplEngine {
    pub(super) fn is_pinned(&self) -> bool {
        (self.project_context.as_ref()).is_some_and(|context| !context.pinning.codes.is_empty())
    }

    /// `:pin` lists the pinned references, `:pin <dir>` builds the project
    /// into the store and pins the session to the references the build
    /// prints, and `:pin [<dir>] <ref>...` pins it to existing references.
    pub(super) fn pin_command(&mut self, args: &str) -> EngineResponse {
        let words: Vec<&str> = args.split_whitespace().collect();
        let result = match words.split_first() {
            None => self.list_pins(),
            Some((first, rest)) if parse_code(first).is_none() => {
                let store = path::absolute(first).unwrap_or_else(|_| PathBuf::from(first));
                self.pin_to(store, rest)
            }
            Some(_) => match self.store() {
                Some(store) => self.pin_to(store, &words),
                None => Err(NO_STORE.to_owned()),
            },
        };
        match result {
            Ok(summary) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(summary),
            },
            Err(message) => EngineResponse::Error {
                stdout: String::new(),
                message,
            },
        }
    }

    /// The `:reload` of a pinned session: builds the sources into its store
    /// and pins the session to the new references.
    pub(super) fn repin(&mut self) -> ReloadOutcome {
        let repinned = self
            .store()
            .ok_or_else(|| NO_STORE.to_owned())
            .and_then(|store| {
                let codes = self.build(&store)?;
                self.rebase(store, codes, "re-pinned")
            });
        match repinned {
            Ok(summary) => ReloadOutcome::FullReloaded {
                revision: self.project_revision(),
                changed_modules: Vec::new(),
                reused_modules: Vec::new(),
                summary,
                notices: Vec::new(),
            },
            Err(message) => ReloadOutcome::Error {
                diagnostics: Vec::new(),
                message,
                already_reported: false,
            },
        }
    }

    fn store(&self) -> Option<PathBuf> {
        (self.project_context.as_ref()).and_then(|context| context.pinning.store.clone())
    }

    fn list_pins(&self) -> Result<String, String> {
        let context = self.project_context.as_ref().ok_or(NO_STORE)?;
        let pinning = &context.pinning;
        let store = pinning.store.as_ref().ok_or(NO_STORE)?;
        if pinning.codes.is_empty() {
            return Ok(format!(
                "store {}; the session runs its sources",
                store.display()
            ));
        }
        let names = check_base(context, store, &pinning.codes).map_err(|d| self.render(&d))?;
        let lines = (names.iter().zip(&pinning.codes))
            .map(|(name, &code)| format!("{name} {}", code_text(code)));
        Ok(format!(
            "store {}\n{}",
            store.display(),
            lines.collect::<Vec<_>>().join("\n")
        ))
    }

    fn pin_to(&mut self, store: PathBuf, refs: &[&str]) -> Result<String, String> {
        let codes = (refs.iter())
            .map(|text| {
                parse_code(text).ok_or_else(|| {
                    format!("`{text}` is no code reference: a group's 72 hexadecimal digits, `:` and a member")
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let codes = if codes.is_empty() {
            self.build(&store)?
        } else {
            codes
        };
        self.rebase(store, codes, "pinned")
    }

    fn build(&self, store: &Path) -> Result<Vec<CodeRef>, String> {
        let context = self.project_context.as_ref().ok_or(NO_STORE)?;
        build_into(context, store)
    }

    /// Starts a new VM instance on the base `codes` in `store`, once a
    /// scratch VM loads it, so a base that does not load changes nothing.
    fn rebase(
        &mut self,
        store: PathBuf,
        codes: Vec<CodeRef>,
        verb: &str,
    ) -> Result<String, String> {
        if self.active_name != "vm" {
            return Err("pinned code runs on the vm backend; switch with `:backend vm`".to_owned());
        }
        let context = self.project_context.as_ref().ok_or(NO_STORE)?;
        let names = check_base(context, &store, &codes).map_err(|d| self.render(&d))?;
        if let Some(context) = self.project_context.as_mut() {
            context.pinning.store = Some(fs::canonicalize(&store).unwrap_or(store));
            context.pinning.codes = codes;
        }
        self.combined_notices.clear();
        let _ = self.active_mut().shutdown();
        let (fresh, summary, warnings) = self.open_and_restore("vm", "started", true)?;
        self.active = fresh;
        self.sync_handles();
        self.combined_notices = warnings;
        Ok(format!("{verb} {}\n{summary}", names.join(", ")))
    }

    fn render(&self, diagnostic: &Diagnostic) -> String {
        let diagnostics = slice::from_ref(diagnostic);
        render_diagnostics(&SourceMap::default(), diagnostics, self.print_options.color)
    }
}
