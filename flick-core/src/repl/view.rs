//! Non-committing phrase checking for REPL code views (`:js`, `:go`, `:lua`, `:ir`, `:bc`).
//!
//! Compiles a phrase into a deterministic synthetic module (`Repl.View`) against
//! all earlier session phrases without mutating session state, scope, or the
//! shared module cache.

use std::path::Path;

use super::analysis::inspect_task;
use super::let_bang::{has_top_let_bang, is_internal_binding};
use super::project_load::SessionHost;
use super::render::{Layout, Space, starts_declaration};
use super::{PhraseOwn, Session};
use crate::diagnostics::{Diagnostic, Severity};
use crate::iface::Namespace;
use crate::project::{Compilation, ModuleCache, TargetOverride, compile_for, compile_with};
use crate::source::FileId;
use crate::syntax::parse_repl_phrase;

/// Synthetic module name used for all REPL code-view compilations.
pub const VIEW_MODULE: &str = "Repl.View";

/// Result of checking a phrase for code inspection without committing it to the session.
pub struct CheckedView {
    /// Synthetic module name (`"Repl.View"`).
    pub module: String,
    /// The checked and lowered phrase module together with every module it imports.
    pub compilation: Compilation,
    /// Whether the phrase was an expression (bound to `it`), rather than declarations.
    pub expression: bool,
    /// Value entry bindings defined by the phrase module (e.g. `["it"]` for expressions).
    pub entry_names: Vec<String>,
    /// Whether an expression phrase has an `Eff` task type.
    pub is_task: bool,
    /// Virtual input file id for rendering placed diagnostics.
    pub input: FileId,
}

impl Session {
    /// Checks and lowers `input` into a temporary module `Repl.View` against
    /// earlier phrases without committing any state to the session.
    ///
    /// When `target_override` is `Some`, checking uses that target configuration
    /// instead of the session's active target. Compilation always runs with a
    /// fresh local [`ModuleCache`] so the session's own cache is untouched.
    ///
    /// # Errors
    /// Returns diagnostics placed into the virtual view input when parsing or
    /// typechecking fails.
    pub fn check_view(
        &mut self,
        input: &str,
        target_override: Option<&TargetOverride>,
    ) -> Result<CheckedView, Vec<Diagnostic>> {
        let qid = self.next_query_id();
        let path = self.repl_module_path(VIEW_MODULE);
        let file = self.sources.add(format!("<repl:view:{qid}>"), input);
        let parsed = parse_repl_phrase(input, file);
        if has_top_let_bang(&parsed.tree) {
            return Err(vec![self.input_error(
                file,
                "`let!` bindings cannot be inspected as standalone code views".to_owned(),
            )]);
        }
        let expression = !parsed.diagnostics.is_empty() && !starts_declaration(input, file);
        let PhraseOwn { imports, own, .. } = self.phrase_own(&parsed.tree, input, file, expression);
        let again: Vec<String> = imports.iter().map(|i| i.module.clone()).collect();
        let head = format!(
            "module {VIEW_MODULE} exposing (..)\n{}",
            self.scope_imports(&own, &again)
        );
        let previous_it = self
            .scope
            .names
            .get(&(Space::Value, "it".to_owned()))
            .map(|(_, m)| m.clone());
        let initial_layout = if expression {
            Layout::expression(&head, input, previous_it.as_deref())
        } else {
            Layout::declarations(&head, input)
        };

        let mut cache = ModuleCache::default();
        let (mut layout, mut diagnostics, mut compilation) =
            self.check_view_and_sign(&path, initial_layout, target_override, &mut cache);
        if expression && self.has_pure_init_error(&path, &diagnostics) {
            let task_layout = Layout::task_expression(&head, input, previous_it.as_deref());
            (layout, diagnostics, compilation) =
                self.check_view_and_sign(&path, task_layout, target_override, &mut cache);
        }
        let mut placed = self.place(diagnostics, &path, &layout, file);
        self.attach_definition_labels(&mut placed, input, file, expression);
        self.files.remove(&path);
        if placed.iter().any(|d| d.severity == Severity::Error) {
            return Err(placed);
        }

        let value_type = if expression {
            Self::binding_scheme(&compilation, VIEW_MODULE, "it")
        } else {
            None
        };
        let is_task = value_type
            .as_ref()
            .and_then(|ty| inspect_task(ty, &self.handled_effects, &self.provided_services))
            .is_some();
        let entry_names = if expression {
            vec!["it".to_owned()]
        } else {
            view_value_entries(&compilation)
        };

        Ok(CheckedView {
            module: VIEW_MODULE.to_owned(),
            compilation,
            expression,
            entry_names,
            is_task,
            input: file,
        })
    }

    fn check_view_and_sign(
        &mut self,
        path: &Path,
        mut layout: Layout,
        target_override: Option<&TargetOverride>,
        cache: &mut ModuleCache,
    ) -> (Layout, Vec<Diagnostic>, Compilation) {
        let (mut diagnostics, mut compilation) =
            self.check_view_once(path, &layout.text, target_override, cache);
        if let Some(signed) = self.signed(&layout, path, &diagnostics) {
            layout = signed;
            (diagnostics, compilation) =
                self.check_view_once(path, &layout.text, target_override, cache);
        }
        (layout, diagnostics, compilation)
    }

    fn check_view_once(
        &mut self,
        path: &Path,
        text: &str,
        target_override: Option<&TargetOverride>,
        cache: &mut ModuleCache,
    ) -> (Vec<Diagnostic>, Compilation) {
        self.files.insert(path.to_owned(), text.to_owned());
        let mut roots = vec![path.to_owned()];
        for extra in self.tracked_roots() {
            if !roots.contains(&extra) {
                roots.push(extra);
            }
        }
        let host = SessionHost {
            files: &self.files,
            pinned: Some(&self.pinned_modules),
            source_root: self.project.source_root(),
            external: self.external_host.as_deref(),
        };
        let effective_owned = match target_override {
            Some(ov) => {
                let mut cloned = ov.clone();
                if cloned.repl_private_access.is_empty() {
                    cloned.repl_private_access.clone_from(&self.focused_phrases);
                    if let Some(focus) = &self.active_module {
                        cloned
                            .repl_private_access
                            .insert(VIEW_MODULE.to_owned(), focus.clone());
                    }
                }
                Some(cloned)
            }
            None => self.effective_target(Some(VIEW_MODULE)),
        };
        let (diagnostics, compilation, _) = if let Some(target) = effective_owned.as_ref() {
            compile_for(
                &host,
                &mut self.sources,
                Some(&self.project),
                &roots,
                None,
                Some(target),
                Some(cache),
            )
        } else {
            compile_with(
                &host,
                &mut self.sources,
                Some(&self.project),
                &roots,
                None,
                None,
                Some(cache),
            )
        };
        (diagnostics, compilation)
    }
}

fn view_value_entries(compilation: &Compilation) -> Vec<String> {
    let Some(module) = compilation.modules.iter().find(|m| m.name == VIEW_MODULE) else {
        return Vec::new();
    };
    module
        .interface
        .exports
        .iter()
        .filter(|e| e.entity.namespace == Namespace::Value && !is_internal_binding(&e.entity.name))
        .map(|e| e.entity.name.clone())
        .collect()
}
