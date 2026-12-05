//! Non-committing phrase checking for REPL code views (`:js`, `:go`, `:ir`, `:bc`).
//!
//! Compiles a phrase into a deterministic synthetic module (`Repl.View`) against
//! all earlier session phrases without mutating session state, scope, or the
//! shared module cache.

use super::analysis::inspect_task;
use super::let_bang::{has_top_let_bang, is_internal_binding};
use super::render::starts_declaration;
use super::{PhraseOwn, Session};
use crate::diagnostics::Diagnostic;
use crate::iface::Namespace;
use crate::project::{Compilation, ModuleCache, TargetOverride};
use crate::source::FileId;
use crate::syntax::parse_repl_phrase;
use crate::types::{Type, show_signature};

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
    /// Formatted phrase type or value-binding signatures for display headers.
    pub signature: Option<String>,
    /// The checked type of an expression phrase's `it`.
    pub value_type: Option<Type>,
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
        let mut cache = ModuleCache::default();
        let (_, _, compilation) = self.check_phrase_inner(
            VIEW_MODULE,
            &path,
            file,
            input,
            expression,
            &imports,
            &own,
            target_override,
            Some(&mut cache),
        )?;
        self.files.remove(&path);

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
        let signature = if expression {
            value_type.as_ref().map(show_signature)
        } else {
            let lines: Vec<String> = entry_names
                .iter()
                .filter_map(|name| {
                    let ty = Self::binding_scheme(&compilation, VIEW_MODULE, name)?;
                    Some(format!("{name} : {}", show_signature(&ty)))
                })
                .collect();
            (!lines.is_empty()).then(|| lines.join("\n"))
        };

        Ok(CheckedView {
            module: VIEW_MODULE.to_owned(),
            compilation,
            expression,
            entry_names,
            is_task,
            signature,
            value_type,
            input: file,
        })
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
