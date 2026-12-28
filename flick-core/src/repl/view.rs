//! Non-committing phrase checking for REPL code views (`:js`, `:go`, `:ir`, `:bc`).
//!
//! Compiles a phrase into a deterministic synthetic module (`Repl.View`) against
//! all earlier session phrases without mutating session state, scope, or the
//! shared module cache.

use std::collections::BTreeSet;

use super::analysis::inspect_task;
use super::deps::{each_reference, item_names};
use super::let_bang::{has_top_let_bang, is_internal_binding};
use super::render::{Layout, Space, is_expression_phrase, starts_declaration};
use super::{PhraseOwn, Session};
use crate::diagnostics::{Diagnostic, Severity};
use crate::iface::Namespace;
use crate::ir::Item;
use crate::project::{Compilation, ModuleCache, TargetOverride, normalize};
use crate::source::FileId;
use crate::syntax::parse_repl_phrase;
use crate::types::lang::Lang;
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
        let expression = is_expression_phrase(&parsed, input, file);
        let PhraseOwn { imports, own, .. } = self.phrase_own(&parsed.tree, input, file, expression);
        let mut cache = ModuleCache::default();
        let (_, extras, _, compilation) = self.check_phrase_inner(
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
        for extra in &extras {
            self.files.remove(&normalize(&extra.path));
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

    /// Checks a user expression evaluated while paused at a debugger breakpoint,
    /// wrapping `input` in generated `prefix` / `suffix` lambda syntax so
    /// diagnostics map exclusively onto the raw `input` and synthetic unused
    /// frame-parameter warnings (`FLICK-R013`) are dropped.
    ///
    /// # Errors
    /// Returns placed diagnostics when `input` is a declaration or fails
    /// parsing/typechecking.
    pub fn check_frame_expression(
        &mut self,
        prefix: &str,
        input: &str,
        suffix: &str,
    ) -> Result<CheckedView, Vec<Diagnostic>> {
        let qid = self.next_query_id();
        let path = self.repl_module_path(VIEW_MODULE);
        let file = self.sources.add(format!("<repl:view:{qid}>"), input);
        let parsed = parse_repl_phrase(input, file);
        if !input.trim().is_empty()
            && (has_top_let_bang(&parsed.tree)
                || parsed.diagnostics.is_empty()
                || starts_declaration(input, file))
        {
            return Err(vec![
                self.input_error(
                    file,
                    "cannot evaluate declarations while paused at a breakpoint; pass an expression"
                        .to_owned(),
                ),
            ]);
        }

        let mut own = BTreeSet::new();
        own.insert((Space::Value, "it".to_owned()));
        let head = format!(
            "module {VIEW_MODULE} exposing (..)\n{}",
            self.scope_imports(&own, &[])
        );
        let previous_it = self
            .scope
            .names
            .get(&(Space::Value, "it".to_owned()))
            .map(|(_, m)| m.clone());
        let initial_layout =
            Layout::frame_expression(&head, prefix, input, suffix, previous_it.as_deref());
        let mut cache = ModuleCache::default();
        let (layout, diagnostics, compilation) =
            self.check_and_sign_with(&path, initial_layout, None, Some(&mut cache));
        let mut placed = self.place(diagnostics, &path, &layout, file);
        self.files.remove(&path);
        self.attach_definition_labels(&mut placed, input, file, true);
        if placed.iter().any(|d| d.severity == Severity::Error) {
            return Err(placed);
        }

        let value_type = Self::binding_scheme(&compilation, VIEW_MODULE, "it");
        let signature = value_type.as_ref().map(show_signature);
        Ok(CheckedView {
            module: VIEW_MODULE.to_owned(),
            compilation,
            expression: true,
            entry_names: vec!["it".to_owned()],
            is_task: false,
            signature,
            value_type,
            input: file,
        })
    }
}

impl Session {
    /// Why `:watch` refuses `view`, decided before anything runs: a watch is
    /// a pure value of project code, so a fresh process on the same sources
    /// computes the same result.
    #[must_use]
    pub fn watch_refusal(&self, view: &CheckedView) -> Option<String> {
        if !view.expression {
            return Some("`:watch` takes an expression, not a declaration".to_owned());
        }
        Self::value_refusal(
            &view.compilation,
            None,
            view.value_type.as_ref(),
            view.signature.as_deref(),
            view.is_task,
        )
    }

    /// Why the value of `entry` (every binding of the view module when
    /// `None`) cannot be watched.
    pub(super) fn value_refusal(
        compilation: &Compilation,
        entry: Option<&str>,
        value_type: Option<&Type>,
        signature: Option<&str>,
        is_task: bool,
    ) -> Option<String> {
        if let Some((module, name)) = session_reference(compilation, entry) {
            let mutable = Self::binding_scheme(compilation, &module, &name)
                .is_some_and(|ty| holds(&ty, Lang::Ref));
            let what = if mutable {
                "is a live mutable value of this session"
            } else {
                "is a value of this session"
            };
            return Some(format!(
                "`{name}` ({module}) {what}: a watch sees only project code"
            ));
        }
        let ty = value_type?;
        let shown = signature.unwrap_or_default();
        if ty
            .contains(&mut |t| matches!(t, Type::Con { module, .. } if module.starts_with("Repl.")))
        {
            return Some(format!(
                "its type `{shown}` is declared in this session: a watch sees only project code"
            ));
        }
        let reason = if is_task || holds(ty, Lang::Eff) {
            "runs or holds effects"
        } else if ty.contains(&mut |t| {
            matches!(
                t,
                Type::Fun {
                    effects: Some(_),
                    ..
                }
            )
        }) {
            "has an effect row (`->{…}`)"
        } else if holds(ty, Lang::Ref) {
            "holds a mutable `Ref`"
        } else {
            return None;
        };
        Some(format!(
            "its type `{shown}` {reason}: a watch must be a pure value"
        ))
    }
}

/// Whether `ty` mentions the type constructor `item` anywhere inside.
fn holds(ty: &Type, item: Lang) -> bool {
    ty.contains(&mut |t| t.is_lang(item))
}

/// The items of the view module that `entry` reaches, its own first; every
/// item when `entry` is `None`.
pub(super) fn view_items<'a>(compilation: &'a Compilation, entry: Option<&str>) -> Vec<&'a Item> {
    let Some(module) = compilation.modules.iter().find(|m| m.name == VIEW_MODULE) else {
        return Vec::new();
    };
    let Some(entry) = entry else {
        return module.ir.items.iter().collect();
    };
    let mut todo = vec![entry.to_owned()];
    let mut seen = BTreeSet::new();
    let mut items = Vec::new();
    while let Some(name) = todo.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        for item in (module.ir.items.iter()).filter(|item| item_names(item).contains(&name)) {
            each_reference(item, &mut |_, module, name| {
                if module == VIEW_MODULE {
                    todo.push(name.to_owned());
                }
            });
            items.push(item);
        }
    }
    items
}

/// The first session value (a phrase binding, `it` or an instance) that
/// `entry` names, as module and name.
fn session_reference(compilation: &Compilation, entry: Option<&str>) -> Option<(String, String)> {
    let mut found = None;
    for item in view_items(compilation, entry) {
        each_reference(item, &mut |_, module, name| {
            if found.is_none() && module.starts_with("Repl.") && module != VIEW_MODULE {
                found = Some((module.to_owned(), name.to_owned()));
            }
        });
    }
    found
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
