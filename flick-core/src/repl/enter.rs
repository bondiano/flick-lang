//! Entering, checking, committing, and rolling back REPL phrases on [`Session`].

use std::path::Path;

use super::analysis::inspect_task;
use super::check::PhraseOwn;
use super::errors::collect_def_spans;
use super::let_bang::has_top_let_bang;
use super::phrase_log::classify_declaration_kind;
use super::render::{Space, is_expression_phrase};
use super::{Accepted, Session, SessionPhraseKind};
use crate::diagnostics::{Diagnostic, Severity};
use crate::source::FileId;
use crate::syntax::kind::SyntaxKind;
use crate::syntax::{Parse, parse_repl_phrase};
use crate::types::Type;

impl Session {
    /// The type of the newest value `name`.
    pub fn value(&self, name: &str) -> Option<&Type> {
        let (phrase, _) = self.scope.names.get(&(Space::Value, name.to_owned()))?;
        (self.phrases[*phrase].names.iter())
            .find(|e| e.entity.name == name && Space::of(e.entity.namespace) == Space::Value)?
            .scheme
            .as_ref()
    }

    /// Reverts the most recently accepted phrase or session command, restoring
    /// `phrases`, `scope`, `files`, and installed effect/service records.
    pub fn rollback_last(&mut self) -> bool {
        let Some(undo) = self.undo_stack.pop() else {
            return false;
        };
        self.files.remove(&undo.path);
        for extra_path in &undo.extra_paths {
            self.files.remove(extra_path);
        }
        if let Some(mod_file) = undo.mod_file {
            self.module_layouts.remove(&mod_file);
        }
        for extra_file in &undo.extra_mod_files {
            self.module_layouts.remove(extra_file);
        }
        if let Some(popped) = self.phrases.pop() {
            self.focused_phrases.remove(&popped.module);
            self.forget_redefinitions(&popped.module);
        }
        self.scope = undo.prev_scope;
        self.handled_effects.truncate(undo.prev_handled_len);
        self.provided_services.truncate(undo.prev_provided_len);
        self.phrase_log.truncate(undo.prev_phrase_log_len);
        self.lost_bindings = undo.prev_lost_bindings;
        self.lost_modules = undo.prev_lost_modules;
        self.lost_only_modules = undo.prev_lost_only_modules;
        self.clear_failed();
        true
    }

    fn try_record_holes(
        &mut self,
        input: &str,
        file: FileId,
        expression: bool,
        module: &str,
        path: &Path,
    ) -> Option<Vec<Diagnostic>> {
        let holes = self.check_expression_holes(input, file, expression, module, path)?;
        self.record_failed(input, file, &holes);
        Some(holes)
    }

    fn enter_parsed_let_bang(
        &mut self,
        module: String,
        path: &Path,
        file: FileId,
        input: &str,
        parsed: &Parse,
    ) -> Result<Accepted<'_>, Vec<Diagnostic>> {
        if parsed
            .diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
        {
            self.record_failed(input, file, &parsed.diagnostics);
            return Err(parsed.diagnostics.clone());
        }
        if let Some(holes) = self.try_record_holes(input, file, false, &module, path) {
            return Err(holes);
        }
        self.enter_let_bang(module, path, file, input, &parsed.tree)
    }

    /// Checks and lowers `input` against the earlier phrases. On success it
    /// is the newest phrase; its errors are placed in `input`.
    pub fn enter(&mut self, input: &str) -> Result<Accepted<'_>, Vec<Diagnostic>> {
        let n = self.next_phrase_number();
        let module = format!("Repl.P{n}");
        let path = self.repl_module_path(&module);
        let file = self.sources.add(format!("<repl:{n}>"), input);
        let parsed = parse_repl_phrase(input, file);
        if has_top_let_bang(&parsed.tree) {
            return self.enter_parsed_let_bang(module, &path, file, input, &parsed);
        }
        let expression = is_expression_phrase(&parsed, input, file);
        let signed_decl =
            !expression && parsed.tree.nodes().any(|n| n.kind == SyntaxKind::Signature);
        if !signed_decl
            && let Some(holes) = self.try_record_holes(input, file, expression, &module, &path)
        {
            return Err(holes);
        }
        let PhraseOwn {
            imports,
            own,
            brought,
        } = self.phrase_own(&parsed.tree, input, file, expression);
        let (layout, extras, placed, mut compilation) = match self
            .check_phrase(&module, &path, file, input, expression, &imports, &own)
        {
            Ok(ok) => ok,
            Err(placed) => {
                if signed_decl
                    && let Some(holes) = self.try_record_holes(input, file, false, &module, &path)
                {
                    return Err(holes);
                }
                return Err(placed);
            }
        };
        let value_type = expression
            .then(|| Self::binding_scheme(&compilation, &module, "it"))
            .flatten();
        let (is_task, ok_type, err_type, effects, all_effects) = match value_type
            .as_ref()
            .and_then(|ty| inspect_task(ty, &self.handled_effects, &self.provided_services))
        {
            Some(info) => (
                true,
                Some(info.ok_type),
                info.err_type,
                info.effects,
                info.all_effects,
            ),
            None => (false, None, None, Vec::new(), Vec::new()),
        };
        let show_fn = if expression {
            let display_ty = if is_task {
                ok_type.as_ref().or(value_type.as_ref())
            } else {
                value_type.as_ref()
            };
            self.try_compile_explicit_show(
                &path,
                &module,
                &layout,
                display_ty,
                is_task,
                &mut compilation,
            )
        } else {
            None
        };
        let def_spans = collect_def_spans(&parsed.tree, input, file, expression);
        let log_kind = if expression {
            SessionPhraseKind::Expression
        } else {
            classify_declaration_kind(&parsed.tree, input, file, &imports)
        };
        let log_module = module.clone();
        self.commit_phrase(
            &path,
            module,
            file,
            &layout,
            &extras,
            &compilation,
            &imports,
            brought,
            def_spans,
        );
        self.push_phrase_log(log_module, log_kind, input.to_owned(), Vec::new());
        Ok(Accepted {
            phrase: self.phrases.last().expect("the phrase just entered"),
            compilation,
            diagnostics: placed,
            expression,
            value_type,
            effects,
            all_effects,
            is_task,
            ok_type,
            err_type,
            show_fn,
            let_bang: None,
        })
    }
}
