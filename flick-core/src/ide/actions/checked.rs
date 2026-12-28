//! Validate source edits in the current module's interface environment.
use std::sync::Arc;

use super::super::Ide;
use crate::diagnostics::{Diagnostic, Edit, Severity, apply_fixes, codes};
use crate::source::{FileId, Span};
use crate::types::{self, STD_PRELUDE, Watched};
use crate::{resolve, syntax};

impl Ide<'_> {
    /// Re-parses, resolves and typechecks `candidate` in the current project's
    /// interface environment. Returns `true` when it produces no errors (and,
    /// when `forbid_unreachable_in` is set, no `FLICK-T010` warnings in that range).
    pub(super) fn candidate_checks(
        &self,
        file: FileId,
        candidate: &str,
        forbid_unreachable_in: Option<(u32, u32)>,
    ) -> bool {
        self.check_edit(file, candidate, &mut |d| {
            d.severity != Severity::Error
                && !(d.code == codes::T010
                    && forbid_unreachable_in.is_some_and(|(from, to)| {
                        d.span
                            .is_some_and(|s| s.file == file && from <= s.start && s.end <= to)
                    }))
        })
    }

    /// Recheck a quick fix in an unfinished document. The target must be
    /// resolved and no new errors or unreachable arms may appear. Edits are
    /// disjoint and in source order, so we can map unchanged spans back.
    pub(super) fn checked_fix(&self, file: FileId, edits: &[Edit], target: Span) -> bool {
        let candidate = apply_fixes(self.text(file), vec![edits]);
        self.check_edit(file, &candidate, &mut |d| {
            if d.severity != Severity::Error && d.code != codes::T010 {
                return true;
            }
            let Some(site) = d.span.and_then(|span| original_site(span, edits)) else {
                return false;
            };
            site != target
                && self.analysis.diagnostics.iter().any(|old| {
                    old.code == d.code && old.span == Some(site) && old.message == d.message
                })
        })
    }

    /// Check the entire candidate, allowing the caller to identify diagnostics
    /// already present in an unfinished document.
    pub(super) fn check_edit(
        &self,
        file: FileId,
        candidate: &str,
        accepts: &mut dyn FnMut(&Diagnostic) -> bool,
    ) -> bool {
        self.check_with_short_functions(file, candidate, types::ShortFunctions::Off, accepts)
    }

    /// Some actions create new declarations. Ask for the compiler's
    /// canonical spelling of just those declarations when generating them.
    pub(super) fn check_with_short_functions(
        &self,
        file: FileId,
        candidate: &str,
        short_functions: types::ShortFunctions,
        accepts: &mut dyn FnMut(&Diagnostic) -> bool,
    ) -> bool {
        let Some(m) = self.module(file) else {
            return false;
        };
        let parsed = syntax::parse(candidate, file);
        if parsed.diagnostics.iter().any(|d| !accepts(d)) {
            return false;
        }
        // Re-parsing recovers only written imports. Keep the project's package
        // selection and implicit qualifiers such as `Int` from Std.Prelude.
        let mut syntax = Arc::unwrap_or_clone(m.syntax_of(&parsed.tree, candidate));
        syntax.packages.clone_from(&m.packages);
        for name in &m.implicit {
            syntax.import_implicitly(name, file);
        }
        let module = resolve::Module {
            name: &m.name,
            file,
            text: candidate,
            tree: &parsed.tree,
            syntax: &syntax,
            generated: resolve::NO_GENERATED,
        };
        let imported = |name: &str| {
            self.interface(name)
                .or_else(|| (name == STD_PRELUDE).then(types::std_prelude).flatten())
                .cloned()
        };
        let (mut interface, resolved) = resolve::resolve(&module, &imported);
        if resolved.iter().any(|d| !accepts(d)) {
            return false;
        }
        let local = |_: &str| true;
        let options = types::Options {
            local: &local,
            limits: types::Limits::default(),
            no_let_assert: false,
            thresholds: types::Thresholds {
                short_functions,
                ..types::Thresholds::default()
            },
            watched: Watched::none(),
            stages_by_class: false,
            foreign_backend: &self.analysis.foreign_backend,
            validate_foreign_metadata: true,
            native_overrides: None,
            plugin_attributes: &self.analysis.plugin_attributes,
        };
        let diagnostics = types::check(
            &module,
            &imported,
            types::builtins(),
            options,
            &mut interface,
        );
        diagnostics.iter().all(accepts)
    }
}

/// Translate a diagnostic on unchanged text back to its original location.
pub(super) fn original_site(span: Span, edits: &[Edit]) -> Option<Span> {
    let (mut original, mut rewritten) = (0, 0);
    for edit in edits {
        let unchanged = edit.span.start - original;
        if span.end <= rewritten + unchanged {
            break;
        }
        rewritten += unchanged;
        let next = rewritten + super::to_u32(edit.replacement.len());
        if span.start < next {
            return None;
        }
        original = edit.span.end;
        rewritten = next;
    }
    Some(Span::new(
        span.file,
        original + (span.start - rewritten),
        original + (span.end - rewritten),
    ))
}
