//! Inference and generalization of unsigned bindings.

use std::mem;

use super::{Checker, LetParts, Node, Type, codes};
use crate::types::RequireSignatures;

/// Result of checking the right-hand side of an unsigned `let` binding, before
/// signature-requirement diagnostics and generalization.
pub(in crate::types) struct UnsignedBody<'n> {
    pub ty: Type,
    pub runtime: bool,
    pub header: bool,
    pub errors: usize,
    pub redundant: Option<&'n Node>,
}

/// Generalization boundary marks captured before checking an unsigned body.
#[derive(Clone, Copy)]
pub(in crate::types) struct UnsignedMark {
    pub operands: (usize, usize),
    pub wanted: u32,
    pub check_mark: usize,
    pub pure_impls: usize,
}

impl Checker<'_> {
    pub(in crate::types) fn unsigned_mark(&self) -> UnsignedMark {
        UnsignedMark {
            operands: (self.cx.operators.len(), self.equalities.len()),
            wanted: self.wanted_mark(),
            check_mark: self.cx.ownership.checks.len(),
            pure_impls: self.typing.pending_pure_impls.len(),
        }
    }
    /// Whether an unsigned function named `name` (at the current lexical
    /// level, recursive iff `rec`) must carry a signature right above its
    /// `let`.
    pub(in crate::types) fn requires_signature(&self, name: &str, rec: bool) -> bool {
        match self.options.thresholds.require_signatures {
            RequireSignatures::All => self.store.level == 0 || rec,
            RequireSignatures::Exported => {
                self.store.level == 0
                    && (self.top.is_exported(name) || matches!(name, "main" | "tests"))
            }
        }
    }

    /// Checks the body of an unsigned `let` binding at `level + 1` without
    /// emitting missing-signature diagnostics or generalizing yet.
    pub(in crate::types) fn check_unsigned_body<'n>(
        &mut self,
        decl: &Node,
        parts: &LetParts<'n>,
        name: &str,
    ) -> UnsignedBody<'n> {
        let header = self.header_types(decl, parts, false);
        self.recursive_value(decl, parts, name);
        self.store.level += 1;
        let saved = mem::take(&mut self.cx.runtime);
        let perf_mark = self.cx.performed.len();
        let outer_at_once = mem::take(&mut self.cx.stage.storage.at_once);
        let outer_pending_at_once = mem::take(&mut self.cx.stage.storage.pending_at_once);
        let signed = mem::take(&mut self.gadt.signed);
        let errors = self.diagnostics.len();
        let mut redundant = None;
        let ty = match (parts.params.is_empty(), parts.header) {
            (false, _) => self.function(&parts.params, parts.body, None, decl),
            (true, Some(header)) => {
                let ty = self.annotation(header);
                if let Some(b) = parts.body
                    && self.check_exact(b, &ty)
                {
                    redundant = Some(header);
                }
                match parts.body {
                    Some(body) => self.storage_ascription(body, ty),
                    None => ty,
                }
            }
            (true, None) => parts.body.map_or(Type::Error, |b| self.infer(b)),
        };
        if parts.params.is_empty() && self.cx.stage.pure.is_some() {
            if self.cx.stage.storage.at_once {
                self.typing.storage_at_once.insert(decl.range());
            } else if !self.cx.stage.storage.pending_at_once.is_empty() {
                let pending = mem::take(&mut self.cx.stage.storage.pending_at_once);
                self.typing
                    .pending_widened_at_once
                    .push((decl.range(), pending));
            }
        }
        self.cx.stage.storage.at_once = outer_at_once;
        self.cx.stage.storage.pending_at_once = outer_pending_at_once;
        let raw_runtime = mem::replace(&mut self.cx.runtime, saved);
        let performed = self.cx.performed.split_off(perf_mark);
        let runtime = self.has_impure_effects(&performed);
        self.gadt.signed = signed;
        self.store.level -= 1;
        if parts.params.is_empty() && self.store.level > 0 {
            self.cx.runtime |= raw_runtime;
            self.cx.performed.extend(performed);
        }
        UnsignedBody {
            ty,
            runtime,
            header,
            errors,
            redundant,
        }
    }

    /// Emits `FLICK-T005`, `FLICK-T004`, or redundant-annotation diagnostics
    /// for an unsigned binding and returns whether the binding must stay
    /// monomorphic because it required a signature.
    pub(in crate::types) fn check_unsigned_signature(
        &mut self,
        decl: &Node,
        parts: &LetParts,
        name: &str,
        checked: &UnsignedBody<'_>,
    ) -> bool {
        let function = parts.is_function();
        let is_fun = matches!(self.whnf(&checked.ty), Type::Fun { .. });
        let generated = self.span(decl).start >= self.generated;
        let has_native = decl.nodes().any(|n| n.kind == super::K::NativeOverride);
        let needs_sig = !generated && self.requires_signature(name, parts.rec);
        let signed = checked.header || !needs_sig;
        if let (true, Some(written), true) = (is_fun, parts.header, parts.params.is_empty()) {
            let written = self.text_of(written);
            self.error(
                codes::T005,
                self.span(decl),
                format!(
                    "write the type of function `{name}` as a signature above the `let`: `{name} : {written}`"
                ),
            );
        } else if (function || is_fun) && !signed && !has_native {
            // the suggestion shows the rows the body needs, not their unknowns;
            // only this binding's own: an enclosing row still gathers its calls
            self.close_rows_above(Some(self.store.level));
            self.missing_signature(name, &checked.ty, self.span(decl), checked.errors);
        } else {
            if (function || is_fun) && self.store.level == 0 {
                // close an inferred private top-level function's own stage rows
                // so it gets its minimal rows rather than spurious tail vars
                self.close_rows_above(Some(self.store.level));
            }
            if let Some(header) = checked.redundant {
                self.redundant_annotation(decl, parts, header);
            }
        }
        function && needs_sig
    }

    pub(in crate::types) fn finish_unsigned(
        &mut self,
        decl: &Node,
        parts: &LetParts,
        name: &str,
        checked: UnsignedBody<'_>,
        mark: UnsignedMark,
    ) -> Type {
        let mono_for_sig = self.check_unsigned_signature(decl, parts, name, &checked);
        let UnsignedBody { ty, runtime, .. } = checked;
        // a type in a GADT branch may hold by its equalities only. An unsigned
        // function whose signature is not required generalizes; one that needs
        // a signature keeps the single type its uses give it.
        if runtime
            || mono_for_sig
            || !self.store.equalities.is_empty()
            || !self.store.row_equalities.is_empty()
        {
            self.store.lower(&ty);
            ty
        } else {
            // a local cell's uses, all in sight, decide its one type
            if self.store.level > 0 {
                self.lower_cells(&ty);
            }
            if !parts.is_function() && !matches!(self.whnf(&ty), Type::Fun { .. }) {
                self.keep_pure_impl_rows(mark.pure_impls);
            }
            let prev_in_body = mem::replace(&mut self.cx.ownership.in_body, true);
            let ty = self.generalize_since(&ty, mark.operands, mark.wanted, mark.check_mark);
            self.cx.ownership.in_body = prev_in_body;
            // an annotation was checked as the value's type already
            if let (None, Some(body)) = (parts.header, parts.body) {
                self.polymorphic_cell(Some(name), &ty, self.span(body));
            }
            ty
        }
    }

    pub fn unsigned(&mut self, decl: &Node, parts: &LetParts, name: &str) -> Type {
        // the operators before the binding hold none of its variables
        let mark = self.unsigned_mark();
        let checked = self.check_unsigned_body(decl, parts, name);
        self.finish_unsigned(decl, parts, name, checked, mark)
    }
}
