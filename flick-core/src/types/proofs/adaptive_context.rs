//! Contextual adaptation hooks for unresolved proof-adaptive reads (`xs[i]`)
//! in syntactic forms that inspect the operand's head type before scope end:
//! postfix `?`, plain field access `.field`, chained indexing `xs[i][j]`,
//! and function application `fns[i] arg`.

use super::Checker;
use super::formula::Atom;
use super::logic::Formula;
use crate::types::lang::Lang;
use crate::types::ty::Type;

impl Checker<'_> {
    /// Finds an unresolved adaptive read whose result meta root matches `ty`.
    fn find_adaptive_read(&self, ty: &Type) -> Option<usize> {
        if self.proofs.adaptive_reads.is_empty() {
            return None;
        }
        let root = self.whnf(ty).inference_meta_root()?;
        self.proofs
            .adaptive_reads
            .iter()
            .rposition(|ar| self.whnf(&ar.result_ty).inference_meta_root() == Some(root))
    }

    /// Adapts a bare adaptive-read meta used as the operand of postfix `?`.
    pub(in crate::types) fn adapt_question_operand(&mut self, ty: &Type) {
        let Some(idx) = self.find_adaptive_read(ty) else {
            return;
        };
        let elem_ty = self.proofs.adaptive_reads[idx].elem_ty.clone();
        let option_ty = self.proofs.adaptive_reads[idx].option_ty.clone();
        let elem_head = self.whnf(&elem_ty).spine().0.clone();
        let target = if elem_head.is_lang(Lang::Result) {
            let returns_option = self
                .cx
                .stage
                .returns
                .as_ref()
                .is_some_and(|r| self.whnf_captured(r).0.spine().0.is_lang(Lang::Option));
            if returns_option && (self.cx.stage.pure.is_some() || self.cx.stage.only_sync.is_some())
            {
                option_ty
            } else {
                elem_ty
            }
        } else if elem_head.is_lang(Lang::Option) && self.try_prove_adaptive_now(idx) {
            elem_ty
        } else {
            option_ty
        };
        let _ = self.unify(ty, &target);
    }

    /// Adapts a bare adaptive-read meta used as the receiver of a plain `.field`
    /// access: `Option` has no fields, so record/storage elements commit early.
    pub(in crate::types) fn adapt_field_receiver(&mut self, ty: &Type) {
        let Some(idx) = self.find_adaptive_read(ty) else {
            return;
        };
        let elem_ty = self.proofs.adaptive_reads[idx].elem_ty.clone();
        if self.storage_shape(&elem_ty).is_some()
            || matches!(self.whnf_captured(&elem_ty).0, Type::Record(_))
        {
            let _ = self.unify(ty, &elem_ty);
        }
    }

    /// Adapts a bare adaptive-read meta used as the container of chained
    /// indexing (`matrix[i][j]`): `Option` has no `Index` instance.
    pub(in crate::types) fn adapt_index_container(&mut self, ty: &Type) {
        let Some(idx) = self.find_adaptive_read(ty) else {
            return;
        };
        let elem_ty = self.proofs.adaptive_reads[idx].elem_ty.clone();
        let elem_whnf = self.whnf(&elem_ty);
        if matches!(elem_whnf, Type::Meta(_) | Type::Error) {
            return;
        }
        let class = Type::lang(Lang::Index);
        let givens = self.closure(&self.classes.givens);
        let indexable = self
            .project_constraint(&class, &elem_whnf, &givens)
            .is_some()
            || {
                let canonical = self.canon(&elem_whnf);
                self.project_constraint(&class, &canonical, &givens)
                    .is_some()
            };
        if indexable {
            let _ = self.unify(ty, &elem_ty);
        }
    }

    /// Adapts a bare adaptive-read meta called as a function (`fns[i] x`):
    /// `Option` is not callable, so function elements commit early.
    pub(in crate::types) fn adapt_callable(&mut self, ty: &Type) -> bool {
        let Some(idx) = self.find_adaptive_read(ty) else {
            return false;
        };
        let elem_ty = self.proofs.adaptive_reads[idx].elem_ty.clone();
        let elem_whnf = self.whnf(&elem_ty);
        if matches!(elem_whnf, Type::Fun { .. }) || self.once_parts(&elem_whnf).is_some() {
            let _ = self.unify(ty, &elem_ty);
            true
        } else {
            false
        }
    }

    /// Best-effort immediate proof check for straight-line `List (Option a)`
    /// reads used directly with postfix `?`.
    fn try_prove_adaptive_now(&mut self, idx: usize) -> bool {
        if !self.proofs.adaptive_reads[idx]
            .read
            .enclosing_loops
            .is_empty()
        {
            return false;
        }
        self.note_concrete_proof_ops();
        self.proofs.given = self.typing.dictionary_sites();
        let summaries: Vec<Option<Formula<Atom>>> = (0..self.proofs.contracts.len())
            .map(|i| self.check_summary(i))
            .collect();
        let read = self.proofs.adaptive_reads[idx].read.clone();
        self.check_read_proof(&read, &summaries, &[]).is_ok()
    }
}
