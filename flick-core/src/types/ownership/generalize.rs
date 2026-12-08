//! Ownership absorption and discharge during let-generalization.

use super::{OwnershipCheck, ResumeViolation};
use crate::types::Checker;
use crate::types::classes::Outcome;
use crate::types::classes::ownership::{binder_implicit_constraints, kind_supports_ownership};
use crate::types::lang::{self, Lang};
use crate::types::local_storage::slot_parts;
use crate::types::ty::{Binder, Ownership, Type};

impl Checker<'_> {
    /// Combines pending `Dup`/`Discard` class constraints and ownership usage
    /// checks for `metas` before they are bound to `Var`s.
    pub(in crate::types) fn absorb_all_ownership(
        &mut self,
        metas: &[u32],
        vars: &mut [Binder],
        wanted_mark: u32,
        check_mark: usize,
    ) -> Vec<Type> {
        let (mut needs_dup, mut needs_discard, mut compound) =
            self.absorb_generalized_ownership(metas, wanted_mark);
        self.absorb_ownership_checks(
            metas,
            vars,
            check_mark,
            &mut needs_dup,
            &mut needs_discard,
            &mut compound,
        );
        compound
    }

    fn absorb_ownership_checks(
        &mut self,
        metas: &[u32],
        vars: &mut [Binder],
        check_mark: usize,
        needs_dup: &mut [bool],
        needs_discard: &mut [bool],
        compound: &mut Vec<Type>,
    ) {
        if lang::module_of(Lang::Dup).is_none() && lang::module_of(Lang::Discard).is_none() {
            return;
        }
        let mut keep = Vec::new();
        let tail: Vec<OwnershipCheck> = self.cx.ownership.checks.drain(check_mark..).collect();
        for check in tail {
            let (ty, class) = match &check {
                OwnershipCheck::UseAfterMove { ty, .. }
                | OwnershipCheck::OnceClosureAsReusable { ty, .. }
                | OwnershipCheck::SharedStorageRead { ty, .. } => (ty, Lang::Dup),
                OwnershipCheck::UnconsumedLinear { ty, .. } => (ty, Lang::Discard),
                OwnershipCheck::ContinuationViolation { ty, kind, .. } => (
                    ty,
                    match kind {
                        ResumeViolation::DuplicateResume(..) => Lang::Dup,
                        ResumeViolation::DropResume | ResumeViolation::AbortLive => Lang::Discard,
                    },
                ),
            };
            let zonked = self.zonk(ty);
            let mut arg_metas = Vec::new();
            zonked.visit(&mut |t| {
                if let Some(m) = t.inference_meta_root()
                    && !self.store.is_capture_row(m)
                    && !arg_metas.contains(&m)
                {
                    arg_metas.push(m);
                }
            });
            if arg_metas.is_empty() {
                keep.push(check);
                continue;
            }
            if !arg_metas.iter().all(|m| metas.contains(m)) {
                for m in &arg_metas {
                    if let Some(idx) = metas.iter().position(|x| x == m) {
                        if class == Lang::Dup {
                            needs_dup[idx] = true;
                        } else {
                            needs_discard[idx] = true;
                        }
                    }
                }
                keep.push(check);
                continue;
            }
            if !self.mark_structural_metas(&zonked, metas, class, needs_dup, needs_discard) {
                compound.push(Type::app(Type::lang(class), zonked));
            }
        }
        self.cx.ownership.checks.extend(keep);
        if !self.cx.ownership.in_body {
            return;
        }
        for (i, binder) in vars.iter_mut().enumerate() {
            if !kind_supports_ownership(&binder.kind) {
                continue;
            }
            if needs_dup[i] {
                binder.ownership = Ownership::Unrestricted;
            } else if needs_discard[i] {
                binder.ownership = Ownership::Affine;
            } else {
                binder.ownership = Ownership::Linear;
            }
        }
    }

    /// Enriches remaining deferred ownership checks created inside a generalized
    /// binding with the generalized binders' implicit ownership givens (and drops
    /// checks already entailed by them).
    pub(in crate::types) fn discharge_ownership_checks(
        &mut self,
        vars: &[Binder],
        check_mark: usize,
    ) {
        if check_mark >= self.cx.ownership.checks.len() {
            return;
        }
        let var_types: Vec<Type> = vars.iter().map(|v| Type::Var(v.name.clone())).collect();
        let implicit = binder_implicit_constraints(vars, &var_types);
        if implicit.is_empty() {
            return;
        }
        let tail: Vec<OwnershipCheck> = self.cx.ownership.checks.drain(check_mark..).collect();
        let mut keep = Vec::new();
        for mut check in tail {
            let (ty, class, givens) = match &mut check {
                OwnershipCheck::UseAfterMove { ty, givens, .. }
                | OwnershipCheck::OnceClosureAsReusable { ty, givens, .. }
                | OwnershipCheck::SharedStorageRead { ty, givens, .. } => (ty, Lang::Dup, givens),
                OwnershipCheck::UnconsumedLinear { ty, givens, .. } => (ty, Lang::Discard, givens),
                OwnershipCheck::ContinuationViolation {
                    ty, kind, givens, ..
                } => (
                    ty,
                    match kind {
                        ResumeViolation::DuplicateResume(..) => Lang::Dup,
                        ResumeViolation::DropResume | ResumeViolation::AbortLive => Lang::Discard,
                    },
                    givens,
                ),
            };
            let zonked = self.zonk(ty);
            let mentions_var = zonked
                .contains(&mut |t| matches!(t, Type::Var(n) if vars.iter().any(|v| v.name == *n)));
            if !mentions_var {
                keep.push(check);
                continue;
            }
            for g in &implicit {
                if !givens.contains(g) {
                    givens.push(g.clone());
                }
            }
            let dict_givens = self.ownership_givens(givens);
            if !matches!(
                self.check_ownership(&zonked, &dict_givens, class, &mut Vec::new(), 0),
                Outcome::Solved(_)
            ) {
                keep.push(check);
            }
        }
        self.cx.ownership.checks.extend(keep);
    }

    fn mark_structural_metas(
        &self,
        ty: &Type,
        metas: &[u32],
        class: Lang,
        needs_dup: &mut [bool],
        needs_discard: &mut [bool],
    ) -> bool {
        let resolved = self.store.resolve(ty);
        match resolved {
            Type::Captured { ty, .. } | Type::Bounded { ty, .. } => {
                self.mark_structural_metas(&ty, metas, class, needs_dup, needs_discard)
            }
            Type::Meta(_) => {
                if let Some(root) = resolved.inference_meta_root()
                    && let Some(idx) = metas.iter().position(|&m| m == root)
                {
                    if class == Lang::Dup {
                        needs_dup[idx] = true;
                    } else {
                        needs_discard[idx] = true;
                    }
                    true
                } else {
                    false
                }
            }
            Type::Tuple(items) => items.iter().all(|item| {
                self.mark_structural_metas(item, metas, class, needs_dup, needs_discard)
            }),
            Type::Record(row) | Type::Row(row) => {
                let entries_ok = row.entries.iter().all(|(_, slot)| {
                    self.mark_structural_metas(
                        slot_parts(slot).1,
                        metas,
                        class,
                        needs_dup,
                        needs_discard,
                    )
                });
                let tail_ok = row.tail.as_deref().is_none_or(|t| {
                    self.mark_structural_metas(t, metas, class, needs_dup, needs_discard)
                });
                entries_ok && tail_ok
            }
            _ => false,
        }
    }
}
