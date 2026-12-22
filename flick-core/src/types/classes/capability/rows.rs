//! Storage capability checks over record rows, error rows, row unions, and
//! row exclusions (`#2363`).

use super::{Verdict, Walk};
use crate::syntax::fields::FieldMode;
use crate::types::Checker;
use crate::types::classes::solve::Givens;
use crate::types::elem::Elem;
use crate::types::env::Form;
use crate::types::kinds::Kind;
use crate::types::lang::Lang;
use crate::types::local_storage::slot_parts;
use crate::types::ty::{Row, Type};

impl Checker<'_> {
    /// The fields of a record or a row (including error rows). In the payload
    /// of an `Owned` (`owned`), a mutable field moves with its owner.
    pub(super) fn row_capability(
        &self,
        row: &Row,
        givens: &Givens,
        walk: &mut Walk,
        depth: usize,
        owned: bool,
        is_record: bool,
    ) -> Verdict {
        let mut stuck = false;
        for (elem, slot) in &row.entries {
            if let Some(fails) = self
                .row_entry_capability(elem, slot, givens, walk, depth, owned, is_record)
                .failed(&mut stuck)
            {
                return fails;
            }
        }
        if let Some(tail) = &row.tail
            && let Some(fails) = self
                .capability(tail, givens, walk, depth + 1)
                .failed(&mut stuck)
        {
            return fails;
        }
        Verdict::settled(stuck)
    }

    /// A normalized row union (`e1 + e2`) or exclusion (`-E | e`).
    pub(super) fn norm_capability(
        &self,
        ty: &Type,
        givens: &Givens,
        walk: &mut Walk,
        depth: usize,
    ) -> Verdict {
        let norm = self.store.normalize(ty);
        let mut stuck = false;
        for (elem, slot) in &norm.entries {
            if let Some(fails) = self
                .row_entry_capability(elem, slot, givens, walk, depth, false, false)
                .failed(&mut stuck)
            {
                return fails;
            }
        }
        for tail in &norm.tails {
            let target = match tail {
                Type::Without { row, .. } => row.as_ref(),
                other => other,
            };
            if let Some(fails) = self
                .capability(target, givens, walk, depth + 1)
                .failed(&mut stuck)
            {
                return fails;
            }
        }
        Verdict::settled(stuck)
    }

    #[allow(clippy::too_many_arguments)]
    fn row_entry_capability(
        &self,
        elem: &Elem,
        slot: &Type,
        givens: &Givens,
        walk: &mut Walk,
        depth: usize,
        owned: bool,
        is_record: bool,
    ) -> Verdict {
        let class = walk.class;
        match elem {
            Elem::Error(_) => {
                walk.path.push(format!("error `{}`", self.show(slot)));
                let verdict = self.capability(slot, givens, walk, depth + 1);
                walk.path.pop();
                verdict
            }
            Elem::Named(_) if !is_record && self.is_error_payload(slot) => {
                walk.path.push(format!("error `{}`", self.show(slot)));
                let verdict = self.capability(slot, givens, walk, depth + 1);
                walk.path.pop();
                verdict
            }
            Elem::Named(label) => {
                let (mode, field) = slot_parts(slot);
                let need = match (mode, class) {
                    (FieldMode::Plain, _) => class,
                    (FieldMode::Mutable | FieldMode::Atomic, Lang::Send) if owned => Lang::Send,
                    (FieldMode::Atomic, Lang::Send | Lang::Share) => Lang::Share,
                    (FieldMode::Mutable, _) => {
                        return walk.fails(format!("field `{label}` is mutable"));
                    }
                    (FieldMode::Atomic, _) => {
                        return walk.fails(format!("field `{label}` is atomic"));
                    }
                };
                walk.path.push(format!("field `{label}`"));
                walk.class = need;
                let verdict = self.capability(field, givens, walk, depth + 1);
                walk.class = class;
                walk.path.pop();
                verdict
            }
            Elem::Owner => walk.fails("it captures storage that only its owner may use".to_owned()),
            Elem::Capture(_) => match self.atom_kind(slot, &[]) {
                Some(Kind::Region) => Verdict::Holds,
                Some(Kind::CaptureRow) if self.is_hidden_row(slot) => walk.fails(
                    "it may capture storage only its owner may use: only the qualifier `^{}` rules that out"
                        .to_owned(),
                ),
                Some(Kind::CaptureRow) => {
                    if self.givens_imply_capability(givens, class, slot) {
                        Verdict::Holds
                    } else {
                        self.capability(slot, givens, walk, depth + 1)
                    }
                }
                _ => self.capability(slot, givens, walk, depth + 1),
            },
            _ => Verdict::Holds,
        }
    }

    fn is_error_payload(&self, ty: &Type) -> bool {
        matches!(
            ty.spine().0,
            Type::Con { module, name }
                if self
                    .env
                    .type_def(module, name)
                    .is_some_and(|d| matches!(d.form, Form::Error))
        )
    }
}
