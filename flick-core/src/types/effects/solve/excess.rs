use super::tails::owed;
use super::{Excess, RowKind, Written};
use crate::types::effects::sealed;
use crate::types::elem::gone_excludes;
use crate::types::ty::Type;
use crate::types::{Checker, Elem, regions};

impl Excess {
    pub(super) fn merge(&mut self, other: Self) {
        self.taken |= other.taken;
        for (into, from) in [
            (&mut self.services, other.services),
            (&mut self.errors, other.errors),
        ] {
            for name in from {
                if !into.contains(&name) {
                    into.push(name);
                }
            }
        }
        for label in other.labels {
            if !self.labels.contains(&label) {
                self.labels.push(label);
            }
        }
        if self.bound.0.is_none() {
            self.bound = other.bound;
        }
    }
}

impl Checker<'_> {
    /// Report under the same branch assumptions used while growing the row.
    #[allow(clippy::too_many_lines)]
    pub(super) fn collect_excess(&mut self, i: usize, excess: &mut Vec<Excess>) {
        let actual = self.actual(i);
        let c = self.cx.subrows[i].clone();
        let declared = self.store.normalize(&c.declared);
        let kind = if c.errors {
            RowKind::Errors
        } else {
            RowKind::Services
        };
        if !self.store.row_equalities.is_empty()
            && self.row_implied(
                &actual.clone().into_type(),
                &declared.clone().into_type(),
                kind,
            )
        {
            return;
        }
        // a declared element that is no error is reported as such, once
        if c.errors && declared.entries.iter().any(|(_, t)| !self.may_be_error(t)) {
            return;
        }
        let mut lacking = Vec::new();
        let mut labels = Vec::new();
        self.report_live(&actual, &declared, c.site, c.span);
        for (label, ty) in actual
            .entries
            .iter()
            .filter(|(l, _)| !matches!(l, Elem::Live))
        {
            if !c.errors
                && let Some(act_lvl) = sealed::SealedEffect::of_label(label)
                && sealed::max_sealed(&declared).is_some_and(|decl_lvl| act_lvl <= decl_lvl)
            {
                continue;
            }
            match self.allowing(&declared, label, ty) {
                Some((bound, _)) => {
                    if let Err(m) = self.unify(ty, bound) {
                        self.mismatch(&m, ty, bound, c.span);
                    }
                }
                None if label == regions::scope() => self.no_owner(ty, &c),
                None if matches!(label, Elem::Provided(_)) => {
                    // the element names one service (`regions::provided`
                    // `obligation`), never a row variable: only its owner can be unsigned
                    if let [service, owner] = ty.spine().1[..] {
                        if self.row_excludes_provided(&c.declared, label) {
                            self.outlived_layer_run(service, owner, c.span);
                        } else {
                            let (service, named) = (self.show(service), self.signed(owner));
                            let owner = self.show(owner);
                            let service = service.trim_matches(['{', '}', ' ']);
                            self.unprovided(service, &owner, named, c.span);
                        }
                    }
                }
                None => {
                    lacking.push(self.show(ty));
                    labels.push(label.clone());
                }
            }
        }
        let mut taken = false;
        for tail in (actual.tails.iter()).filter(|t| !matches!(t, Type::Error)) {
            match owed(&declared, tail) {
                // the variable is allowed, less names nothing gives back
                Some(names) => {
                    // an instance of a service the row holds itself, which
                    // would answer one the variable holds at other arguments
                    let (answered, names): (Vec<Elem>, Vec<Elem>) =
                        names.into_iter().partition(|l| declared.get(l).is_some());
                    for l in answered {
                        self.instance_answered(&l, &declared, tail, c.span);
                    }
                    taken |= !names.is_empty();
                    lacking.extend(names.iter().map(Elem::short));
                    labels.extend(names);
                }
                None => lacking.push(self.show(tail)),
            }
        }
        if declared.tails.contains(&Type::Error) || lacking.is_empty() {
            return;
        }
        let bound = if c.errors {
            Written::default()
        } else {
            self.local_place_at(&c.declared, c.span)
        };
        let (services, errors) = if c.errors {
            (Vec::new(), lacking)
        } else {
            (lacking, Vec::new())
        };
        let next = Excess {
            site: c.site,
            span: c.span,
            services,
            errors,
            labels,
            bound,
            taken,
        };
        if let Some(earlier) = excess.iter_mut().find(|e| e.site == c.site) {
            earlier.merge(next);
        } else {
            excess.push(next);
        }
    }

    /// Whether `ty` carries a `Type::Without` excluding `label` (checked before
    /// `normalize` discards `gone` once its underlying row meta closes to empty).
    fn row_excludes_provided(&self, ty: &Type, label: &Elem) -> bool {
        match ty {
            Type::Without { row, gone } => {
                gone_excludes(gone, label) || self.row_excludes_provided(row, label)
            }
            Type::Row(row) => row
                .tail
                .as_deref()
                .is_some_and(|tail| self.row_excludes_provided(tail, label)),
            Type::Union(left, right) => {
                self.row_excludes_provided(left, label) || self.row_excludes_provided(right, label)
            }
            Type::Meta(_) => {
                let resolved = self.store.resolve(ty);
                resolved != *ty && self.row_excludes_provided(&resolved, label)
            }
            _ => false,
        }
    }
}
