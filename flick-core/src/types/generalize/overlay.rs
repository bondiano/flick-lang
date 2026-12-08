//! Scope and functional-dependency ownership of inferred record overlays.

use crate::types::Checker;
use crate::types::classes::ownership::is_ownership_constraint;
use crate::types::classes::{Wanted, overlay_args};
use crate::types::generalize::metas_of;
use crate::types::ty::Type;

impl Checker<'_> {
    #[inline(never)]
    pub(super) fn generalizable_overlays(&mut self, ty: &Type, after: u32) -> Vec<Wanted> {
        if self.classes.wanted.is_empty() {
            return Vec::new();
        }
        let ambient = self.classes.givens.clone();
        let mut skolems = Vec::new();
        self.overlay_skolems(ty, &mut skolems);
        for given in &ambient {
            self.overlay_skolems(given, &mut skolems);
        }
        for var in &self.cx.tyvars {
            self.overlay_skolems(&var.ty, &mut skolems);
        }
        let mut candidates = Vec::new();
        for wanted in self.classes.wanted.clone() {
            let mut private_skolem = false;
            self.zonk(&wanted.constraint).visit(&mut |part| {
                if let Type::Skolem(id) = part {
                    private_skolem |= !skolems.contains(id);
                }
            });
            let own_scope = wanted.order > after
                && !private_skolem
                && wanted.givens.iter().all(|given| ambient.contains(given));
            if own_scope && overlay_args(&wanted.constraint).is_some() {
                candidates.push(wanted);
            } else if own_scope && is_ownership_constraint(&wanted.constraint) {
                // Absorbed into generalized binder ownership in `generalize_since`.
            } else {
                self.store.lower(&wanted.constraint);
            }
        }
        self.lower_fixed_overlay_outputs(&candidates);
        let visible = self.zonk(ty);
        let mut determined = metas_of(&visible);
        loop {
            let previous = determined.len();
            for wanted in &candidates {
                let constraint = self.zonk(&wanted.constraint);
                let Some(args) = overlay_args(&constraint) else {
                    continue;
                };
                let mut inputs_known = true;
                for input in &args[..2] {
                    for meta in self.store.deep_metas(input) {
                        inputs_known &= determined.contains(&meta);
                    }
                }
                if inputs_known {
                    for meta in metas_of(args[2]) {
                        if !determined.contains(&meta) {
                            determined.push(meta);
                        }
                    }
                }
            }
            if determined.len() == previous {
                break;
            }
        }
        candidates.retain(|wanted| {
            let constraint = self.zonk(&wanted.constraint);
            let deep = self.store.deep_metas(&constraint);
            let connected = metas_of(&constraint)
                .iter()
                .any(|meta| determined.contains(meta));
            if connected && deep.iter().all(|meta| determined.contains(meta)) {
                true
            } else {
                self.store.lower(&constraint);
                false
            }
        });
        candidates.retain(|wanted| {
            !self
                .store
                .deep_metas(&self.zonk(&wanted.constraint))
                .is_empty()
        });
        candidates
    }

    fn overlay_skolems(&self, ty: &Type, out: &mut Vec<u32>) {
        self.zonk(ty).visit(&mut |part| {
            if let Type::Skolem(id) = part
                && !out.contains(id)
            {
                out.push(*id);
            }
        });
    }

    fn lower_fixed_overlay_outputs(&mut self, candidates: &[Wanted]) {
        // Fixed input records determine one fixed result, even when that
        // result has not become concrete yet.
        loop {
            let mut changed = false;
            for wanted in candidates {
                let constraint = self.zonk(&wanted.constraint);
                let Some(args) = overlay_args(&constraint) else {
                    continue;
                };
                if self.store.deep_metas(args[0]).is_empty()
                    && self.store.deep_metas(args[1]).is_empty()
                    && !self.store.deep_metas(args[2]).is_empty()
                {
                    self.store.lower(args[2]);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }
}
