// Bind production inference roots through their complete lexical occurrence.

use crate::types::local_storage::is_storage_slot;
use crate::types::type_let::{row_call, waits};

impl Checker<'_> {
    pub(in crate::types) fn bind_occurrence(
        &mut self,
        occurrence: &MetaOccurrence,
        t: &Type,
    ) -> Unified {
        self.inference_trial(|this| this.bind_occurrence_inner(occurrence, t))
    }

    fn bind_occurrence_inner(&mut self, occurrence: &MetaOccurrence, t: &Type) -> Unified {
        let variable = Type::Meta(occurrence.clone());
        let m = occurrence
            .inference_type_root()
            .ok_or_else(|| Mismatch::Types(variable.clone(), t.clone()))?;
        let mappings = self
            .store
            .lexical_mappings(occurrence)
            .map_err(|()| Mismatch::Types(variable.clone(), t.clone()))?;
        let t = self.zonk(t);
        if let Type::Meta(other) = &t
            && other.inference_type_root() == Some(m)
        {
            let other_view = self
                .store
                .lexical_mappings(other)
                .map_err(|()| Mismatch::Types(variable.clone(), t.clone()))?;
            if occurrence == other {
                return Ok(());
            }
            let mut context = self.store.meta_contexts[m as usize].clone();
            context.lexical.permitted.retain(|id| {
                let left = mappings
                    .iter()
                    .find(|(from, _)| from.id == *id)
                    .map(|(_, target)| target);
                let right = other_view
                    .iter()
                    .find(|(from, _)| from.id == *id)
                    .map(|(_, target)| target);
                left.is_some() && left == right
            });
            if let Some(kind) = &context.kind {
                let projected = module_contract::lexical::transport_kind(kind, &mappings);
                let allowed = mappings
                    .iter()
                    .filter(|(source, _)| context.lexical.permitted.contains(&source.id))
                    .map(|(_, target)| target.clone())
                    .collect::<Vec<_>>();
                self.kinds
                    .restrict_lexical(&projected, &allowed, &[])
                    .map_err(|()| Mismatch::Types(variable.clone(), t.clone()))?;
            }
            self.store.write_context(m, context);
            return Ok(());
        }
        // a number, or a type that holds the variable, may still be what a
        // waiting call reduces to: decide it once the call reduces
        let head = self.whnf(&t);
        if is_storage_slot(&head) || matches!(head, Type::Erased(_)) {
            return Err(Mismatch::Types(variable, t));
        }
        if waits(&head)
            && !row_call(&head)
            && (self.store.is_numeric(m) || t.contains(&mut |x| x == &variable))
        {
            self.defer_index(&variable, &t);
            return Ok(());
        }
        let mut occurs = false;
        module_contract::lexical::visit_type_metas(&t, &mut |meta, kind| {
            occurs |= !kind && meta.inference_type_root() == Some(m);
        });
        if occurs {
            return Err(Mismatch::Occurs(t));
        }
        if t.contains(&mut |x| matches!(x, Type::Forall { .. })) {
            return Err(Mismatch::Polymorphic(t));
        }
        if self.store.is_numeric(m) && !self.store.numeric_fits(m, &t) {
            return Err(Mismatch::Types(variable, t));
        }
        if self.store.untouchable(m) {
            return Err(Mismatch::Untouchable(t));
        }
        let allowed = mappings
            .iter()
            .map(|(_, target)| target.clone())
            .collect::<Vec<_>>();
        let solution = self
            .lexical_solution(&t, &allowed, &[], false, &mut Vec::new())
            .map_err(|()| Mismatch::Types(Type::Meta(occurrence.clone()), t.clone()))?;
        let inverse = mappings
            .iter()
            .map(|(source, target)| (target.clone(), source.clone()))
            .collect::<Vec<_>>();
        let solution = module_contract::lexical::transport_type(&solution, &inverse);
        let level = self
            .store
            .meta_level(m)
            .ok_or_else(|| Mismatch::Types(Type::Meta(occurrence.clone()), t.clone()))?;
        self.store
            .adjust(&solution, level)
            .map_err(Mismatch::Escape)?;
        self.store.set(m, solution);
        Ok(())
    }

    /// One type constructor applied to arguments that unify: equal without
    /// expanding an alias, which a self-referencing opaque type needs.
    pub(super) fn same_application(&mut self, a: &Type, b: &Type) -> bool {
        let (a, b) = (self.store.resolve(a), self.store.resolve(b));
        let ((h1, args1), (h2, args2)) = (a.spine(), b.spine());
        if !matches!(h1, Type::Con { .. }) || h1 != h2 || args1.len() != args2.len() {
            return false;
        }
        self.inference_trial(|this| {
            args1
                .iter()
                .zip(&args2)
                .try_for_each(|(x, y)| this.unify(x, y))
        })
        .is_ok()
    }

    /// Whether `t` is a qualifier on the meta `m` itself.
    fn qualifies_meta(&self, t: &Type, m: u32) -> bool {
        self.store
            .resolve(&self.capture_identity(t))
            .inference_meta_root()
            == Some(m)
    }

    fn project_service_impl_in(&self, ambient: &Type, row: &Type) -> Option<Type> {
        let norm = self.store.normalize(row);
        if !norm.tails.is_empty() || norm.entries.len() != 1 {
            return None;
        }
        let (_, service) = norm.entries.into_iter().next()?;
        let (s_head, s_args) = service.spine();
        let Type::Con { module, name } = s_head else {
            return None;
        };
        if sealed::is_empty_effect_row(&self.store, ambient) {
            let implementation = Type::con(module, &format!("{name}.Impl"));
            return Some(Type::apps(implementation, s_args.into_iter().cloned()));
        }
        let def = self.env.type_def(module, name)?;
        services::impl_fields_in(def, &s_args, ambient, &self.sync_services)
    }

    fn unify_app(
        &mut self,
        a: &Type,
        b: &Type,
        h1: &Type,
        a1: &Type,
        h2: &Type,
        a2: &Type,
    ) -> Unified {
        let (c1, args1) = a.spine();
        let (c2, args2) = b.spine();
        let map_app_err = |m: Mismatch| {
            m.map_reason(|reason| match reason {
                Mismatch::Types(x, y)
                    if x.spine().0.is_lang(Lang::Errors)
                        || y.spine().0.is_lang(Lang::Errors) =>
                {
                    Mismatch::Types(x, y)
                }
                Mismatch::Escape(s) => Mismatch::Escape(s),
                Mismatch::FieldMode { .. } => reason,
                _ => Mismatch::Types(a.clone(), b.clone()),
            })
        };
        if args1.len() == args2.len()
            && args1.len() >= 2
            && matches!((c1, c2), (Type::Con { .. }, Type::Con { .. }))
            && args1
                .iter()
                .chain(&args2)
                .any(|arg| self.is_multi_meta_union(arg))
        {
            self.unify(c1, c2).map_err(&map_app_err)?;
            let mut deferred = Vec::new();
            for (x, y) in args1.iter().zip(&args2) {
                if self.is_multi_meta_union(x) || self.is_multi_meta_union(y) {
                    deferred.push((*x, *y));
                } else {
                    self.unify(x, y).map_err(&map_app_err)?;
                }
            }
            for (x, y) in deferred {
                self.unify(x, y).map_err(&map_app_err)?;
            }
            return Ok(());
        }
        self.unify(h1, h2).map_err(&map_app_err)?;
        self.unify(a1, a2)
    }

    fn is_multi_meta_union(&self, ty: &Type) -> bool {
        if !matches!(self.store.resolve(ty), Type::Union(_, _)) {
            return false;
        }
        let norm = self.store.normalize(ty);
        norm.tails
            .iter()
            .filter(|t| t.inference_meta_root().is_some())
            .count()
            >= 2
    }
}
