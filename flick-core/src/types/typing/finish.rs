//! Settling deferred typing facts at the end of type checking.

use std::mem;

use super::Typing;
#[cfg(feature = "ide")]
use super::shared::Shared;
use crate::types::{Checker, StaticContext, Type};
#[cfg(feature = "ide")]
use crate::types::{Elem, regions, ty::Norm};
#[cfg(not(target_arch = "wasm32"))]
use crate::types::{generalize::metas_of, lang::Lang};

impl Checker<'_> {
    /// Gives `Unit` to each type that nothing determined in what local storage
    /// returns. The IR needs the type of a loan whole, and a value of an unknown
    /// type is one for `Unit` too.
    #[cfg(not(target_arch = "wasm32"))]
    fn close_storage_types(&mut self, typing: &Typing) {
        let is_storage = |at| {
            typing.storage_blocks.contains_key(at)
                || typing.storage_helpers.contains_key(at)
                || typing.storage_borrows.contains_key(at)
                || typing.stack_buffers.contains_key(at)
        };
        for (at, ty) in typing.pending_ir_values.iter().chain(&typing.pending_types) {
            if is_storage(at) {
                for meta in metas_of(&self.store.zonk(ty)) {
                    if self.store.is_value_meta(meta) {
                        self.store.set(meta, Type::lang(Lang::Unit));
                    }
                }
            }
        }
    }

    #[cfg(feature = "ide")]
    /// `t` with each rigid variable written as the variable it stands for.
    fn named_skolems(&self, t: &Type) -> Type {
        match t {
            Type::Skolem(s) => Type::Var(self.store.skolem_name(*s).to_owned()),
            other => other.map_children(&mut |c| self.named_skolems(c)),
        }
    }

    /// Settles what waited for the whole module to be solved.
    #[cfg(test)]
    pub(crate) fn finish_typing(&mut self) -> Typing {
        self.finish_typing_with(StaticContext::default())
    }

    /// Settles what waited for the whole module to be solved, using `context`
    /// for unsealed transparent-alias expansion during IR lowering.
    pub(crate) fn finish_typing_with(&mut self, context: StaticContext<'_>) -> Typing {
        #[cfg(target_arch = "wasm32")]
        let _ = context;
        self.settle_widened();
        self.finish_foreigns();
        // what was checked outside a declaration's own context
        self.settle_region_names();
        let mut typing = mem::take(&mut self.typing);
        self.typing.forced_runtime = mem::take(&mut typing.forced_runtime);
        self.typing.pure_dispatched_tags = mem::take(&mut typing.pure_dispatched_tags);
        let pending = mem::take(&mut typing.pending_values);
        for (at, ty) in pending.iter().chain(&typing.pending_types) {
            let observed = self.store.head(ty);
            if let t @ Type::Con { .. } = observed.as_ref() {
                typing.values.entry(*at).or_insert_with(|| t.clone());
            }
        }
        #[cfg(not(target_arch = "wasm32"))]
        if !self.skip_ir_types {
            self.close_storage_types(&typing);
            self.finish_ir_types(&mut typing, context.ir_lookup);
        } else if !typing.foreigns.is_empty() || !typing.native_overrides.is_empty() {
            self.finish_foreign_ir_types(&mut typing, context.ir_lookup);
        }
        #[cfg(feature = "ide")]
        {
            typing.aliases = self
                .env
                .local_aliases()
                .map(|(name, params, body)| (name.to_owned(), (params.to_vec(), body.clone())))
                .collect();
            let mut shared = Shared::default();
            for (at, ty) in mem::take(&mut typing.pending_types) {
                let ty = self.named_skolems(&self.settle_arrow_stages(&self.zonk(&ty)));
                typing.types.insert(at, shared.share(ty));
            }
            for (at, ty) in mem::take(&mut typing.pending_fields) {
                let ty = self.named_skolems(&self.settle_arrow_stages(&self.zonk(&ty)));
                typing.fields.insert(at, shared.share(ty));
            }
            for (at, ty) in mem::take(&mut typing.pending_refined) {
                let ty = self.named_skolems(&self.settle_arrow_stages(&self.zonk(&ty)));
                typing.refined.insert(at, ty);
            }
            for (at, parts) in mem::take(&mut typing.pending_result_services) {
                let mut combined = Norm::default();
                for (actual, excluded, provides) in parts {
                    let norm = self.store.normalize(&actual);
                    for (label, ty) in norm.entries {
                        if matches!(label, Elem::Live) || excluded.contains(&label) {
                            continue;
                        }
                        if let Some(region) = &provides
                            && label == *regions::scope()
                            && ty.spine().1.first().is_some_and(|owner| {
                                self.store.resolve(owner) == self.store.resolve(region)
                            })
                        {
                            continue;
                        }
                        if combined.get(&label).is_none() {
                            combined
                                .entries
                                .push((label, self.named_skolems(&self.zonk(&ty))));
                        }
                    }
                    for tail in norm.tails {
                        let tail = self.named_skolems(&self.zonk(&tail));
                        if !matches!(tail, Type::Meta(_) | Type::Error)
                            && !combined.tails.contains(&tail)
                        {
                            combined.tails.push(tail);
                        }
                    }
                }
                if !combined.entries.is_empty() || !combined.tails.is_empty() {
                    typing.result_services.insert(at, combined.into_type());
                }
            }
        }
        #[cfg(not(feature = "ide"))]
        typing.pending_types.clear();
        for (at, ty) in mem::take(&mut typing.pending_labels) {
            let ty = self.zonk(&ty);
            if let Type::App { arg, .. } = ty
                && let Type::Symbol(label) = *arg
            {
                typing.labels.insert(at, label);
            }
        }
        self.finish_owner_typing(&mut typing);
        let mut dicts = mem::take(&mut typing.pending_dicts);
        dicts.sort_by_key(|(at, order, _)| (*at, *order));
        for (at, _, dict) in dicts {
            typing.dicts.entry(at).or_default().push(dict);
        }
        #[cfg(not(target_arch = "wasm32"))]
        self.finish_local_schemes(&mut typing);
        typing
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn finish_local_schemes(&mut self, typing: &mut Typing) {
        for (at, ty) in mem::take(&mut typing.pending_local_schemes) {
            let exported = self.exported(&ty);
            if !exported.contains(&mut |t| {
                matches!(
                    t,
                    Type::Meta(_) | Type::Error | Type::Exists { .. } | Type::Symbol(_)
                )
            }) {
                exported.visit(&mut |t| {
                    if let Type::Skolem(id) = t {
                        typing
                            .skolem_names
                            .entry(*id)
                            .or_insert_with(|| self.store.skolem_name(*id).to_owned());
                    }
                });
                typing.local_schemes.insert(at, exported);
            }
        }
    }
}
