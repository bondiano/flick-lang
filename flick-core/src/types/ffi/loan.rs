//! A `foreign` that borrows elements in place, the one host function a loan
//! can call: `Range u UInt8 ->{mut u} Int`.

use super::PendingForeign;
use crate::types::kinds::Kind;
use crate::types::lang::Lang;
use crate::types::local_storage::{STATE, state_region};
use crate::types::ty::{Binder, Stage, Type};
use crate::types::{Checker, Elem};
use flick_ir::Retention;

/// Where `Range` and `Writer` are declared.
pub(super) const RANGE_MODULE: &str = "Buffer.Range.Core";

/// The region and the element of a `Range u a` or `Writer u a`.
fn range_parts(ty: &Type) -> Option<(&Type, &Type)> {
    let (Type::Con { module, name }, args) = ty.spine() else {
        return None;
    };
    match args.as_slice() {
        [region, element]
            if module == RANGE_MODULE && matches!(name.as_str(), "Range" | "Writer") =>
        {
            Some((region, element))
        }
        _ => None,
    }
}

/// Whether `ty` mentions a region of `binders`.
fn reaches(ty: &Type, binders: &[Binder]) -> bool {
    ty.contains(&mut |t| matches!(t, Type::Var(v) if binders.iter().any(|b| b.name == *v && b.kind == Kind::Region)))
}

impl Checker<'_> {
    /// Whether the host may write the bytes in place that a `param` gives it;
    /// `None` for any other parameter.
    pub(super) fn lent_bytes(&self, param: &Type) -> Option<bool> {
        let param = self.whnf_captured(param).0;
        let (_, element) = range_parts(&param)?;
        let writes = matches!(param.spine().0, Type::Con { name, .. } if name == "Writer");
        self.whnf_captured(element)
            .0
            .is_lang(Lang::UInt8)
            .then_some(writes)
    }

    /// Why `pending` cannot run what its arrows say: a sync call of the host
    /// is a loan, and so is every call that takes a `Range` or a `Writer`,
    /// since a wider row could be narrowed to the row of the loan.
    pub(super) fn sync_refusal(
        &self,
        pending: &PendingForeign,
        binders: &[Binder],
        params: &[Type],
        stages: &[Stage],
        body: &Type,
    ) -> Option<&'static str> {
        let lends = params
            .iter()
            .any(|param| range_parts(&self.whnf_captured(param).0).is_some());
        if lends {
            (!self.borrows_elements(pending, binders, body)).then_some(
                "a foreign function only borrows the elements of a `Range u` or `Writer u`: it needs the row `mut u` and no other service or error, `retention call`, `reviewed`, no region in its result or another parameter, and no callback with a row",
            )
        } else {
            // a runtime that chooses the stages by class has no other call
            (!self.options.stages_by_class && stages.contains(&Stage::Sync)).then_some(
                "a foreign function returns an Effect, so its arrows cannot be Sync: define the Sync function in Flick around a foreign",
            )
        }
    }

    /// Whether a call of `pending` needs the elements it borrows and no
    /// runtime: its row is `mut u` alone, `u` is the region of every `Range`
    /// and `Writer` it takes, and nothing else in its type reaches a region
    /// or runs a callback with a row. That the host keeps nothing past the
    /// call is the contract `retention call` states and `reviewed` audits.
    fn borrows_elements(&self, pending: &PendingForeign, binders: &[Binder], body: &Type) -> bool {
        if pending.native_override.is_some()
            || pending.retention != Some(Retention::Call)
            || !pending.info.adapter.has_word("reviewed")
        {
            return false;
        }
        let mut params = Vec::new();
        let mut rest = self.whnf_captured(body).0;
        let (effects, result) = loop {
            let Type::Fun {
                param,
                effects,
                result,
                ..
            } = rest
            else {
                return false;
            };
            params.push(self.whnf_captured(&param).0);
            if let Some(effects) = effects {
                break (effects, result);
            }
            rest = self.whnf_captured(&result).0;
        };
        let mut services = self.store.normalize(&effects.services);
        // what a call needs live is no service
        services
            .entries
            .retain(|(label, _)| !matches!(label, Elem::Live));
        let errors = self.store.normalize(&effects.errors);
        let [(label, state)] = services.entries.as_slice() else {
            return false;
        };
        let Some(region @ Type::Var(_)) = state_region(state) else {
            return false;
        };
        label.name() == Some(STATE)
            && services.tails.is_empty()
            && errors.entries.is_empty()
            && errors.tails.is_empty()
            && reaches(region, binders)
            && !reaches(&result, binders)
            && params
                .iter()
                .enumerate()
                .all(|(i, param)| match range_parts(param) {
                    Some((lent, element)) => {
                        lent == region
                            && !reaches(element, binders)
                            && !pending.info.adapter.owned.contains(&i)
                    }
                    None => {
                        !reaches(param, binders)
                            && !param.contains(&mut |t| {
                                matches!(
                                    t,
                                    Type::Fun {
                                        effects: Some(_),
                                        ..
                                    }
                                )
                            })
                    }
                })
    }
}
