//! Type-scheme matching and pure-arrow tagging for `@pure_impl` (`#2283`).

use std::collections::HashMap;

use super::arrows::{strip_wrapper, subst_type};
use crate::types::classes::{Dict, Outcome};
use crate::types::kinds::Kind;
use crate::types::lang::{self, Lang};
use crate::types::local_storage::STATE;
use crate::types::ty::{ArrowStage, Binder, Effects, Norm, Ownership, Type};
use crate::types::typing::PendingPureImpl;
use crate::types::{Checker, Elem};

/// Only callbacks actually supplied at this call site can narrow fixed
/// effect bounds. A partial application still accepts effectful callbacks.
#[derive(Clone, Copy)]
pub(super) enum Application {
    Callee { tag: u32, remaining: usize },
    Callback(u32),
}

impl Application {
    pub(super) fn of(item: &PendingPureImpl) -> Option<Self> {
        if item.steps.is_empty() || item.steps.iter().any(|&(_, _, hole)| hole) {
            return None;
        }
        Some(Self::Callee {
            tag: item.tag_id?,
            remaining: item.steps.len(),
        })
    }
}

impl Checker<'_> {
    /// Matches a zonked instantiated type `actual` against a `@pure_impl`
    /// `scheme`. Returns `(instantiated_pure_ty, forall_type_args)` iff every
    /// arrow that is pure in `scheme` is closed-empty/pure in `actual` and
    /// every binder ownership requirement (`Dup`/`Discard`) holds.
    pub(super) fn match_pure_scheme(
        &mut self,
        actual: &Type,
        scheme: &Type,
        raw_givens: &[Type],
        application: Option<Application>,
    ) -> Option<(Type, Vec<(Kind, Type)>)> {
        let mut binders: Vec<Binder> = Vec::new();
        let mut body = scheme;
        while let Type::Forall {
            vars: bs,
            body: inner,
            ..
        } = body
        {
            binders.extend(bs.iter().cloned());
            body = inner;
        }
        let mut subst: HashMap<String, Type> = HashMap::new();
        let binder_set: HashMap<&str, &Binder> =
            binders.iter().map(|b| (b.name.as_str(), b)).collect();
        if !self.match_type(actual, body, &binder_set, application, &mut subst) {
            return None;
        }
        let givens = self.ownership_givens(raw_givens);
        for b in &binders {
            if b.kind != Kind::Type {
                continue;
            }
            let bound = subst.get(&b.name)?;
            if matches!(bound, Type::Error | Type::Meta(_)) {
                return None;
            }
            if !self.satisfies_ownership(bound, b.ownership, &givens) {
                return None;
            }
        }
        let instantiated = subst_type(body, &subst);
        let type_args: Vec<(Kind, Type)> = binders
            .iter()
            .map(|b| {
                let arg = subst.get(&b.name).cloned().unwrap_or_else(|| match b.kind {
                    Kind::ServiceRow | Kind::ErrorRow | Kind::CaptureRow | Kind::Row(_) => {
                        Type::empty_row()
                    }
                    _ => Type::Var(b.name.clone()),
                });
                (b.kind.clone(), arg)
            })
            .collect();
        #[cfg(not(target_arch = "wasm32"))]
        let type_args = if self.skip_ir_types {
            type_args
        } else {
            self.with_hidden_args(scheme, type_args)
        };
        Some((instantiated, type_args))
    }

    fn satisfies_ownership(
        &mut self,
        ty: &Type,
        required: Ownership,
        givens: &[(Type, Dict)],
    ) -> bool {
        if required == Ownership::Linear {
            return true;
        }
        if lang::module_of(Lang::Dup).is_none() || lang::module_of(Lang::Discard).is_none() {
            return true;
        }
        let discard_ok = matches!(
            self.check_ownership(ty, givens, Lang::Discard, &mut Vec::new(), 0),
            Outcome::Solved(..)
        );
        if !discard_ok {
            return false;
        }
        if required == Ownership::Affine {
            return true;
        }
        matches!(
            self.check_ownership(ty, givens, Lang::Dup, &mut Vec::new(), 0),
            Outcome::Solved(..)
        )
    }

    #[allow(clippy::too_many_lines)]
    pub(super) fn match_type(
        &self,
        actual: &Type,
        pat: &Type,
        binders: &HashMap<&str, &Binder>,
        application: Option<Application>,
        subst: &mut HashMap<String, Type>,
    ) -> bool {
        let actual_whnf;
        let pat_whnf;
        let mut actual = strip_wrapper(actual);
        let mut pat = strip_wrapper(pat);
        if matches!(actual, Type::App { .. } | Type::Con { .. }) {
            let expanded = self.whnf(actual);
            if expanded != *actual {
                actual_whnf = expanded;
                actual = strip_wrapper(&actual_whnf);
            }
        }
        if matches!(pat, Type::App { .. } | Type::Con { .. }) {
            let expanded = self.whnf(pat);
            if expanded != *pat {
                pat_whnf = expanded;
                pat = strip_wrapper(&pat_whnf);
            }
        }
        if let Type::Var(name) = pat
            && binders.contains_key(name.as_str())
        {
            return self.bind_var(name, actual, &binders[name.as_str()].kind, subst);
        }
        match (actual, pat) {
            (
                Type::Captured {
                    ty: at,
                    captures: ac,
                    ..
                },
                Type::Captured {
                    ty: pt,
                    captures: pc,
                    ..
                },
            ) => {
                self.match_type(at, pt, binders, application, subst)
                    && self.match_row(ac, pc, binders, subst)
            }
            (Type::Captured { ty: at, .. }, pt) => {
                self.match_type(at, pt, binders, application, subst)
            }
            (
                at,
                Type::Captured {
                    ty: pt,
                    captures: pc,
                    ..
                },
            ) => {
                self.match_type(at, pt, binders, application, subst)
                    && self.match_row(&Type::empty_row(), pc, binders, subst)
            }
            (
                Type::Forall {
                    vars: ab,
                    body: a_body,
                    ..
                },
                Type::Forall {
                    vars: pb,
                    body: p_body,
                    ..
                },
            ) => {
                if ab.len() != pb.len() {
                    return false;
                }
                let mut inner_subst = HashMap::new();
                for (a, p) in ab.iter().zip(pb.iter()) {
                    if a.kind != p.kind {
                        return false;
                    }
                    if a.name != p.name {
                        inner_subst.insert(p.name.clone(), Type::Var(a.name.clone()));
                    }
                }
                let p_body_renamed = if inner_subst.is_empty() {
                    p_body.as_ref().clone()
                } else {
                    subst_type(p_body, &inner_subst)
                };
                self.match_type(a_body, &p_body_renamed, binders, application, subst)
            }
            (
                Type::Fun {
                    param: ap,
                    effects: ae,
                    stage: as_,
                    result: ar,
                    ..
                },
                Type::Fun {
                    param: pp,
                    effects: pe,
                    result: pr,
                    ..
                },
            ) => {
                let (callback, param, result) = match application {
                    Some(Application::Callee { tag, remaining }) => (
                        None,
                        Some(Application::Callback(tag)),
                        (remaining > 1).then_some(Application::Callee {
                            tag,
                            remaining: remaining - 1,
                        }),
                    ),
                    Some(Application::Callback(tag)) => (Some(tag), None, application),
                    None => (None, None, None),
                };
                self.match_effects(ae.as_deref(), *as_, pe.as_deref(), binders, callback, subst)
                    && self.match_type(ap, pp, binders, param, subst)
                    && self.match_type(ar, pr, binders, result, subst)
            }
            (
                Type::Con {
                    module: am,
                    name: an,
                },
                Type::Con {
                    module: pm,
                    name: pn,
                },
            ) => am == pm && an == pn,
            (Type::App { head: af, arg: aa }, Type::App { head: pf, arg: pa }) => {
                self.match_type(af, pf, binders, None, subst)
                    && self.match_type(aa, pa, binders, None, subst)
            }
            (Type::Tuple(as_), Type::Tuple(ps)) => {
                as_.len() == ps.len()
                    && as_
                        .iter()
                        .zip(ps)
                        .all(|(a, p)| self.match_type(a, p, binders, None, subst))
            }
            (Type::Record(ar), Type::Record(pr)) => self.match_row(
                &Type::Row(ar.clone()),
                &Type::Row(pr.clone()),
                binders,
                subst,
            ),
            (Type::Row(_), Type::Row(_)) => self.match_row(actual, pat, binders, subst),
            (Type::Var(a), Type::Var(p)) | (Type::Symbol(a), Type::Symbol(p)) => a == p,
            (Type::Skolem(a), Type::Skolem(p)) => a == p,
            (Type::Meta(a), Type::Meta(p)) => a == p,
            (Type::Erased(a), Type::Erased(p)) => {
                self.match_type(a, p, binders, application, subst)
            }
            _ => false,
        }
    }

    fn match_effects(
        &self,
        actual: Option<&Effects>,
        actual_stage: ArrowStage,
        pat: Option<&Effects>,
        binders: &HashMap<&str, &Binder>,
        applied_tag: Option<u32>,
        subst: &mut HashMap<String, Type>,
    ) -> bool {
        match pat {
            None => self.effects_are_pure(actual, actual_stage, applied_tag),
            Some(pe) => {
                let Some(ae) = actual else {
                    return !pe.sync
                        && self.match_row(&Type::empty_row(), &pe.services, binders, subst)
                        && self.match_row(&Type::empty_row(), &pe.errors, binders, subst);
                };
                if ae.sync != pe.sync {
                    return false;
                }
                self.match_row(&ae.services, &pe.services, binders, subst)
                    && self.match_row(&ae.errors, &pe.errors, binders, subst)
            }
        }
    }

    fn effects_are_pure(
        &self,
        effects: Option<&Effects>,
        stage: ArrowStage,
        applied_tag: Option<u32>,
    ) -> bool {
        match effects {
            None => stage
                .widened_id()
                .is_none_or(|id| !self.is_forced_runtime_dyn(id)),
            Some(e) => {
                if e.sync {
                    return false;
                }
                if let Some(id) = e.widened_from_pure
                    && self.is_forced_runtime_dyn(id)
                {
                    return false;
                }
                // A supplied callback can be pure under a fixed service
                // (RequestResolver) or error (Codec) upper bound. Actual
                // service calls force its tag above. Local mutation is
                // tracked by its region instead, even in a solved row.
                if applied_tag.is_some() && e.widened_from_pure == applied_tag {
                    let services = self.store.normalize(&e.services);
                    return services.tails.is_empty()
                        && services.get(STATE).is_none()
                        && self.store.normalize(&e.errors).tails.is_empty();
                }
                self.is_closed_empty_effect_row(&e.services)
                    && self.is_closed_empty_effect_row(&e.errors)
            }
        }
    }

    fn match_row(
        &self,
        actual: &Type,
        pat: &Type,
        binders: &HashMap<&str, &Binder>,
        subst: &mut HashMap<String, Type>,
    ) -> bool {
        let pat_subst = subst_type(pat, subst);
        let mut an = self.store.normalize(actual);
        let mut pn = self.store.normalize(&pat_subst);
        let is_empty_capture = |l: &Elem, t: &Type| {
            matches!(l, Elem::Capture(_)) && self.is_closed_empty_effect_row(t)
        };
        an.entries
            .retain(|(l, t)| !matches!(l, Elem::Live) && !is_empty_capture(l, t));
        pn.entries
            .retain(|(l, t)| !matches!(l, Elem::Live) && !is_empty_capture(l, t));
        // storage only its owner may use is a permission: a row that admits it
        // also takes one without it, but `^{}` still rejects it
        if pn.entries.iter().any(|(l, _)| *l == Elem::Owner) {
            an.entries.retain(|(l, _)| *l != Elem::Owner);
            pn.entries.retain(|(l, _)| *l != Elem::Owner);
        }
        if pn.entries.is_empty() && pn.tails.is_empty() {
            return an.entries.is_empty() && an.tails.is_empty();
        }
        if pn.entries.is_empty()
            && pn.tails.len() == 1
            && let Type::Var(name) = &pn.tails[0]
            && binders.contains_key(name.as_str())
        {
            return self.bind_var(name, &an.into_type(), &binders[name.as_str()].kind, subst);
        }
        if an.entries.len() != pn.entries.len() {
            return false;
        }
        for (pl, pt) in &pn.entries {
            let Some(at) = an.get(pl) else {
                return false;
            };
            if !self.match_type(at, pt, binders, None, subst) {
                return false;
            }
        }
        match (an.tails.as_slice(), pn.tails.as_slice()) {
            ([], []) => true,
            (_, [Type::Var(name)]) if binders.contains_key(name.as_str()) => {
                let tail_row = if an.tails.is_empty() {
                    Type::empty_row()
                } else {
                    Norm {
                        entries: Vec::new(),
                        tails: an.tails,
                    }
                    .into_type()
                };
                self.bind_var(name, &tail_row, &binders[name.as_str()].kind, subst)
            }
            (at, pt) => at == pt,
        }
    }

    fn bind_var(
        &self,
        name: &str,
        actual: &Type,
        kind: &Kind,
        subst: &mut HashMap<String, Type>,
    ) -> bool {
        let is_row = matches!(
            kind,
            Kind::ServiceRow | Kind::ErrorRow | Kind::CaptureRow | Kind::Row(_)
        );
        if let Some(prev) = subst.get(name) {
            if is_row {
                let a = self.store.normalize(actual);
                let b = self.store.normalize(prev);
                a.entries == b.entries && a.tails == b.tails
            } else {
                strip_wrapper(actual) == strip_wrapper(prev)
            }
        } else {
            let val = if is_row {
                self.store.normalize(actual).into_type()
            } else {
                actual.clone()
            };
            subst.insert(name.to_owned(), val);
            true
        }
    }
}
