//! Pure-arrow tagging and capture-aware substitution helpers for `@pure_impl`.

use std::collections::HashMap;

use crate::types::Elem;
use crate::types::ty::{ArrowStage, Effects, Row, Type, capture_label, error_label, service_label};
use crate::types::unify::Store;

/// Tags every effectful arrow in `ty` whose corresponding position in at least
/// one `@pure_impl` candidate is pure (`effects: None`) with `widened_from_pure
/// = Some(tag_id)`. Returns `true` if at least one arrow was tagged.
pub(super) fn tag_pure_impl_arrows(
    ty: &mut Type,
    candidates: &[(String, Type)],
    tag_id: u32,
) -> bool {
    let bodies: Vec<&Type> = candidates.iter().map(|(_, s)| strip_foralls(s)).collect();
    tag_arrows_rec(ty, &bodies, tag_id)
}

fn tag_arrows_rec(ty: &mut Type, cands: &[&Type], tag_id: u32) -> bool {
    if cands.is_empty() {
        return false;
    }
    match ty {
        Type::Captured { ty: inner, .. } | Type::Bounded { ty: inner, .. } => {
            let next: Vec<&Type> = cands.iter().map(|c| strip_cap_bound(c)).collect();
            tag_arrows_rec(inner, &next, tag_id)
        }
        Type::Forall { body, .. } => {
            let next: Vec<&Type> = cands
                .iter()
                .filter_map(|c| match strip_cap_bound(c) {
                    Type::Forall { body, .. } => Some(body.as_ref()),
                    _ => None,
                })
                .collect();
            tag_arrows_rec(body, &next, tag_id)
        }
        Type::Fun {
            param,
            effects,
            stage,
            result,
            ..
        } => {
            let fun_cands: Vec<(&Type, Option<&Effects>, ArrowStage, &Type)> = cands
                .iter()
                .filter_map(|c| match strip_cap_bound(c) {
                    Type::Fun {
                        param,
                        effects,
                        stage,
                        result,
                        ..
                    } => Some((param.as_ref(), effects.as_deref(), *stage, result.as_ref())),
                    _ => None,
                })
                .collect();
            let mut tagged = false;
            let any_pure_cand = fun_cands
                .iter()
                .any(|(_, ce, cs, _)| ce.is_none() && cs.is_pure());
            if any_pure_cand {
                if let Some(e) = effects.as_deref_mut()
                    && !e.sync
                    && e.provides.is_none()
                    && e.widened_from_pure.is_none()
                {
                    e.widened_from_pure = Some(tag_id);
                    tagged = true;
                } else if effects.is_none() && stage.is_runtime() {
                    *stage = ArrowStage::Widened(tag_id);
                    tagged = true;
                }
            }
            let p_cands: Vec<&Type> = fun_cands.iter().map(|(p, _, _, _)| *p).collect();
            let r_cands: Vec<&Type> = fun_cands.iter().map(|(_, _, _, r)| *r).collect();
            tagged |= tag_arrows_rec(param, &p_cands, tag_id);
            tagged |= tag_arrows_rec(result, &r_cands, tag_id);
            tagged
        }
        _ => false,
    }
}

/// Returns `true` iff every arrow tagged with `tag_id` in `ty` is pure
/// (`effects: None`) in the matched candidate `scheme`.
pub(super) fn all_tagged_arrows_pure(ty: &Type, scheme: &Type, tag_id: u32) -> bool {
    check_tagged_pure_rec(ty, strip_foralls(scheme), tag_id)
}

fn check_tagged_pure_rec(ty: &Type, cand: &Type, tag_id: u32) -> bool {
    let cand = strip_cap_bound(cand);
    match ty {
        Type::Captured { ty: inner, .. } | Type::Bounded { ty: inner, .. } => {
            check_tagged_pure_rec(inner, cand, tag_id)
        }
        Type::Forall { body, .. } => match cand {
            Type::Forall { body: cb, .. } => check_tagged_pure_rec(body, cb, tag_id),
            _ => true,
        },
        Type::Fun {
            param,
            effects,
            stage,
            result,
            ..
        } => {
            let Type::Fun {
                param: cp,
                effects: ce,
                stage: cs,
                result: cr,
                ..
            } = cand
            else {
                return false;
            };
            let tagged_here = effects
                .as_deref()
                .is_some_and(|e| e.widened_from_pure == Some(tag_id))
                || stage.widened_id() == Some(tag_id);
            if tagged_here && (ce.is_some() || !cs.is_pure()) {
                return false;
            }
            check_tagged_pure_rec(param, cp, tag_id) && check_tagged_pure_rec(result, cr, tag_id)
        }
        _ => true,
    }
}

fn strip_foralls(mut ty: &Type) -> &Type {
    while let Type::Forall { body, .. } = ty {
        ty = body;
    }
    ty
}

fn strip_cap_bound(mut ty: &Type) -> &Type {
    loop {
        match ty {
            Type::Captured { ty: inner, .. } | Type::Bounded { ty: inner, .. } => ty = inner,
            _ => return ty,
        }
    }
}

/// Open rows occurring exclusively in the effects of supplied callbacks.
/// A row that also indexes an argument (e.g. Entry p e a) describes data
/// and cannot be defaulted by the choice of calling convention.
pub(super) fn callback_rows(store: &Store, mut ty: &Type, tag: u32, supplied: usize) -> Vec<u32> {
    let mut rows = Vec::new();
    let mut occurrences = Vec::new();
    for _ in 0..supplied {
        let Type::Fun { param, result, .. } = strip_cap_bound(ty) else {
            break;
        };
        param.visit(&mut |node| {
            occurrences.extend(node.inference_meta_root());
            if let Type::Fun {
                effects: Some(e), ..
            } = node
                && e.widened_from_pure == Some(tag)
            {
                for row in [&e.services, &e.errors] {
                    let norm = store.normalize(row);
                    rows.extend(norm.tails.iter().filter_map(Type::inference_meta_root));
                }
            }
        });
        ty = result;
    }
    // Discount one occurrence per tagged arrow. Anything left was also
    // passed as data or as the effects of an unrelated callback.
    for root in &rows {
        if let Some(i) = occurrences.iter().position(|m| m == root) {
            occurrences.swap_remove(i);
        }
    }
    rows.retain(|root| !occurrences.contains(root));
    rows
}

pub(super) fn strip_wrapper(mut ty: &Type) -> &Type {
    while let Type::Bounded { ty: inner, .. } = ty {
        ty = inner;
    }
    ty
}

pub(super) fn peel_fun(mut ty: &Type) -> Option<(Type, Option<Effects>, Type)> {
    loop {
        match ty {
            Type::Bounded { ty: inner, .. } | Type::Captured { ty: inner, .. } => ty = inner,
            Type::Fun {
                param,
                effects,
                result,
                ..
            } => {
                return Some((
                    (**param).clone(),
                    effects.as_deref().cloned(),
                    (**result).clone(),
                ));
            }
            _ => return None,
        }
    }
}

fn relabel_elem(label: &Elem, t: &Type) -> Elem {
    let current = match label {
        Elem::Capture(_) => capture_label(t),
        Elem::Error(_) => error_label(t),
        Elem::Service(_) => service_label(t),
        Elem::Provided(inner) => Some(Elem::Provided(Box::new(relabel_elem(inner, t)))),
        Elem::Named(_) | Elem::Live | Elem::Owner | Elem::ProvidedAny => None,
    };
    current.unwrap_or_else(|| label.clone())
}

fn subst_row(row: &Row, subst: &HashMap<String, Type>) -> Row {
    Row {
        entries: row
            .entries
            .iter()
            .map(|(l, t)| {
                let next = subst_type(t, subst);
                (relabel_elem(l, &next), next)
            })
            .collect(),
        tail: row.tail.as_ref().map(|t| Box::new(subst_type(t, subst))),
        optional: row.optional.clone(),
        written: row.written.clone(),
    }
}

pub(super) fn subst_type(ty: &Type, subst: &HashMap<String, Type>) -> Type {
    match ty {
        Type::Var(name) => subst.get(name).cloned().unwrap_or_else(|| ty.clone()),
        Type::Row(row) => Type::Row(subst_row(row, subst)),
        Type::Record(row) => Type::Record(subst_row(row, subst)),
        Type::Forall {
            vars,
            constraints,
            body,
        } => {
            let mut inner = subst.clone();
            for b in vars {
                inner.remove(&b.name);
            }
            Type::Forall {
                vars: vars.clone(),
                constraints: constraints.iter().map(|c| subst_type(c, &inner)).collect(),
                body: Box::new(subst_type(body, &inner)),
            }
        }
        other => other.map_children(&mut |c| subst_type(c, subst)),
    }
}
