//! Bounded AST predicates, node-cap checks, and structural hashing for
//! cacheable types, dictionaries, and equalities.

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::mem;

use super::{MAX_CACHED_DICT_NODES, MAX_GOAL_NODES};
use crate::types::classes::Dict;
use crate::types::elem::{Atom, Elem};
use crate::types::ty::{Index, Type};
use crate::types::unify::Equality;

/// True when `c` has no metas, variables, skolems, errors, or blocked
/// type-level calls, and stays within the goal node cap.
pub(super) fn is_strictly_ground(c: &Type) -> bool {
    let mut budget = MAX_GOAL_NODES;
    is_ground_inner(c, &mut budget)
}

/// True when `dict` contains `Dict::Error`, `Dict::Site`, or `Dict::Lambda`.
pub(super) fn has_error_site_or_lambda(dict: &Dict) -> bool {
    match dict {
        Dict::Error | Dict::Site { .. } | Dict::Lambda { .. } => true,
        Dict::Super { dict, .. } => has_error_site_or_lambda(dict),
        Dict::Apply { func, args } => {
            has_error_site_or_lambda(func) || args.iter().any(has_error_site_or_lambda)
        }
        Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
            args.iter().any(has_error_site_or_lambda)
        }
        Dict::Given(_)
        | Dict::Value { .. }
        | Dict::Opened { .. }
        | Dict::Field(_)
        | Dict::Primitive { .. } => false,
    }
}

/// True when `dict` has at most `MAX_CACHED_DICT_NODES` AST nodes.
pub(super) fn dict_nodes_within_limit(dict: &Dict) -> bool {
    fn walk(dict: &Dict, budget: &mut usize) -> bool {
        let Some(rem) = budget.checked_sub(1) else {
            return false;
        };
        *budget = rem;
        match dict {
            Dict::Super { dict, .. } | Dict::Lambda { body: dict, .. } => walk(dict, budget),
            Dict::Apply { func, args } => {
                walk(func, budget) && args.iter().all(|a| walk(a, budget))
            }
            Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
                args.iter().all(|a| walk(a, budget))
            }
            Dict::Given(_)
            | Dict::Value { .. }
            | Dict::Opened { .. }
            | Dict::Field(_)
            | Dict::Primitive { .. }
            | Dict::Site { .. }
            | Dict::Error => true,
        }
    }

    let mut budget = MAX_CACHED_DICT_NODES;
    walk(dict, &mut budget)
}

pub(super) fn is_quant_param_name(name: &str) -> bool {
    name.strip_prefix("$q")
        .is_some_and(|rest| !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()))
}

pub(super) fn intern_leaf(leaves: &mut Vec<Dict>, dict: &Dict) -> usize {
    if let Some(idx) = leaves.iter().position(|existing| existing == dict) {
        idx
    } else {
        let idx = leaves.len();
        leaves.push(dict.clone());
        idx
    }
}

pub(super) fn equalities_match_pairs(pairs: &[(u32, Type)], equalities: &[Equality]) -> bool {
    pairs.len() == equalities.len()
        && pairs
            .iter()
            .zip(equalities)
            .all(|((s, ty), eq)| *s == eq.skolem && ty == &eq.ty)
}

pub(super) fn hash_value(val: &impl Hash) -> u64 {
    let mut hasher = DefaultHasher::new();
    val.hash(&mut hasher);
    hasher.finish()
}

pub(super) fn hash_dict(dict: &Dict, state: &mut impl Hasher) {
    mem::discriminant(dict).hash(state);
    match dict {
        Dict::Instance { module, name, args } => {
            module.hash(state);
            name.hash(state);
            args.len().hash(state);
            for a in args {
                hash_dict(a, state);
            }
        }
        Dict::Given(s) | Dict::Field(s) => s.hash(state),
        Dict::Value { module, name } => {
            module.hash(state);
            name.hash(state);
        }
        Dict::Opened { binder, field } => {
            binder.hash(state);
            field.hash(state);
        }
        Dict::Super { dict, class } => {
            class.hash(state);
            hash_dict(dict, state);
        }
        Dict::Lambda { params, body } => {
            params.hash(state);
            hash_dict(body, state);
        }
        Dict::Apply { func, args } => {
            hash_dict(func, state);
            args.len().hash(state);
            for a in args {
                hash_dict(a, state);
            }
        }
        Dict::Structural { class, fields } => {
            class.hash(state);
            fields.len().hash(state);
            for f in fields {
                hash_dict(f, state);
            }
        }
        Dict::Primitive { constraint, labels } => {
            constraint.hash(state);
            labels.hash(state);
        }
        Dict::Site { place, definition } => {
            place.hash(state);
            definition.hash(state);
        }
        Dict::Error => {}
    }
}

fn elem_is_ground(elem: &Elem) -> bool {
    match elem {
        Elem::Named(_) | Elem::Live | Elem::Owner | Elem::ProvidedAny => true,
        Elem::Provided(inner) => elem_is_ground(inner),
        Elem::Capture(_) | Elem::Error(_) | Elem::Service(_) => false,
    }
}

fn is_ground_inner(ty: &Type, budget: &mut usize) -> bool {
    let Some(rem) = budget.checked_sub(1) else {
        return false;
    };
    *budget = rem;
    match ty {
        Type::Meta(_) | Type::Skolem(_) | Type::Var(_) | Type::Error => false,
        Type::Con { .. } | Type::Symbol(_) => true,
        Type::Index(idx) => match &**idx {
            Index::Int(_) | Index::Char(_) => true,
            Index::List(items) => items.iter().all(|t| is_ground_inner(t, budget)),
            Index::Cons(h, t) => is_ground_inner(h, budget) && is_ground_inner(t, budget),
            Index::Succ(n) => is_ground_inner(n, budget),
            Index::Apply { .. } => false,
        },
        Type::App { head, arg } => is_ground_inner(head, budget) && is_ground_inner(arg, budget),
        Type::Fun {
            param,
            effects,
            result,
            ..
        } => {
            is_ground_inner(param, budget)
                && effects.as_ref().is_none_or(|e| {
                    is_ground_inner(&e.services, budget)
                        && is_ground_inner(&e.errors, budget)
                        && e.provides
                            .as_ref()
                            .is_none_or(|p| is_ground_inner(p, budget))
                })
                && is_ground_inner(result, budget)
        }
        Type::Erased(inner) => is_ground_inner(inner, budget),
        Type::Tuple(items) => items.iter().all(|t| is_ground_inner(t, budget)),
        Type::Record(row) | Type::Row(row) => {
            row.entries
                .iter()
                .all(|(e, t)| elem_is_ground(e) && is_ground_inner(t, budget))
                && row
                    .tail
                    .as_deref()
                    .is_none_or(|t| is_ground_inner(t, budget))
        }
        Type::Union(a, b) => is_ground_inner(a, budget) && is_ground_inner(b, budget),
        Type::Without { row, gone } => {
            gone.iter().all(elem_is_ground) && is_ground_inner(row, budget)
        }
        Type::Captured { ty, captures, .. } | Type::Bounded { ty, captures } => {
            is_ground_inner(ty, budget) && is_ground_inner(captures, budget)
        }
        Type::Forall {
            constraints, body, ..
        } => {
            constraints.iter().all(|c| is_ground_inner(c, budget)) && is_ground_inner(body, budget)
        }
        Type::Exists { contract, body, .. } => {
            is_ground_inner(contract, budget) && is_ground_inner(body, budget)
        }
    }
}

fn elem_is_cacheable(elem: &Elem, skolems: Option<&mut Vec<u32>>) -> bool {
    match elem {
        Elem::Named(_) | Elem::Live | Elem::Owner | Elem::ProvidedAny => true,
        Elem::Provided(inner) => elem_is_cacheable(inner, skolems),
        Elem::Capture(atom) | Elem::Error(atom) | Elem::Service(atom) => match atom {
            Atom::Meta(_) => false,
            Atom::Var(_) => true,
            Atom::Skolem(id) => {
                if let Some(list) = skolems
                    && !list.contains(id)
                {
                    list.push(*id);
                }
                true
            }
        },
    }
}

pub(super) fn is_cacheable_type(ty: &Type, budget: &mut usize) -> bool {
    check_cacheable_inner(ty, None, budget)
}

pub(super) fn collect_cacheable_skolems(
    ty: &Type,
    skolems: &mut Vec<u32>,
    budget: &mut usize,
) -> bool {
    check_cacheable_inner(ty, Some(skolems), budget)
}

fn check_cacheable_inner(
    ty: &Type,
    mut skolems: Option<&mut Vec<u32>>,
    budget: &mut usize,
) -> bool {
    let Some(rem) = budget.checked_sub(1) else {
        return false;
    };
    *budget = rem;
    match ty {
        Type::Meta(_) | Type::Error => false,
        Type::Skolem(id) => {
            if let Some(list) = skolems.as_deref_mut()
                && !list.contains(id)
            {
                list.push(*id);
            }
            true
        }
        Type::Con { .. } | Type::Var(_) | Type::Symbol(_) => true,
        Type::Index(idx) => match &**idx {
            Index::Int(_) | Index::Char(_) => true,
            Index::List(items) => items
                .iter()
                .all(|t| check_cacheable_inner(t, skolems.as_deref_mut(), budget)),
            Index::Cons(h, t) => {
                check_cacheable_inner(h, skolems.as_deref_mut(), budget)
                    && check_cacheable_inner(t, skolems.as_deref_mut(), budget)
            }
            Index::Succ(n) => check_cacheable_inner(n, skolems, budget),
            Index::Apply { .. } => false,
        },
        Type::App { head, arg } => {
            check_cacheable_inner(head, skolems.as_deref_mut(), budget)
                && check_cacheable_inner(arg, skolems, budget)
        }
        Type::Fun {
            param,
            effects,
            result,
            ..
        } => {
            check_cacheable_inner(param, skolems.as_deref_mut(), budget)
                && effects.as_ref().is_none_or(|e| {
                    check_cacheable_inner(&e.services, skolems.as_deref_mut(), budget)
                        && check_cacheable_inner(&e.errors, skolems.as_deref_mut(), budget)
                        && e.provides.as_ref().is_none_or(|p| {
                            check_cacheable_inner(p, skolems.as_deref_mut(), budget)
                        })
                })
                && check_cacheable_inner(result, skolems, budget)
        }
        Type::Erased(inner) => check_cacheable_inner(inner, skolems, budget),
        Type::Tuple(items) => items
            .iter()
            .all(|t| check_cacheable_inner(t, skolems.as_deref_mut(), budget)),
        Type::Record(row) | Type::Row(row) => {
            row.entries.iter().all(|(e, t)| {
                elem_is_cacheable(e, skolems.as_deref_mut())
                    && check_cacheable_inner(t, skolems.as_deref_mut(), budget)
            }) && row
                .tail
                .as_deref()
                .is_none_or(|t| check_cacheable_inner(t, skolems, budget))
        }
        Type::Union(a, b) => {
            check_cacheable_inner(a, skolems.as_deref_mut(), budget)
                && check_cacheable_inner(b, skolems, budget)
        }
        Type::Without { row, gone } => {
            gone.iter()
                .all(|e| elem_is_cacheable(e, skolems.as_deref_mut()))
                && check_cacheable_inner(row, skolems, budget)
        }
        Type::Captured { ty, captures, .. } | Type::Bounded { ty, captures } => {
            check_cacheable_inner(ty, skolems.as_deref_mut(), budget)
                && check_cacheable_inner(captures, skolems, budget)
        }
        Type::Forall {
            constraints, body, ..
        } => {
            constraints
                .iter()
                .all(|c| check_cacheable_inner(c, skolems.as_deref_mut(), budget))
                && check_cacheable_inner(body, skolems, budget)
        }
        Type::Exists { contract, body, .. } => {
            check_cacheable_inner(contract, skolems.as_deref_mut(), budget)
                && check_cacheable_inner(body, skolems, budget)
        }
    }
}
