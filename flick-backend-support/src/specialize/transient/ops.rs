//! Collection update and fold call recognition over [`super::super::SpecExpr`].

use std::collections::BTreeMap;

use flick_ir::{Lang, Stage};

use crate::Known;
use crate::opt::transient::{CollectionKind, UpdateOp};

use super::super::{SpecExpr, SpecExprKind, SpecParam, SpecPat, SpecializedDef, SymbolId};

pub(super) struct SpecUpdateCall<'a> {
    pub(super) collection: CollectionKind,
    pub(super) op: UpdateOp,
    pub(super) args: Vec<&'a SpecExpr>,
    pub(super) target: &'a SpecExpr,
    pub(super) piped: bool,
}

pub(super) struct SpecFoldCall<'a> {
    pub(super) right: bool,
    pub(super) cb: &'a SpecExpr,
    pub(super) init: &'a SpecExpr,
    pub(super) xs: &'a SpecExpr,
    pub(super) piped: bool,
}

pub(super) fn spec_spine(mut e: &SpecExpr) -> (&SpecExpr, Vec<(&SpecExpr, Stage)>) {
    let mut args = Vec::new();
    while let SpecExprKind::App {
        func,
        arg,
        stage,
        arg_first: false,
    } = &e.kind
    {
        args.push((arg.as_ref(), *stage));
        e = func.as_ref();
    }
    args.reverse();
    (e, args)
}

pub(super) fn resolve_head<'a>(
    head: &'a SpecExpr,
    defs: &'a BTreeMap<SymbolId, SpecializedDef>,
) -> Option<(&'a str, &'a str)> {
    match &head.kind {
        SpecExprKind::CallDirect { target, dicts } if dicts.is_empty() => {
            let def = defs.get(target)?;
            Some((def.source.0.as_str(), def.source.1.as_str()))
        }
        SpecExprKind::CallForeign {
            module,
            name,
            dicts,
            ..
        } if dicts.is_empty() => Some((module.as_str(), name.as_str())),
        SpecExprKind::Dicts(inner, dicts) if dicts.is_empty() => resolve_head(inner, defs),
        _ => None,
    }
}

fn resolve_foreign_head(head: &SpecExpr) -> Option<(&str, &str)> {
    match &head.kind {
        SpecExprKind::CallForeign {
            module,
            name,
            dicts,
            ..
        } if dicts.is_empty() => Some((module.as_str(), name.as_str())),
        SpecExprKind::Dicts(inner, dicts) if dicts.is_empty() => resolve_foreign_head(inner),
        _ => None,
    }
}

pub(super) fn classify_spec_update(
    module: &str,
    name: &str,
) -> Option<(CollectionKind, UpdateOp, usize)> {
    match (module, name) {
        ("HashMap", "insert") | ("flick:rt", "hashMapInsert") => {
            Some((CollectionKind::HashMap, UpdateOp::Insert, 3))
        }
        ("HashMap", "remove") | ("flick:rt", "hashMapRemove") => {
            Some((CollectionKind::HashMap, UpdateOp::Remove, 2))
        }
        ("HashMap", "modify") | ("flick:HashMap", "flickModify") => {
            Some((CollectionKind::HashMap, UpdateOp::Modify, 3))
        }
        ("HashSet", "insert") | ("flick:rt", "hashSetInsert") => {
            Some((CollectionKind::HashSet, UpdateOp::Insert, 2))
        }
        ("HashSet", "remove") | ("flick:rt", "hashSetRemove") => {
            Some((CollectionKind::HashSet, UpdateOp::Remove, 2))
        }
        ("Trie", "insert") | ("flick:rt", "trieInsert") => {
            Some((CollectionKind::Trie, UpdateOp::Insert, 3))
        }
        ("Trie", "remove") | ("flick:rt", "trieRemove") => {
            Some((CollectionKind::Trie, UpdateOp::Remove, 2))
        }
        ("Trie", "modify") | ("flick:rt", "trieModify") => {
            Some((CollectionKind::Trie, UpdateOp::Modify, 3))
        }
        ("HashRing", "add") | ("flick:rt", "hashRingAdd") => {
            Some((CollectionKind::HashRing, UpdateOp::Add, 3))
        }
        ("HashRing", "remove") | ("flick:rt", "hashRingRemove") => {
            Some((CollectionKind::HashRing, UpdateOp::Remove, 2))
        }
        _ => None,
    }
}

pub(super) fn match_spec_update_call<'a>(
    e: &'a SpecExpr,
    _defs: &'a BTreeMap<SymbolId, SpecializedDef>,
    current_module: &str,
) -> Option<SpecUpdateCall<'a>> {
    let (head_expr, piped_arg, outer_stage) = match &e.kind {
        SpecExprKind::App {
            func,
            arg,
            stage,
            arg_first: true,
        } => (func.as_ref(), Some(arg.as_ref()), *stage),
        SpecExprKind::App {
            stage,
            arg_first: false,
            ..
        } => (e, None, *stage),
        _ => return None,
    };
    let (head, spine) = spec_spine(head_expr);
    let (module, name) = resolve_foreign_head(head)?;
    if module == current_module {
        return None;
    }
    let (collection, op, arity) = classify_spec_update(module, name)?;
    let total = spine.len() + usize::from(piped_arg.is_some());
    if total != arity {
        return None;
    }
    if piped_arg.is_some() {
        if spine.iter().any(|(_, s)| *s != Stage::Pure) {
            return None;
        }
    } else if spine[..spine.len() - 1]
        .iter()
        .any(|(_, s)| *s != Stage::Pure)
    {
        return None;
    }
    if op != UpdateOp::Modify && outer_stage != Stage::Pure {
        return None;
    }
    let (args, target) = if let Some(p) = piped_arg {
        (spine.iter().map(|(x, _)| *x).collect(), p)
    } else {
        let last = spine.last()?.0;
        let prefix = spine[..spine.len() - 1].iter().map(|(x, _)| *x).collect();
        (prefix, last)
    };
    Some(SpecUpdateCall {
        collection,
        op,
        args,
        target,
        piped: piped_arg.is_some(),
    })
}

pub(super) fn match_spec_fold_call<'a>(
    e: &'a SpecExpr,
    defs: &'a BTreeMap<SymbolId, SpecializedDef>,
    lang: &Known<'_>,
) -> Option<SpecFoldCall<'a>> {
    let (head_expr, piped_arg) = match &e.kind {
        SpecExprKind::App {
            func,
            arg,
            arg_first: true,
            ..
        } => (func.as_ref(), Some(arg.as_ref())),
        SpecExprKind::App {
            arg_first: false, ..
        } => (e, None),
        _ => return None,
    };
    let (head, spine) = spec_spine(head_expr);
    let (module, name) = resolve_head(head, defs)?;
    let right = if lang.is(Lang::ListFoldLeft, module, name)
        || (matches!(module, "List" | "List.Core")
            && matches!(name, "fold_left" | "fold_left_pure"))
    {
        false
    } else if matches!(module, "List" | "List.Core") && name == "fold_right" {
        true
    } else {
        return None;
    };
    match (spine.as_slice(), piped_arg) {
        ([(cb, Stage::Pure), (init, Stage::Pure), (xs, _)], None) => Some(SpecFoldCall {
            right,
            cb,
            init,
            xs,
            piped: false,
        }),
        ([(cb, Stage::Pure), (init, Stage::Pure)], Some(xs)) => Some(SpecFoldCall {
            right,
            cb,
            init,
            xs,
            piped: true,
        }),
        _ => None,
    }
}

pub(super) fn peel_spec_fold_lambda(
    cb: &SpecExpr,
    right: bool,
) -> Option<(&str, &SpecParam, &SpecExpr)> {
    let SpecExprKind::Lambda { params, body } = &cb.kind else {
        return None;
    };
    if params.len() == 2 && params[0].stage == Stage::Pure {
        let (acc, elem) = if right {
            (&params[1], &params[0])
        } else {
            (&params[0], &params[1])
        };
        if let SpecPat::Bind(name) = &acc.pat {
            return Some((name.as_str(), elem, body.as_ref()));
        }
    } else if params.len() == 1
        && params[0].stage == Stage::Pure
        && let SpecExprKind::Lambda {
            params: inner_params,
            body: inner_body,
        } = &body.kind
        && inner_params.len() == 1
    {
        let (acc, elem) = if right {
            (&inner_params[0], &params[0])
        } else {
            (&params[0], &inner_params[0])
        };
        if let SpecPat::Bind(name) = &acc.pat {
            return Some((name.as_str(), elem, inner_body.as_ref()));
        }
    }
    None
}
