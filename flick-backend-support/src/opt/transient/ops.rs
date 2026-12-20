//! Recognition of persistent collection update calls and list folds in typed IR.

use crate::Known;
use crate::ir::{Binding, Expr, ExprKind, ItemKind, Lang, Module, Stage};

use super::{CollectionKind, UpdateOp};

/// A recognized single-step collection update call.
#[derive(Debug, Clone)]
pub struct UpdateCall<'a> {
    pub collection: CollectionKind,
    pub op: UpdateOp,
    /// Stage of the final application (`Stage::Pure`, or `Sync`/`Runtime` for effectful `modify`).
    pub stage: Stage,
    /// Non-collection arguments in source order (`[k, v]`, `[k]`, `[k, f]`, `[opts, node]`).
    pub args: Vec<&'a Expr>,
    /// The collection expression being updated (always the final curried argument).
    pub target: &'a Expr,
    /// Whether the collection argument was supplied via `|>` (`arg_first: true`).
    pub piped: bool,
}

/// A recognized `List.fold_left` or `List.fold_right` application.
#[derive(Debug, Clone, Copy)]
pub struct FoldCall<'a> {
    pub right: bool,
    pub stage: Stage,
    pub cb: &'a Expr,
    pub init: &'a Expr,
    pub xs: &'a Expr,
    pub piped: bool,
}

/// Matches a collection update call (`HashMap.{insert,remove,modify}`,
/// `HashSet.{insert,remove}`, `Trie.{insert,remove,modify}`,
/// `HashRing.{add,remove}`), in either direct or piped (`|>`) application form.
#[must_use]
pub fn match_update_call<'a>(
    e: &'a Expr,
    builtins: &[&Module],
    current_module: &str,
) -> Option<UpdateCall<'a>> {
    let (head_expr, piped_arg, outer_stage) = match &e.kind {
        ExprKind::App {
            func,
            arg,
            stage,
            arg_first: true,
        } => (func.as_ref(), Some(arg.as_ref()), *stage),
        ExprKind::App {
            stage,
            arg_first: false,
            ..
        } => (e, None, *stage),
        _ => return None,
    };
    let (head, spine) = head_expr.spine();
    let (module, name) = global_head(head)?;
    if module == current_module {
        return None;
    }
    let (collection, op, arity) = classify_update_head(module, name, builtins)?;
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
    Some(UpdateCall {
        collection,
        op,
        stage: outer_stage,
        args,
        target,
        piped: piped_arg.is_some(),
    })
}

/// Matches a `List.fold_left` or `List.fold_right` call, direct or piped.
#[must_use]
pub fn match_fold_call<'a>(e: &'a Expr, lang: &Known<'_>) -> Option<FoldCall<'a>> {
    let (head_expr, piped_arg, outer_stage) = match &e.kind {
        ExprKind::App {
            func,
            arg,
            stage,
            arg_first: true,
        } => (func.as_ref(), Some(arg.as_ref()), *stage),
        ExprKind::App {
            stage,
            arg_first: false,
            ..
        } => (e, None, *stage),
        _ => return None,
    };
    let (head, spine) = head_expr.spine();
    let (module, name) = global_head(head)?;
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
        ([(cb, Stage::Pure), (init, Stage::Pure), (xs, _)], None) => Some(FoldCall {
            right,
            stage: outer_stage,
            cb,
            init,
            xs,
            piped: false,
        }),
        ([(cb, Stage::Pure), (init, Stage::Pure)], Some(xs)) => Some(FoldCall {
            right,
            stage: outer_stage,
            cb,
            init,
            xs,
            piped: true,
        }),
        _ => None,
    }
}

fn global_head(head: &Expr) -> Option<(&str, &str)> {
    match &head.kind {
        ExprKind::Global { module, name, .. } => Some((module.as_str(), name.as_str())),
        ExprKind::Dicts(inner, dicts) if dicts.is_empty() => match &inner.kind {
            ExprKind::Global { module, name, .. } => Some((module.as_str(), name.as_str())),
            _ => None,
        },
        _ => None,
    }
}

fn classify_update_head(
    module: &str,
    name: &str,
    builtins: &[&Module],
) -> Option<(CollectionKind, UpdateOp, usize)> {
    if let Some(hit) = classify_direct_std(module, name) {
        return Some(hit);
    }
    resolve_builtin_foreign(module, name, builtins, 0)
}

fn classify_direct_std(module: &str, name: &str) -> Option<(CollectionKind, UpdateOp, usize)> {
    match (module, name) {
        ("HashMap", "insert") => Some((CollectionKind::HashMap, UpdateOp::Insert, 3)),
        ("HashMap", "remove") => Some((CollectionKind::HashMap, UpdateOp::Remove, 2)),
        ("HashMap", "modify") => Some((CollectionKind::HashMap, UpdateOp::Modify, 3)),
        ("HashSet", "insert") => Some((CollectionKind::HashSet, UpdateOp::Insert, 2)),
        ("HashSet", "remove") => Some((CollectionKind::HashSet, UpdateOp::Remove, 2)),
        ("Trie", "insert") => Some((CollectionKind::Trie, UpdateOp::Insert, 3)),
        ("Trie", "remove") => Some((CollectionKind::Trie, UpdateOp::Remove, 2)),
        ("Trie", "modify") => Some((CollectionKind::Trie, UpdateOp::Modify, 3)),
        ("HashRing", "add") => Some((CollectionKind::HashRing, UpdateOp::Add, 3)),
        ("HashRing", "remove") => Some((CollectionKind::HashRing, UpdateOp::Remove, 2)),
        _ => None,
    }
}

fn resolve_builtin_foreign(
    module: &str,
    name: &str,
    builtins: &[&Module],
    depth: usize,
) -> Option<(CollectionKind, UpdateOp, usize)> {
    if depth > 3 {
        return None;
    }
    let m = builtins.iter().copied().find(|m| m.name == module)?;
    for item in &m.items {
        match &item.kind {
            ItemKind::Foreign(f) if f.name == name && f.dicts == 0 => {
                if let Binding::Module { from, name: export } = &f.binding {
                    return classify_foreign_export(from, export);
                }
                return None;
            }
            ItemKind::Value {
                name: item_name,
                dicts,
                body,
                ..
            } if item_name == name && dicts.is_empty() => {
                let (m2, n2) = global_head(body)?;
                return classify_direct_std(m2, n2)
                    .or_else(|| resolve_builtin_foreign(m2, n2, builtins, depth + 1));
            }
            _ => {}
        }
    }
    None
}

fn classify_foreign_export(from: &str, export: &str) -> Option<(CollectionKind, UpdateOp, usize)> {
    match (from, export) {
        ("flick:rt", "hashMapInsert") => Some((CollectionKind::HashMap, UpdateOp::Insert, 3)),
        ("flick:rt", "hashMapRemove") => Some((CollectionKind::HashMap, UpdateOp::Remove, 2)),
        ("flick:HashMap", "flickModify") => Some((CollectionKind::HashMap, UpdateOp::Modify, 3)),
        ("flick:rt", "hashSetInsert") => Some((CollectionKind::HashSet, UpdateOp::Insert, 2)),
        ("flick:rt", "hashSetRemove") => Some((CollectionKind::HashSet, UpdateOp::Remove, 2)),
        ("flick:rt", "trieInsert") => Some((CollectionKind::Trie, UpdateOp::Insert, 3)),
        ("flick:rt", "trieRemove") => Some((CollectionKind::Trie, UpdateOp::Remove, 2)),
        ("flick:rt", "trieModify") => Some((CollectionKind::Trie, UpdateOp::Modify, 3)),
        ("flick:rt", "hashRingAdd") => Some((CollectionKind::HashRing, UpdateOp::Add, 3)),
        ("flick:rt", "hashRingRemove") => Some((CollectionKind::HashRing, UpdateOp::Remove, 2)),
        _ => None,
    }
}
