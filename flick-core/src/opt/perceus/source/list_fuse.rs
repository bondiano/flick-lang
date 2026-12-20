//! Single-use `List` pipeline fusion before Perceus lowering (`#2114`).
//!
//! Reuses `flick_backend_support::opt::fuse_list` (proved in
//! `Formal/Equiv/ListFuse`) so VM-lowered `range`/`map`/`filter`/`fold_left`
//! chains execute in a single loop with zero intermediate list allocations,
//! while keeping generic materialization whenever callbacks can race on
//! failure, intermediates escape, or standard `List` bindings are shadowed.

use std::collections::BTreeSet;

use flick_backend_support::Known;
use flick_backend_support::opt::fuse_list;
use flick_ir::{Expr, ExprKind, Item, ItemKind, Lang, LangItem, Module};

use crate::ir::builtins::builtin_modules;
use crate::ir::lang_items;
use crate::ir::memory::Name;

const FUSED_LIST_ROLES: &[Lang] = &[
    Lang::ListRange,
    Lang::ListMap,
    Lang::ListFilter,
    Lang::ListFilterMap,
    Lang::ListTake,
    Lang::ListFoldLeft,
    Lang::ListLength,
    Lang::ListSum,
    Lang::ListAll,
    Lang::ListAny,
    Lang::ListCountBy,
    Lang::ListZip,
    Lang::ListZipWith,
];

/// Context for fusing canonical stdlib `List` pipelines during Perceus lowering.
pub(super) struct ListFuseContext {
    lang_table: Vec<LangItem>,
    own: Vec<String>,
    fresh: usize,
}

impl ListFuseContext {
    /// Builds a fusion context from the lowered module set, treating any
    /// non-canonical, external, or user-overridden module as an `own` module
    /// so its lang roles are never trusted for fusion.
    pub(super) fn new(module_vec: &[&Module], external_globals: &BTreeSet<Name>) -> Self {
        let builtins = builtin_modules();
        let mut own = Vec::new();
        for &module in module_vec {
            let has_external = external_globals.iter().any(|g| g.module == module.name);
            let canonical = !has_external
                && (module.package.is_none() || module.package.as_deref() == Some("std"))
                && builtins
                    .iter()
                    .find(|b| b.name == module.name)
                    .is_some_and(|b| module_matches_builtin(module, b));
            if !canonical {
                own.push(module.name.clone());
            }
        }
        Self {
            lang_table: lang_items(),
            own,
            fresh: 0,
        }
    }

    /// Fuses single-use `List` pipelines inside `expr` when owned by a
    /// non-`List` module, returning `Some(rewritten)` only if `expr` changed.
    pub(super) fn fuse_expr(&mut self, owner: &Name, expr: &Expr) -> Option<Expr> {
        if owner.module == "List" || owner.module.starts_with("List.") {
            return None;
        }
        let own_refs: Vec<&str> = self.own.iter().map(String::as_str).collect();
        let known = Known::of_program(&self.lang_table, &own_refs);
        if !mentions_list_combinator(expr, &known) {
            return None;
        }
        let mut cloned = expr.clone();
        if fuse_list::fuse_with(
            &mut cloned,
            &mut self.fresh,
            &known,
            fuse_list::FuseMode::MultiStepRange,
        ) {
            Some(cloned)
        } else {
            None
        }
    }
}

fn module_matches_builtin(module: &Module, builtin: &Module) -> bool {
    if module == builtin {
        return true;
    }
    if module.items.len() != builtin.items.len()
        || module.exports.values.len() != builtin.exports.values.len()
    {
        return false;
    }
    module
        .items
        .iter()
        .zip(&builtin.items)
        .all(|(a, b)| item_matches_builtin(a, b))
}

fn item_matches_builtin(a: &Item, b: &Item) -> bool {
    match (&a.kind, &b.kind) {
        (ItemKind::Foreign(fa), ItemKind::Foreign(fb)) => {
            fa.name == fb.name
                && fa.mode == fb.mode
                && fa.arity == fb.arity
                && fa.dicts == fb.dicts
                && fa.binding.module_export() == fb.binding.module_export()
        }
        (
            ItemKind::Value {
                name: na,
                dicts: da,
                ..
            },
            ItemKind::Value {
                name: nb,
                dicts: db,
                ..
            },
        ) => na == nb && da.len() == db.len(),
        (ItemKind::Constructor(ca), ItemKind::Constructor(cb)) => {
            ca.name == cb.name && ca.ty == cb.ty && ca.arity == cb.arity
        }
        (ItemKind::Instance { info: ia, .. }, ItemKind::Instance { info: ib, .. }) => {
            ia.name == ib.name && ia.module == ib.module
        }
        (ItemKind::Service { name: na, .. }, ItemKind::Service { name: nb, .. }) => na == nb,
        (ItemKind::Destructure { .. }, ItemKind::Destructure { .. }) => true,
        _ => false,
    }
}

fn mentions_list_combinator(expr: &Expr, known: &Known<'_>) -> bool {
    if let ExprKind::Global { module, name, .. } = &expr.kind
        && FUSED_LIST_ROLES
            .iter()
            .any(|&role| known.is(role, module, name))
    {
        return true;
    }
    let mut found = false;
    expr.each_child(&mut |child| {
        if !found && mentions_list_combinator(child, known) {
            found = true;
        }
    });
    found
}
