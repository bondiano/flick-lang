//! Bounded edit-token transient collection session materialization before
//! Perceus lowering (`#2563`).
//!
//! Reuses `flick_backend_support::opt::transient::materialize_expr` so VM-lowered
//! `HashMap`, `HashSet`, `Trie`, and `HashRing` folds, fused `let mut` loops,
//! linear `let` chains, nested pipelines, and tail-recursive builders enter one
//! bounded transient session and freeze cleanly on exit.

use std::collections::BTreeSet;
use std::ptr;

use flick_backend_support::Known;
use flick_backend_support::opt::transient::{TransientCaps, materialize_expr};
use flick_ir::{Expr, ExprKind, Item, ItemKind, LangItem, Module};

use crate::ir::builtins::builtin_module_of;
use crate::ir::lang_items;
use crate::ir::memory::Name;

const COLLECTION_MODULES: &[&str] = &["HashMap", "HashSet", "Trie", "HashRing"];

/// Context for materializing bounded transient sessions during Perceus lowering.
pub(super) struct TransientSessionContext<'a> {
    lang_table: Vec<LangItem>,
    own: Vec<String>,
    builtins: Vec<&'a Module>,
    fresh: usize,
}

impl<'a> TransientSessionContext<'a> {
    /// Builds a transient-session context from the lowered module set. Any
    /// non-canonical or externally overridden module is recorded in `own` so
    /// user-shadowed collection modules are never rewritten.
    pub(super) fn new(module_vec: &[&'a Module], external_globals: &BTreeSet<Name>) -> Self {
        let mut own = Vec::new();
        for &module in module_vec {
            let has_external = external_globals.iter().any(|g| g.module == module.name);
            let canonical = !has_external
                && (module.package.is_none() || module.package.as_deref() == Some("std"))
                && builtin_module_of(&module.name, false)
                    .is_some_and(|b| module_matches_builtin(module, &b.module));
            if !canonical {
                own.push(module.name.clone());
            }
        }
        Self {
            lang_table: lang_items(),
            own,
            builtins: module_vec.to_vec(),
            fresh: 0,
        }
    }

    /// Materializes eligible transient sessions inside `expr`, returning
    /// `Some(rewritten)` only when at least one session was materialized.
    pub(super) fn materialize_for_global(&mut self, owner: &Name, expr: &Expr) -> Option<Expr> {
        if is_primitive_collection_impl(owner) {
            return None;
        }
        if !mentions_collection_update(expr) {
            return None;
        }
        let own_refs: Vec<&str> = self.own.iter().map(String::as_str).collect();
        let known = Known::of_program(&self.lang_table, &own_refs);
        materialize_expr(
            expr,
            &owner.module,
            Some(&owner.name),
            &self.builtins,
            &known,
            TransientCaps::ALL_VM,
            &mut self.fresh,
        )
        .map(|(rewritten, _stats)| rewritten)
    }
}

fn is_primitive_collection_impl(owner: &Name) -> bool {
    matches!(owner.module.as_str(), "HashMap" | "HashSet" | "Trie.Node")
        || (owner.module == "Trie" && matches!(owner.name.as_str(), "insert" | "remove" | "modify"))
        || (owner.module == "HashRing" && matches!(owner.name.as_str(), "add" | "remove"))
}

fn mentions_collection_update(expr: &Expr) -> bool {
    if let ExprKind::Global { module, name, .. } = &expr.kind
        && COLLECTION_MODULES.contains(&module.as_str())
        && matches!(name.as_str(), "insert" | "remove" | "modify" | "add")
    {
        return true;
    }
    let mut found = false;
    expr.each_child(&mut |child| {
        if !found && mentions_collection_update(child) {
            found = true;
        }
    });
    found
}

fn module_matches_builtin(module: &Module, builtin: &Module) -> bool {
    if ptr::eq(module, builtin) || module == builtin {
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
