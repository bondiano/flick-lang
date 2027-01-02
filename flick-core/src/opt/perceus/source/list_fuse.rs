//! Single-use pipeline fusion before Perceus lowering (`#2114`, `#2561`).
//!
//! Reuses `flick_backend_support::opt::fuse_list` so VM-lowered `List`,
//! `Bytes`, `OwnedArray`/`Slice`, and `Seq` pipelines execute in a single
//! allocation-free loop, while keeping generic materialization whenever
//! callbacks can race on failure, mutate/alias views, carry cleanup protocols,
//! escape, or shadow standard library modules.

use std::collections::BTreeSet;
use std::ptr;

use flick_backend_support::Known;
use flick_backend_support::opt::fuse_list::{self, FusionReport};
use flick_ir::{Dict, Expr, ExprKind, Item, ItemKind, Lang, LangItem, Module};

use crate::ir::builtins::builtin_module_of;
use crate::ir::memory::Name;

const FUSED_ROLES: &[Lang] = &[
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
    Lang::SeqRange,
    Lang::SeqRangeTo,
    Lang::SeqFrom,
    Lang::SeqMap,
    Lang::SeqFilter,
    Lang::SeqTake,
    Lang::SeqToList,
    Lang::SeqCollect,
];

/// Context for fusing canonical stdlib pipelines in one definition.
pub(super) struct ListFuseContext<'a> {
    known: &'a Known<'a>,
    pub(super) fresh: usize,
    report: Option<FusionReport>,
}

/// What fusion may trust of the lowered modules: any non-canonical, external,
/// or user-overridden one is an `own` module, whose lang roles and stdlib
/// helpers are none.
pub(super) fn trusted<'a>(
    lang_table: &'a [LangItem],
    module_vec: &[&Module],
    external_globals: &BTreeSet<Name>,
) -> Known<'a> {
    let mut own = Vec::new();
    for &module in module_vec {
        let has_external = external_globals.iter().any(|g| g.module == module.name);
        let canonical = !has_external
            && (module.package.is_none() || module.package.as_deref() == Some("std"))
            && builtin_module_of(&module.name, false)
                .is_some_and(|b| module_matches_builtin(module, &b.module));
        if !canonical {
            own.push(module.name.as_str());
        }
    }
    Known::of_program(lang_table, &own)
}

impl<'a> ListFuseContext<'a> {
    pub(super) fn new(known: &'a Known<'a>, collect_report: bool) -> Self {
        Self {
            known,
            fresh: 0,
            report: collect_report.then(FusionReport::default),
        }
    }

    /// Consumes the context and returns any collected [`FusionReport`].
    pub(super) fn into_report(self) -> FusionReport {
        self.report.unwrap_or_default()
    }

    /// Adds what the context of a definition lowered on its own reports.
    pub(super) fn add_report(&mut self, definition: Self) {
        if let (Some(all), Some(report)) = (&mut self.report, definition.report) {
            all.merge(report);
        }
    }

    /// Whether `module` matched the canonical built-in stdlib module (not shadowed).
    pub(super) fn is_canonical_builtin(&self, module: &str) -> bool {
        self.known.builtin(module)
    }

    /// Fuses eligible pipelines inside `expr` when owned by a non-stdlib
    /// collection module, returning `Some(rewritten)` only if `expr` changed.
    pub(super) fn fuse_expr(&mut self, owner: &Name, expr: &Expr) -> Option<Expr> {
        if is_fused_stdlib_module(&owner.module) {
            return None;
        }
        if !mentions_pipeline_combinator(expr, self.known) {
            return None;
        }
        let mut cloned = expr.clone();
        if fuse_list::fuse_with_report(
            &mut cloned,
            &mut self.fresh,
            self.known,
            fuse_list::FuseMode::MultiStepRange,
            self.report.as_mut(),
        ) {
            Some(cloned)
        } else {
            None
        }
    }
}

fn is_fused_stdlib_module(module: &str) -> bool {
    matches!(module, "List" | "OwnedArray.Core" | "Seq")
        || module.starts_with("List.")
        || module.starts_with("Seq.")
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
        // `@native "flick:*" "..." when vm` replaces a stdlib Value with a
        // canonical kernel Foreign when compiled for the VM target (e.g.
        // `Bytes.get` -> `flick:rt/bytesAt`).
        (
            ItemKind::Foreign(fa),
            ItemKind::Value {
                name: nb,
                dicts: db,
                ..
            },
        )
        | (
            ItemKind::Value {
                name: nb,
                dicts: db,
                ..
            },
            ItemKind::Foreign(fa),
        ) => {
            fa.name == *nb
                && fa.dicts == db.len()
                && fa
                    .binding
                    .module_export()
                    .is_some_and(|(m, _)| m.starts_with("flick:"))
        }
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

fn mentions_pipeline_combinator(expr: &Expr, known: &Known<'_>) -> bool {
    match &expr.kind {
        ExprKind::Global { module, name, .. } => {
            if FUSED_ROLES.iter().any(|&role| known.is(role, module, name)) {
                return true;
            }
            if known.builtin(module) && is_extended_pipeline_global(module, name) {
                return true;
            }
        }
        ExprKind::Method {
            dict: Dict::Instance { module, .. },
            name,
            ..
        } if module == "Bytes" && known.builtin("Bytes") && name == "to_seq" => {
            return true;
        }
        _ => {}
    }
    let mut found = false;
    expr.each_child(&mut |child| {
        if !found && mentions_pipeline_combinator(child, known) {
            found = true;
        }
    });
    found
}

fn is_extended_pipeline_global(module: &str, name: &str) -> bool {
    match module {
        "Bytes" => matches!(name, "to_list" | "bytes_to_seq"),
        "OwnedArray" | "OwnedArray.Core" => matches!(
            name,
            "into_list" | "raw_into_list" | "slice_to_list" | "raw_slice_to_list"
        ),
        "List" | "List.Slice" => matches!(
            name,
            "take_while"
                | "map"
                | "map_effect"
                | "filter"
                | "filter_map"
                | "fold_left"
                | "fold_effect"
                | "each"
                | "each_effect"
        ),
        "List.Core" => matches!(
            name,
            "map"
                | "map_effect"
                | "filter"
                | "filter_map"
                | "fold_left"
                | "fold_effect"
                | "each"
                | "each_effect"
        ),
        "Seq" => matches!(
            name,
            "map"
                | "filter"
                | "filter_map"
                | "take"
                | "take_while"
                | "fold_pure"
                | "fold"
                | "fold_effect"
                | "each"
                | "each_effect"
                | "any"
                | "all"
                | "find"
                | "first"
                | "to_list"
                | "collect"
                | "range"
                | "range_to"
                | "from"
                | "of_list"
                | "unfold"
                | "singleton"
                | "empty"
        ),
        _ => false,
    }
}
