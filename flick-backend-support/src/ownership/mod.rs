//! Target-independent ownership, loan, and storage-exclusivity analysis (`#1678`).
//!
//! Computes validated [`flick_ir::OwnershipSummary`] and [`flick_ir::OwnershipEvidence`]
//! facts from checked IR, tracks allocation and subobject provenance across matches,
//! destructuring, loops, and joins, and builds per-module optimization plans
//! ([`ModuleOwnershipPlan`]) for JS, Go, direct Wasm, and VM lowering.

pub mod dest_slot;
pub mod provenance;
pub mod summary;
#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, HashMap};
use std::ptr;

use flick_ir::{
    Expr, ExprKind, ItemKind, Module, OwnershipEvidence, OwnershipFact, OwnershipSummary,
    SubobjectPath,
};

pub use dest_slot::{ScratchSlotPlan, scalarize_private_scratch_slots};
pub use provenance::{ExclusiveUpdatePlan, ModuleOwnership, ReadLoanPlan};

/// What lies between the name of a function and the rest of the name that its
/// copy for certain types and instances has.
pub(crate) const COPY_MARK: &str = "$s_";

/// The function that `name` is a copy of, or else `name` itself.
pub fn source_of(name: &str) -> &str {
    name.split_once(COPY_MARK)
        .map_or(name, |(source, _)| source)
}

/// Deterministic per-module acceptance and decline counters for ownership analysis.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct OwnershipPlanStats {
    pub non_duplicable_moves: u32,
    pub exclusive_updates: u32,
    pub read_loans: u32,
    pub scratch_slots: u32,
    pub dest_aggregates: u32,
    pub declined_shared: u32,
    pub declined_sliced: u32,
    pub declined_captured: u32,
    pub declined_unknown_call: u32,
    pub declined_live_after_update: u32,
    pub declined_foreign_retain: u32,
    pub declined_cleanup: u32,
    pub declined_scratch_slots: u32,
}

impl OwnershipPlanStats {
    /// Total accepted optimization sites across moves, updates, loans, and scratch slots.
    #[must_use]
    pub const fn total_accepted(&self) -> u32 {
        self.non_duplicable_moves
            .saturating_add(self.exclusive_updates)
            .saturating_add(self.read_loans)
            .saturating_add(self.scratch_slots)
    }
}

/// Validated per-module ownership plan keyed by immutable IR expression pointer
/// identity (`*const Expr as usize`) for backend codegen.
#[derive(Debug, Default)]
pub struct ModuleOwnershipPlan {
    /// Cross-module retention and exclusivity summaries for this module's values.
    pub summaries: BTreeMap<String, OwnershipSummary>,
    /// Validated IR evidence claims suitable for `Module.exports.ownership_evidence`.
    pub evidence: Vec<OwnershipEvidence>,
    /// Record updates (`ExprKind::Update`) proven exclusive and dead after update.
    pub exclusive_updates: HashMap<usize, ExclusiveUpdatePlan>,
    /// Field reads (`ExprKind::Field`) or borrows proven read-only for a bounded scope.
    pub read_loans: HashMap<usize, ReadLoanPlan>,
    /// Local reads (`ExprKind::Local`) proven to move a non-duplicable handle.
    pub move_sites: HashMap<usize, String>,
    /// Private aggregate scratch slots / destination builders keyed by `Block` or `Lambda`.
    pub scratch_slots: HashMap<usize, Vec<ScratchSlotPlan>>,
    /// Deterministic acceptance/decline statistics.
    pub stats: OwnershipPlanStats,
}

impl ModuleOwnershipPlan {
    /// Returns an empty ownership plan.
    #[must_use]
    pub fn empty() -> Self {
        Self::default()
    }

    /// Analyzes `module` using checked non-duplicable parameter masks (when
    /// supplied by the type checker) and imported [`OwnershipSummary`] facts.
    #[must_use]
    pub fn analyze_module(
        module: &Module,
        imported: &dyn Fn(&str, &str) -> Option<OwnershipSummary>,
        non_duplicable_params: &BTreeMap<String, Vec<bool>>,
    ) -> Self {
        let summaries = summary::compute_module_summaries(module, imported, non_duplicable_params);
        let mut plan = Self {
            summaries,
            ..Self::default()
        };
        provenance::analyze_module_bodies(module, imported, non_duplicable_params, &mut plan);
        dest_slot::analyze_module_scratch_slots(module, &mut plan);
        plan
    }

    /// Analyzes `module` purely from checked IR types, existing validated export
    /// summaries, and imported summaries (used inside backend components).
    #[must_use]
    pub fn for_module(
        module: &Module,
        imported: &dyn Fn(&str, &str) -> Option<OwnershipSummary>,
    ) -> Self {
        Self::analyze_module(module, imported, &non_duplicable_params(module))
    }

    /// Returns the exclusive update plan for `expr` if proven exclusive.
    #[must_use]
    pub fn exclusive_update(&self, expr: &Expr) -> Option<&ExclusiveUpdatePlan> {
        self.exclusive_updates.get(&expr_key(expr))
    }

    /// Returns the read-only loan plan for `expr` if proven safe.
    #[must_use]
    pub fn read_loan(&self, expr: &Expr) -> Option<&ReadLoanPlan> {
        self.read_loans.get(&expr_key(expr))
    }

    /// Returns whether `expr` is a proven non-duplicable move read.
    #[must_use]
    pub fn is_move_site(&self, expr: &Expr) -> bool {
        self.move_sites.contains_key(&expr_key(expr))
    }

    /// Returns the approved scratch slot plans anchored at `block_or_lambda`.
    #[must_use]
    pub fn scratch_slots_at(&self, expr: &Expr) -> &[ScratchSlotPlan] {
        self.scratch_slots
            .get(&expr_key(expr))
            .map_or(&[], Vec::as_slice)
    }

    /// Records an exclusive fact on a subobject path for a module item.
    pub(crate) fn push_evidence(&mut self, claim: OwnershipEvidence) {
        if !self.evidence.contains(&claim) {
            self.evidence.push(claim);
        }
    }
}

/// The parameters that the exported values of `module` may not duplicate.
fn non_duplicable_params(module: &Module) -> BTreeMap<String, Vec<bool>> {
    let mut masks = BTreeMap::new();
    for exported in &module.exports.values {
        if let Some(summary) = &exported.ownership {
            let mask: Vec<bool> = summary.params.iter().map(|p| p.non_duplicable).collect();
            if mask.iter().any(|&b| b) {
                masks.insert(exported.name.clone(), mask);
            }
        }
    }
    masks
}

/// Stable pointer identity key for an immutable IR expression node.
#[must_use]
pub fn expr_key(expr: &Expr) -> usize {
    ptr::from_ref(expr) as usize
}

/// Returns whether an IR expression or parameter type denotes a non-duplicable
/// ownership handle (`Owned`, `Local`, or `StorageOwner::Exclusive`).
#[must_use]
pub fn type_is_non_duplicable(ty: Option<&flick_ir::IrType>) -> bool {
    let Some(ty) = ty else {
        return false;
    };
    if let Some(layout) = flick_ir::StorageLayout::from_type(ty) {
        return matches!(
            layout.owner,
            flick_ir::StorageOwner::Exclusive | flick_ir::StorageOwner::Local(_)
        );
    }
    match ty {
        flick_ir::IrType::Named { module, name, .. } => {
            module == "Prelude" && matches!(name.as_str(), "Owned" | "Local" | "Once")
        }
        _ => false,
    }
}

/// Returns whether a module item holds a valid exclusive claim for `(item, binding)`.
#[must_use]
pub fn item_has_exclusive_claim(module: &Module, item: &str, binding: &str) -> bool {
    module.exports.ownership_evidence.iter().any(|ev| {
        ev.item == item
            && matches!(ev.fact, OwnershipFact::ExclusiveAllocation { .. })
            && match &ev.site {
                flick_ir::OwnershipSite::RecordUpdate { binding: b, .. }
                | flick_ir::OwnershipSite::AggregateSlot { binding: b }
                | flick_ir::OwnershipSite::MoveLocal { binding: b } => b == binding,
                _ => false,
            }
    })
}

pub(crate) fn peel_dicts(mut expr: &Expr) -> &Expr {
    while let ExprKind::Dicts(inner, _) | ExprKind::Lift(inner, _) = &expr.kind {
        expr = inner;
    }
    expr
}

/// Peels every nested [`ExprKind::App`] regardless of `arg_first`, guaranteeing
/// `head` is never `ExprKind::App` (preventing infinite recursion on `|>` pipes).
pub(crate) fn app_spine(expr: &Expr) -> (&Expr, Vec<(&Expr, flick_ir::Stage)>) {
    let mut args = Vec::new();
    let mut head = expr;
    while let ExprKind::App {
        func, arg, stage, ..
    } = &head.kind
    {
        args.push((&**arg, *stage));
        head = func;
    }
    args.reverse();
    (head, args)
}

/// Extracts `(base, replacement_fields)` from a same-shape record update,
/// covering both internal [`ExprKind::Update`] and source-lowered closed
/// [`ExprKind::RecordOverlay`] (`{ ...base; f = v }`).
#[must_use]
pub fn record_update_parts(expr: &Expr) -> Option<(&Expr, &[(String, Expr)])> {
    match &expr.kind {
        ExprKind::Update(base, fields) => Some((base, fields.as_slice())),
        ExprKind::RecordOverlay(base, right) => {
            let ExprKind::Record(fields) = &right.kind else {
                return None;
            };
            let flick_ir::IrType::Record {
                fields: base_fields,
                tail: None,
            } = base.ty.as_deref()?
            else {
                return None;
            };
            let same_shape = fields.iter().all(|(label, val)| {
                base_fields.iter().any(|(existing, field_ty)| {
                    existing == label && val.ty.as_ref().is_none_or(|ty| ty == field_ty)
                })
            });
            same_shape.then_some((base.as_ref(), fields.as_slice()))
        }
        _ => None,
    }
}

pub(crate) fn foreign_retentions(
    module: &Module,
) -> BTreeMap<(&str, &str), Option<flick_ir::Retention>> {
    let mut map = BTreeMap::new();
    for item in &module.items {
        if let ItemKind::Foreign(f) = &item.kind {
            map.insert((module.name.as_str(), f.name.as_str()), f.adapter.retention);
        }
    }
    map
}

pub(crate) fn pat_binders(pat: &flick_ir::Pat) -> Vec<&str> {
    let mut out = Vec::new();
    pat.binders(&mut out);
    out
}

pub(crate) fn is_slice_global(module: &str, name: &str) -> bool {
    matches!(
        (module, name),
        (
            "List" | "List.Slice" | "List.Core",
            "slice" | "take" | "drop" | "take_right" | "drop_right" | "tail" | "init" | "split_at"
        ) | ("Bytes" | "Bytes.Slice" | "Chunk", "slice" | "take" | "drop")
    )
}

pub(crate) fn is_cleanup_or_async_global(module: &str, name: &str) -> bool {
    matches!(
        (module, name),
        (
            "Scope",
            "defer" | "on_exit" | "errdefer" | "acquire" | "acquire_in" | "fork" | "spawn"
        ) | ("Task", "spawn" | "fork" | "race")
    )
}

pub(crate) fn is_primitive_scalar(ty: Option<&flick_ir::IrType>) -> bool {
    let Some(flick_ir::IrType::Named { module, name, args }) = ty else {
        return false;
    };
    args.is_empty()
        && module == "Prelude"
        && matches!(
            name.as_str(),
            "Int" | "Float" | "Bool" | "Unit" | "Char" | "Ordering"
        )
}

pub(crate) fn root_path() -> SubobjectPath {
    SubobjectPath::root()
}

/// Reconciles `module.exports.values[*].ownership` and
/// `module.exports.ownership_evidence` against the current `ItemKind::Value`
/// items in `module.items` after `@native` selection, target pruning, or
/// release optimization so stale summaries and claims are dropped fail-closed.
pub fn reconcile_module_ownership(module: &mut Module) {
    let mut value_arities: BTreeMap<String, usize> = BTreeMap::new();
    for item in &module.items {
        if let ItemKind::Value { name, body, .. } = &item.kind {
            let mut arity = 0usize;
            let mut cur = peel_dicts(body);
            while let ExprKind::Lambda {
                params,
                body: inner,
            } = &cur.kind
            {
                arity += params.len();
                cur = peel_dicts(inner);
            }
            value_arities.insert(name.clone(), arity);
        }
    }
    for exported in &mut module.exports.values {
        let Some(summary) = &exported.ownership else {
            continue;
        };
        let keep = value_arities
            .get(&exported.name)
            .is_some_and(|&arity| arity == summary.params.len());
        if !keep {
            exported.ownership = None;
        }
    }
    let plan = ModuleOwnershipPlan::for_module(module, &|_, _| None);
    let mut refreshed = plan.evidence;
    for ev in &module.exports.ownership_evidence {
        if let flick_ir::OwnershipSite::Storage { op, .. } = &ev.site
            && module.items.iter().any(|item| {
                matches!(&item.kind, ItemKind::Value { name, body, .. } if name == &ev.item && expr_has_storage_op(body, op))
            })
            && !refreshed.contains(ev)
        {
            refreshed.push(ev.clone());
        }
    }
    module.exports.ownership_evidence = refreshed;
}

fn expr_has_storage_op(expr: &Expr, target: &flick_ir::StorageOp) -> bool {
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        if let ExprKind::Storage(s) = &cur.kind
            && &s.op == target
        {
            return true;
        }
        cur.each_child(&mut |child| stack.push(child));
    }
    false
}
