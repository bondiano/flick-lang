//! Fuel, deterministic work counters, cancellation, blocked-scrutinee
//! reporting, and diagnostic provenance for type-level reduction.

use std::fmt;
use std::sync::atomic::{AtomicBool, Ordering};

use super::memo::EvalMemo;
#[cfg(not(target_arch = "wasm32"))]
use super::profile::CallCost;
use super::profile::Profile;
use crate::logic::conversion::Step;
use crate::types::Checker;
#[cfg(not(target_arch = "wasm32"))]
use crate::types::env::Form;
use crate::types::ty::Type;
#[cfg(not(target_arch = "wasm32"))]
use crate::types::ty::{Fun, Index, Term};

/// The default reduction step budget for compilation.
pub(in crate::types::type_let) const STEPS: u32 = 100_000;
/// The default non-tail recursion depth budget for compilation.
const DEPTH: u32 = 500;
/// The default newly-materialized node budget for compilation.
const MAX_NODES: u32 = 250_000;
/// The default symbol byte budget for compilation.
const MAX_SYMBOL_BYTES: usize = 1024 * 1024;
/// The default integer bit-width budget (signed 128-bit index integers).
const MAX_INT_BITS: u32 = 128;

/// Which configured resource limit stopped a type-level reduction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BudgetKind {
    Steps,
    Depth,
    Nodes,
    SymbolBytes,
    IntBits,
}

impl BudgetKind {
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Steps => "steps",
            Self::Depth => "depth",
            Self::Nodes => "nodes",
            Self::SymbolBytes => "symbol_bytes",
            Self::IntBits => "int_bits",
        }
    }
}

impl fmt::Display for BudgetKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.label())
    }
}

/// Deterministic resource bounds for type-level reduction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EvalBudget {
    pub steps: u32,
    pub depth: u32,
    pub max_nodes: u32,
    pub max_symbol_bytes: usize,
    pub max_int_bits: u32,
}

impl EvalBudget {
    pub const COMPILE: Self = Self {
        steps: STEPS,
        depth: DEPTH,
        max_nodes: MAX_NODES,
        max_symbol_bytes: MAX_SYMBOL_BYTES,
        max_int_bits: MAX_INT_BITS,
    };

    pub const INTERACTIVE: Self = Self {
        steps: 10_000,
        depth: 250,
        max_nodes: 50_000,
        max_symbol_bytes: 262_144,
        max_int_bits: MAX_INT_BITS,
    };

    /// Interactive budget overriding only `steps` and `depth`.
    #[must_use]
    pub const fn with_steps_depth(steps: u32, depth: u32) -> Self {
        Self {
            steps,
            depth,
            ..Self::INTERACTIVE
        }
    }

    /// The limit that `kind` names.
    #[must_use]
    pub const fn limit(&self, kind: BudgetKind) -> u64 {
        match kind {
            BudgetKind::Steps => self.steps as u64,
            BudgetKind::Depth => self.depth as u64,
            BudgetKind::Nodes => self.max_nodes as u64,
            BudgetKind::SymbolBytes => self.max_symbol_bytes as u64,
            BudgetKind::IntBits => self.max_int_bits as u64,
        }
    }
}

/// Deterministic work counters observed during a single type-level reduction.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct EvalStats {
    pub steps: u32,
    pub max_depth_seen: u32,
    pub nodes_materialized: u32,
    pub symbol_bytes_allocated: usize,
    pub memo_hits: u32,
    pub memo_misses: u32,
    /// The part of the nodes and symbol bytes charged for results that an
    /// equal call had computed; each hit is also one of the steps.
    pub memo_nodes: u32,
    pub memo_symbol_bytes: usize,
}

impl EvalStats {
    /// How much of the resource that `kind` limits these are.
    #[must_use]
    pub fn spent(&self, kind: BudgetKind) -> u64 {
        match kind {
            BudgetKind::Steps | BudgetKind::IntBits => self.steps.into(),
            BudgetKind::Depth => self.max_depth_seen.into(),
            BudgetKind::Nodes => self.nodes_materialized.into(),
            BudgetKind::SymbolBytes => self.symbol_bytes_allocated as u64,
        }
    }

    /// Adds what was counted from `before` to `now`, except the depth, which
    /// is no sum.
    pub(super) fn add_since(&mut self, now: &Self, before: &Self) {
        self.steps += now.steps - before.steps;
        self.nodes_materialized += now.nodes_materialized - before.nodes_materialized;
        self.symbol_bytes_allocated += now.symbol_bytes_allocated - before.symbol_bytes_allocated;
        self.memo_hits += now.memo_hits - before.memo_hits;
        self.memo_misses += now.memo_misses - before.memo_misses;
        self.memo_nodes += now.memo_nodes - before.memo_nodes;
        self.memo_symbol_bytes += now.memo_symbol_bytes - before.memo_symbol_bytes;
    }
}

#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug, Clone)]
pub(in crate::types) struct SelectedBranch {
    pub(in crate::types) module: String,
    pub(in crate::types) span: [u32; 2],
    pub(in crate::types) label: &'static str,
}

#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug, Clone)]
struct ActiveDiagCall {
    module: String,
    name: String,
    at: Option<[u32; 2]>,
    fun: Fun,
    args: Vec<Type>,
}

#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug, Clone, Default)]
pub(in crate::types) struct DiagTrace {
    active: Vec<ActiveDiagCall>,
    pub(in crate::types) call: Option<(String, String, Option<[u32; 2]>, Type)>,
    pub(in crate::types) application: Option<Type>,
    pub(in crate::types) branches: Vec<SelectedBranch>,
    /// The limit that ran out, and the calls that spent most of it.
    pub(in crate::types) spent: Option<(BudgetKind, u64, Vec<CallCost>)>,
}

/// How many calls a diagnostic points at.
#[cfg(not(target_arch = "wasm32"))]
const DIAG_CALLS: usize = 3;

/// Bounded budget for normalizing arguments shown inside diagnostic traces so
/// provenance formatting never spends fresh compile-scale budgets per frame.
#[cfg(not(target_arch = "wasm32"))]
const DIAG_SHOW_BUDGET: EvalBudget = EvalBudget {
    steps: 1_000,
    depth: 64,
    max_nodes: 4_000,
    ..EvalBudget::INTERACTIVE
};

#[cfg(target_arch = "wasm32")]
#[derive(Debug, Clone, Default)]
pub(in crate::types) struct DiagTrace;

/// Why a reduction gave no value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::types) enum Stop {
    /// It ran out of a configured reduction budget.
    Budget(BudgetKind),
    /// An interactive query cancelled the reduction.
    Cancelled,
    /// A value grew past an intrinsic index limit, said how.
    Limit(String),
    /// A primitive was applied outside its domain.
    Domain(String),
    /// It needs a value that is not known yet; a call catches this and
    /// stands for itself.
    Stuck,
}

/// What reducing may still spend, deterministic work counters, and optional
/// conversion evidence or diagnostic provenance.
pub(in crate::types) struct Fuel<'a> {
    budget: EvalBudget,
    remaining_steps: u32,
    pub(super) depth: u32,
    pub(in crate::types) stats: EvalStats,
    pub(in crate::types) cancelled: Option<&'a AtomicBool>,
    pub(in crate::types) blocked: Option<Type>,
    pub(in crate::types) trace: Option<Vec<Step>>,
    pub(super) memo: EvalMemo,
    pub(super) profile: Option<Box<Profile>>,
    #[cfg(not(target_arch = "wasm32"))]
    pub(in crate::types) diag: Option<Box<DiagTrace>>,
}

impl<'a> Fuel<'a> {
    pub(in crate::types) fn new(steps: u32) -> Self {
        Self::with_budget(EvalBudget {
            steps,
            ..EvalBudget::COMPILE
        })
    }

    pub(in crate::types) fn with_budget(budget: EvalBudget) -> Self {
        Fuel {
            budget,
            remaining_steps: budget.steps,
            depth: 0,
            stats: EvalStats::default(),
            cancelled: None,
            blocked: None,
            trace: None,
            memo: EvalMemo::default(),
            profile: None,
            #[cfg(not(target_arch = "wasm32"))]
            diag: None,
        }
    }

    pub(in crate::types) fn interactive(
        budget: EvalBudget,
        cancelled: Option<&'a AtomicBool>,
    ) -> Self {
        Fuel {
            cancelled,
            ..Self::with_budget(budget)
        }
    }

    pub(in crate::types) fn traced(budget: EvalBudget) -> Self {
        let fuel = Self::with_budget(budget);
        #[cfg(not(target_arch = "wasm32"))]
        let fuel = Fuel {
            diag: Some(Box::default()),
            ..fuel.profiled()
        };
        fuel
    }

    #[must_use]
    pub(in crate::types) const fn budget(&self) -> EvalBudget {
        self.budget
    }

    /// What was traced of the reduction that `stop` ended, for its diagnostic.
    #[cfg(not(target_arch = "wasm32"))]
    pub(in crate::types) fn trace_of(&mut self, stop: &Stop) -> Option<&DiagTrace> {
        if let Stop::Budget(kind) = stop {
            let costs = self.costs(*kind, DIAG_CALLS);
            let limit = self.budget.limit(*kind);
            if let (Some(costs), Some(diag)) = (costs, self.diag.as_deref_mut()) {
                diag.spent = Some((*kind, limit, costs.calls));
            }
        }
        self.diag.as_deref()
    }

    #[cfg(target_arch = "wasm32")]
    #[allow(clippy::unused_self)]
    pub(in crate::types) fn trace_of(&mut self, _stop: &Stop) -> Option<&DiagTrace> {
        None
    }

    #[cold]
    #[inline(never)]
    pub(super) fn stuck(&mut self, scrutinee: Type) -> Stop {
        if self.blocked.is_none() {
            self.blocked = Some(scrutinee);
        }
        Stop::Stuck
    }

    #[inline]
    pub(in crate::types) fn check_cancelled(&self) -> Result<(), Stop> {
        if self
            .cancelled
            .is_some_and(|flag| flag.load(Ordering::Relaxed))
        {
            return Err(Stop::Cancelled);
        }
        Ok(())
    }

    pub(super) fn push_step(&mut self, step: Step) {
        if let Some(trace) = &mut self.trace {
            trace.push(step);
        }
    }

    pub(in crate::types) fn enter_depth(&mut self) -> Result<(), Stop> {
        self.check_cancelled()?;
        let next = self.depth.saturating_add(1);
        if next > self.stats.max_depth_seen {
            self.stats.max_depth_seen = next;
        }
        if next > self.budget.depth {
            return Err(Stop::Budget(BudgetKind::Depth));
        }
        self.depth = next;
        Ok(())
    }

    pub(in crate::types) fn leave_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    pub(in crate::types) fn step(&mut self) -> Result<(), Stop> {
        self.check_cancelled()?;
        self.remaining_steps = self
            .remaining_steps
            .checked_sub(1)
            .ok_or(Stop::Budget(BudgetKind::Steps))?;
        self.stats.steps = self.stats.steps.saturating_add(1);
        Ok(())
    }

    /// Charges `count` newly materialized type/index nodes before allocation.
    pub(in crate::types) fn charge_nodes(&mut self, count: u32) -> Result<(), Stop> {
        self.check_cancelled()?;
        let next = self
            .stats
            .nodes_materialized
            .checked_add(count)
            .ok_or(Stop::Budget(BudgetKind::Nodes))?;
        if next > self.budget.max_nodes {
            return Err(Stop::Budget(BudgetKind::Nodes));
        }
        self.stats.nodes_materialized = next;
        Ok(())
    }

    /// Charges newly constructed symbol bytes before allocation.
    pub(in crate::types) fn charge_symbol_bytes(
        &mut self,
        single_len: usize,
        allocated: usize,
    ) -> Result<(), Stop> {
        self.check_cancelled()?;
        if single_len > self.budget.max_symbol_bytes {
            return Err(Stop::Budget(BudgetKind::SymbolBytes));
        }
        let next = self
            .stats
            .symbol_bytes_allocated
            .checked_add(allocated)
            .ok_or(Stop::Budget(BudgetKind::SymbolBytes))?;
        if next > self.budget.max_symbol_bytes {
            return Err(Stop::Budget(BudgetKind::SymbolBytes));
        }
        self.stats.symbol_bytes_allocated = next;
        Ok(())
    }

    /// Checks `value` against the configured signed integer bit width.
    pub(in crate::types) fn check_int_bits(&self, value: i128) -> Result<i128, Stop> {
        let bits = self.budget.max_int_bits;
        if bits >= 128 {
            return Ok(value);
        }
        if bits == 0 {
            return Err(Stop::Budget(BudgetKind::IntBits));
        }
        let min = -(1i128 << (bits - 1));
        let max = (1i128 << (bits - 1)) - 1;
        if (min..=max).contains(&value) {
            Ok(value)
        } else {
            Err(Stop::Budget(BudgetKind::IntBits))
        }
    }

    pub(super) fn record_memo_hit(&mut self) {
        self.stats.memo_hits = self.stats.memo_hits.saturating_add(1);
    }

    pub(super) fn record_memo_miss(&mut self) {
        self.stats.memo_misses = self.stats.memo_misses.saturating_add(1);
    }
}

impl Checker<'_> {
    #[cfg(not(target_arch = "wasm32"))]
    fn format_diag_app(&self, fun: &Fun, args: &[Type]) -> Type {
        let shown_args: Vec<Type> = args
            .iter()
            .map(|a| {
                self.normalize_index(a, &mut Fuel::with_budget(DIAG_SHOW_BUDGET))
                    .unwrap_or_else(|_| a.clone())
            })
            .collect();
        super::index(Index::Apply {
            fun: fun.clone(),
            args: shown_args,
        })
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[cold]
    #[inline(never)]
    pub(super) fn push_diag_call(&self, fun: &Fun, args: &[Type], fuel: &mut Fuel<'_>) {
        if let Fun::Let { module, name } = fun
            && let Some(body) = self.let_body(module, name)
            && let Some(diag) = fuel.diag.as_deref_mut()
        {
            diag.active.push(ActiveDiagCall {
                module: module.clone(),
                name: name.clone(),
                at: body.at,
                fun: fun.clone(),
                args: args.to_vec(),
            });
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[cold]
    #[inline(never)]
    pub(super) fn finish_diag_call(
        &self,
        fun: &Fun,
        args: &[Type],
        pushed: bool,
        failed: bool,
        fuel: &mut Fuel<'_>,
    ) {
        if failed {
            let need_app = !matches!(fun, Fun::Thunk { .. })
                && fuel
                    .diag
                    .as_deref()
                    .is_some_and(|d| d.application.is_none());
            let app = need_app.then(|| self.format_diag_app(fun, args));
            let active_top = fuel
                .diag
                .as_deref()
                .filter(|d| d.call.is_none())
                .and_then(|d| d.active.last().cloned());
            let active_call = active_top.map(|frame| {
                let shown = self.format_diag_app(&frame.fun, &frame.args);
                (frame.module, frame.name, frame.at, shown)
            });
            if let Some(diag) = fuel.diag.as_deref_mut() {
                if let Some(app) = app {
                    diag.application = Some(app);
                }
                if let Some(call) = active_call {
                    diag.call = Some(call);
                }
            }
        }
        if pushed && let Some(diag) = fuel.diag.as_deref_mut() {
            diag.active.pop();
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[cold]
    #[inline(never)]
    pub(super) fn record_branch(
        &self,
        term: &Term,
        index: usize,
        label: &'static str,
        fuel: &mut Fuel<'_>,
    ) {
        let Some(diag) = &mut fuel.diag else {
            return;
        };
        if diag.branches.len() >= 4 {
            return;
        }
        let found = diag
            .active
            .iter()
            .rev()
            .find_map(|frame| {
                let body = self.let_body(&frame.module, &frame.name)?;
                Some((frame.module.clone(), body.branch_span(term, index)?))
            })
            .or_else(|| {
                self.env.own_types().find_map(|(_, def)| match &def.form {
                    Form::TypeLet {
                        body: Some(body), ..
                    } => Some((self.env.module.clone(), body.branch_span(term, index)?)),
                    _ => None,
                })
            });
        if let Some((module, span)) = found
            && !diag
                .branches
                .iter()
                .any(|b| b.module == module && b.span == span)
        {
            diag.branches.push(SelectedBranch {
                module,
                span,
                label,
            });
        }
    }
}
