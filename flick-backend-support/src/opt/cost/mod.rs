//! Unified call-site cost decision engine, budgets, and target hook for release
//! inlining.
//!
//! All release inlining policies — cheap fast paths (small functions,
//! projections, single-use private callees), target-neutral shape benefits
//! (single-use lambdas/callback records, known-data scrutinees, taken-apart
//! results, built-in forwarding wrappers), and target boundary-cost trials
//! ([`InlineCost`]) — flow through one per-round decision owner ([`CostRound`]).
//!
//! Work spent on speculative call-site trials ([`InlineWorkBudget`]) is kept
//! strictly separate from emitted code-size growth limits ([`InlineBudget`]).
//! Backends where polymorphic functions compile over an erased runtime value
//! (such as `flickrt.Value` on Go) implement [`InlineCost`] to contribute
//! target boundary savings; the default [`NoInlineCost`] keeps JS-calibrated
//! target-neutral decisions unchanged.

pub(super) mod candidates;
mod decision;
mod helpers;
#[cfg(all(test, feature = "typed-ir"))]
mod hint_tests;
mod own;
mod pass;
pub mod profile;
mod retry;
mod shape_signal;
#[cfg(all(test, feature = "typed-ir"))]
mod tests;
mod trial;
#[cfg(all(test, feature = "typed-ir"))]
mod unified_tests;

use std::cell::RefCell;
use std::collections::HashSet;

use crate::Known;
use crate::dict_norm::{InstanceLookup, NoInstanceLookup};
use crate::ir::{Expr, Item, ItemKind, Module, Pat};
use flick_ir::{OptimizeMode, TypeRef};

use super::eval::{EvalConfig, EvalCounters, InlineTelemetry, NoPrimitives, PrimitiveEval};
use super::walk::size;
use super::{Arity, Generics, Spans};
use candidates::CallLookup;
pub(super) use candidates::cases;
pub(super) use pass::ItemMode;
use pass::{PassEnv, WalkMode, run_walk};
pub(in crate::opt) use profile::item_visitation_order;
pub use profile::{DEFAULT_MIN_HOT_CALLS, ProfileInlineCost};
use retry::InlineRetryTracker;

/// Deterministic code-size growth budgets governing cost-driven release inlining.
///
/// Strictly separate from speculative decision work limits in [`InlineWorkBudget`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InlineBudget {
    /// Maximum IR nodes permitted in a candidate callee body.
    pub max_callee_nodes: u32,
    /// Maximum net IR node increase permitted at a single inlined call site.
    pub max_call_growth: u32,
    /// Maximum cumulative IR node growth permitted across one module.
    pub max_module_growth: u32,
}

impl Default for InlineBudget {
    fn default() -> Self {
        Self {
            max_callee_nodes: 32,
            max_call_growth: 32,
            max_module_growth: 1_024,
        }
    }
}

/// Deterministic work budget governing speculative call-site trials, strictly
/// separate from emitted code-size growth limits in [`InlineBudget`].
///
/// Cheap fast paths (small callees, projections, single-use private callees)
/// and target-neutral shape checks do not consume speculative trial work.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InlineWorkBudget {
    /// Maximum speculative call-site trials permitted per module.
    pub max_trials: u32,
    /// Maximum cumulative IR nodes processed across speculative trials per module.
    pub max_trial_work: u32,
    /// Maximum failed speculative trials permitted for one call site across rounds.
    pub max_failed_retries: u32,
}

impl Default for InlineWorkBudget {
    fn default() -> Self {
        Self {
            max_trials: 512,
            max_trial_work: 16_384,
            max_failed_retries: 2,
        }
    }
}

/// Per-module IR size, decision-outcome, and work/size budget counters recorded
/// during release optimization.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ModuleInlineStats {
    /// Total IR expression and pattern nodes in the module before optimization.
    pub ir_nodes_before: u32,
    /// Total IR expression and pattern nodes in the module after optimization.
    pub ir_nodes_after: u32,
    /// Cumulative IR node growth charged to target cost-driven inlining (`<= max_module_growth`).
    pub inline_node_growth: u32,
    /// Configured per-module IR node growth budget.
    pub max_module_growth: u32,
    /// Call sites accepted by target cost or a caller's optimization preference.
    pub calls_inlined: u32,
    /// Number of profitable call sites declined due to per-call or per-module size budgets.
    pub calls_declined_budget: u32,
    /// Total target boundary cost units eliminated across accepted cost-driven inlinings.
    pub boundary_cost_saved: u32,
    /// Call sites inlined via the cheap small-callee fast path (`<= 8` nodes).
    pub calls_inlined_small: u32,
    /// Call sites inlined via single-use private callee deletion (`<= 320` nodes).
    pub calls_inlined_once: u32,
    /// Call sites inlined via projection path or cross-module projection summary.
    pub calls_inlined_projection: u32,
    /// Call sites inlined via target-neutral shape signals (callable/callback-record,
    /// known-data scrutinee, taken-apart result, or built-in forwarding wrapper).
    pub calls_inlined_shaped: u32,
    /// Call sites inlined via `@inline always` within configured size and work budgets.
    pub calls_inlined_always: u32,
    /// Speculative call-site trials executed against [`InlineWorkBudget::max_trials`].
    pub trials_run: u32,
    /// Cumulative IR nodes processed across speculative trials (gated by [`InlineWorkBudget::max_trial_work`]).
    pub trial_work_used: u32,
    /// Speculative trials declined because target boundary savings were zero.
    pub calls_declined_cost: u32,
    /// Speculative trials skipped due to module work budget or per-site retry cap.
    pub calls_declined_work_budget: u32,
}

impl ModuleInlineStats {
    /// Total call sites expanded across all unified release inlining policies.
    #[must_use]
    pub fn total_calls_inlined(&self) -> u32 {
        self.calls_inlined
            .saturating_add(self.calls_inlined_small)
            .saturating_add(self.calls_inlined_once)
            .saturating_add(self.calls_inlined_projection)
            .saturating_add(self.calls_inlined_shaped)
            .saturating_add(self.calls_inlined_always)
    }
}

/// Combined outcome report returned by [`super::optimize_with_cost`].
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct OptimizeReport {
    /// Bounded concrete evaluation counters.
    pub eval: EvalCounters,
    /// Per-module IR size and unified call-site inlining statistics.
    pub inline: ModuleInlineStats,
    /// Automatic transient-session analysis counters for this target.
    pub transient: super::transient::TransientStats,
    /// Deterministic dirty-body worklist traversal counters (#2554).
    pub worklist: super::worklist::WorklistStats,
}

/// Whether the surrounding expression preserves natural typed representations
/// or forces an erased value representation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResultContext {
    /// Surrounding context accepts a typed representation (`let`, return, typed call, operator).
    Natural,
    /// Surrounding context erases values (`List` or `Tuple` element, closure body).
    Erased,
}

/// Lexical provenance of a local variable in scope around a candidate call site.
#[derive(Debug, Clone, Copy)]
pub enum LocalBinding<'a> {
    /// Parameter of an enclosing top-level `ItemKind::Value` function.
    TopParam(Option<&'a TypeRef>),
    /// Parameter of an erased function (nested `Lambda` or `Instance` method).
    ErasedParam(Option<&'a TypeRef>),
    /// Immutable `let x = value` binding.
    Let {
        ty: Option<&'a TypeRef>,
        value: &'a Expr,
    },
    /// Mutable `let mut x = value` binding.
    Var {
        ty: Option<&'a TypeRef>,
        value: &'a Expr,
    },
    /// Pattern binder extracted from `scrutinee` via `pat` (`let pat = s` or `match s`).
    Pattern {
        scrutinee: &'a Expr,
        pat: &'a Pat,
        binder_ty: Option<&'a TypeRef>,
    },
}

/// Lexical scope and result context at a candidate call site.
#[derive(Debug, Clone, Copy)]
pub struct CostScope<'a> {
    /// Name of the module being optimized.
    pub module: &'a str,
    /// How the surrounding expression consumes the call's result.
    pub result_context: ResultContext,
    /// Lexical bindings from outer scopes in outermost-to-innermost order.
    pub locals: &'a [(&'a str, LocalBinding<'a>)],
}

/// Target-specific boundary cost hook for release inlining.
pub trait InlineCost {
    /// Whether target-specific boundary cost trials are enabled.
    fn is_enabled(&self) -> bool {
        false
    }

    /// Code-size growth budgets governing cost-driven inlining for this target.
    fn budget(&self) -> InlineBudget {
        InlineBudget::default()
    }

    /// Speculative trial work budgets for this target, separate from [`Self::budget`].
    fn work_budget(&self) -> InlineWorkBudget {
        InlineWorkBudget::default()
    }

    /// Fast pre-check before constructing and simplifying a trial body: returns
    /// `false` when `call` cannot possibly yield positive [`Self::boundary_savings`]
    /// in `scope`.
    fn may_save_boundary(&self, call: &Expr, scope: &CostScope<'_>) -> bool {
        let _ = (call, scope);
        true
    }

    /// Positive boundary cost saved (`before - after`) when replacing `call`
    /// with `inlined` in `scope`, or `0` when inlining is not cheaper.
    fn boundary_savings(&self, call: &Expr, inlined: &Expr, scope: &CostScope<'_>) -> u32 {
        let _ = (call, inlined, scope);
        0
    }

    /// Profile-guided priority weight for visiting a top-level item first under
    /// a fixed module code-growth budget (uniform `1` preserves source order).
    fn item_hotness_weight(&self, module: &str, name: &str) -> u64 {
        let _ = (module, name);
        1
    }

    /// Profile-guided call-site priority weight for `(callee_module, callee_name)`.
    fn call_hotness_weight(
        &self,
        callee_module: &str,
        callee_name: &str,
        scope: &CostScope<'_>,
    ) -> u64 {
        let _ = (callee_module, callee_name, scope);
        1
    }

    /// Whether the shared optimizer specializes canonical primitive `Eq`/`Ord`/`Hash`
    /// instances (#1071). Backends running whole-program #743 specialization
    /// (such as Go via #1049) return `false` so #743 owns those specializations.
    fn specialize_prim_classes(&self) -> bool {
        true
    }

    /// Persistent collection families with target edit-token transient session
    /// support (`#1055`). Defaults to [`super::transient::TransientCaps::NONE`].
    fn transient_caps(&self) -> super::transient::TransientCaps {
        super::transient::TransientCaps::NONE
    }
}

/// Default cost hook that keeps all JS-calibrated target-neutral decisions unchanged.
#[derive(Debug, Clone, Copy, Default)]
pub struct NoInlineCost;

impl InlineCost for NoInlineCost {}

/// Bundled inputs to [`super::optimize_with_cost`].
pub struct OptimizeContext<'a> {
    pub exported: &'a dyn Fn(&str) -> bool,
    pub generics: Generics<'a>,
    /// The values and methods of other modules whether or not their bodies
    /// name what their module keeps: the evaluator runs this code and puts
    /// only the data it makes in the module, never the code itself.
    pub definitions: Generics<'a>,
    pub arity: Arity<'a>,
    pub lang: &'a Known<'a>,
    /// Retained for API compatibility; ordinary inlining eligibility does not
    /// consult built-in package identity (#2095).
    pub builtin: &'a dyn Fn(&str) -> bool,
    pub eval_config: &'a EvalConfig,
    pub primitives: &'a dyn PrimitiveEval,
    pub inline_cost: &'a dyn InlineCost,
    /// Instance definitions and cross-module dictionary value visibility used
    /// for bounded quantified dictionary normalization and specialization.
    pub instances: &'a dyn InstanceLookup,
    /// Told what the optimizer works on at each moment.
    pub spans: Spans<'a>,
}

impl<'a> OptimizeContext<'a> {
    /// Constructs a context with `NoPrimitives`, `NoInlineCost`, and
    /// `NoInstanceLookup`, whose evaluator sees only what `generics` gives.
    pub fn minimal(
        exported: &'a dyn Fn(&str) -> bool,
        generics: Generics<'a>,
        arity: Arity<'a>,
        lang: &'a Known<'a>,
        builtin: &'a dyn Fn(&str) -> bool,
        eval_config: &'a EvalConfig,
    ) -> Self {
        Self {
            exported,
            generics,
            definitions: generics,
            arity,
            lang,
            builtin,
            eval_config,
            primitives: &NoPrimitives,
            inline_cost: &NoInlineCost,
            instances: &NoInstanceLookup,
            spans: &|_| {},
        }
    }
}

/// Total IR expression and pattern nodes across all executable bodies of `module`.
pub fn module_ir_nodes(module: &Module) -> u32 {
    let total: usize = module
        .items
        .iter()
        .map(|item| match &item.kind {
            ItemKind::Value { body, .. } | ItemKind::Destructure { body, .. } => size(body),
            ItemKind::Instance { methods, .. } => methods.iter().map(|(_, m)| size(m)).sum(),
            ItemKind::Foreign(f) => f.catch.as_ref().map_or(0, size),
            ItemKind::Constructor(_) | ItemKind::Service { .. } => 0,
        })
        .sum();
    u32::try_from(total).unwrap_or(u32::MAX)
}

/// Per-module speculative trial work and retry state persisted across rounds.
#[derive(Debug, Default)]
pub(super) struct InlineWorkState {
    pub trials_used: u32,
    pub work_used: u32,
    pub retries: InlineRetryTracker,
}

/// Single per-round expansion owner for all release inlining policies.
pub(crate) struct CostRound<'a> {
    lookup: CallLookup<'a>,
    consumed_once: RefCell<HashSet<String>>,
    budget: InlineBudget,
    work_budget: InlineWorkBudget,
    cost_enabled: bool,
}

impl<'a> CostRound<'a> {
    pub(super) fn new(
        module_name: &'a str,
        items: &[Item],
        ctx: &'a OptimizeContext<'a>,
        preserve_types: bool,
    ) -> Self {
        let budget = ctx.inline_cost.budget();
        let work_budget = ctx.inline_cost.work_budget();
        let cost_enabled =
            cfg!(feature = "typed-ir") && preserve_types && ctx.inline_cost.is_enabled();
        // Even a target without a cost hook needs the bounded trial candidates
        // when a caller requests speed or size. Only that caller may use them.
        let trials = cost_enabled
            || items.iter().any(|item| {
                matches!(
                    item.optimize_mode(),
                    Some(OptimizeMode::Speed | OptimizeMode::Size)
                )
            });
        let lookup = CallLookup::new(module_name, items, ctx, budget, trials);
        Self {
            lookup,
            consumed_once: RefCell::default(),
            budget,
            work_budget,
            cost_enabled,
        }
    }

    /// Constructs a foreign-only inliner for simplifying materialized evaluator
    /// closures without touching module-local candidates or stats.
    pub(crate) fn foreign_only(module_name: &'a str, generics: Generics<'a>) -> Self {
        Self {
            lookup: CallLookup::foreign_only(module_name, generics),
            consumed_once: RefCell::default(),
            budget: InlineBudget::default(),
            work_budget: InlineWorkBudget::default(),
            cost_enabled: false,
        }
    }

    pub(super) fn mode_of(item: &Item) -> (ItemMode, Option<String>) {
        match &item.kind {
            ItemKind::Value { name, optimize, .. } => {
                (ItemMode::Value(*optimize), Some(name.clone()))
            }
            ItemKind::Destructure { .. } => (ItemMode::Destructure, None),
            _ => (ItemMode::InstanceMethod, None),
        }
    }

    /// Looks up the field-read path of a known same-module, built-in, or
    /// cross-module-summary projection.
    pub(super) fn projection_path(&self, module: &str, name: &str) -> Option<Vec<String>> {
        self.lookup.projection_path(module, name)
    }

    /// Runs cheap fast-path call-site decisions (`Projection`, `Small`,
    /// `SingleUsePrivate`) before projections, loop fusion, lazy hoisting, and
    /// initial simplification. Spends zero speculative trial budget.
    #[expect(clippy::too_many_arguments, reason = "internal pass boundary")]
    pub(super) fn run_fast_paths(
        &self,
        body: &mut Expr,
        mode: ItemMode,
        enclosing: Option<&str>,
        ctx: &OptimizeContext<'_>,
        instances: &dyn InstanceLookup,
        arities: Arity<'_>,
        preserve_types: bool,
        fresh: &mut usize,
        stats: &mut ModuleInlineStats,
        work: &mut InlineWorkState,
        telemetry: Option<&mut InlineTelemetry>,
    ) -> bool {
        let env = self.pass_env(ctx, instances, arities, preserve_types);
        run_walk(
            body,
            mode,
            enclosing,
            WalkMode::FastOnly,
            &env,
            fresh,
            stats,
            work,
            telemetry,
        )
    }

    /// Runs the unified call-site decision pass (fast paths for newly exposed
    /// calls, target-neutral shape benefits, `@inline always`, and target
    /// `InlineCost` trials).
    #[expect(clippy::too_many_arguments, reason = "internal pass boundary")]
    pub(super) fn run_body(
        &self,
        body: &mut Expr,
        mode: ItemMode,
        enclosing: Option<&str>,
        ctx: &OptimizeContext<'_>,
        instances: &dyn InstanceLookup,
        arities: Arity<'_>,
        preserve_types: bool,
        fresh: &mut usize,
        stats: &mut ModuleInlineStats,
        work: &mut InlineWorkState,
        telemetry: Option<&mut InlineTelemetry>,
    ) -> bool {
        let env = self.pass_env(ctx, instances, arities, preserve_types);
        run_walk(
            body,
            mode,
            enclosing,
            WalkMode::Full,
            &env,
            fresh,
            stats,
            work,
            telemetry,
        )
    }

    /// Runs external built-in fast-path and shape-driven inlining on a
    /// materialized evaluator expression (`eval/pass/outcome.rs`).
    pub(crate) fn run_foreign_only(
        &self,
        expr: &mut Expr,
        arities: Arity<'_>,
        lang: &Known<'_>,
        primitives: &dyn PrimitiveEval,
        preserve_types: bool,
        fresh: &mut usize,
    ) -> bool {
        let env = PassEnv {
            lookup: &self.lookup,
            consumed_once: &self.consumed_once,
            arities,
            lang,
            instances: &NoInstanceLookup,
            primitives,
            inline_cost: &NoInlineCost,
            cost_enabled: false,
            budget: self.budget,
            work_budget: self.work_budget,
            preserve_types,
        };
        let mut scratch_stats = ModuleInlineStats::default();
        let mut scratch_work = InlineWorkState::default();
        run_walk(
            expr,
            ItemMode::Destructure,
            None,
            WalkMode::ForeignOnly,
            &env,
            fresh,
            &mut scratch_stats,
            &mut scratch_work,
            None,
        )
    }

    fn pass_env<'p>(
        &'p self,
        ctx: &'p OptimizeContext<'p>,
        instances: &'p dyn InstanceLookup,
        arities: Arity<'p>,
        preserve_types: bool,
    ) -> PassEnv<'p> {
        PassEnv {
            lookup: &self.lookup,
            consumed_once: &self.consumed_once,
            arities,
            lang: ctx.lang,
            instances,
            primitives: ctx.primitives,
            inline_cost: ctx.inline_cost,
            cost_enabled: self.cost_enabled,
            budget: self.budget,
            work_budget: self.work_budget,
            preserve_types,
        }
    }
}
