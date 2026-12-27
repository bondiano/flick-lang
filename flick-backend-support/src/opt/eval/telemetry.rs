//! Opt-in deterministic telemetry for release specialization and inlining
//! decisions (#809, #869).
//!
//! When disabled (`None`), evaluation and inlining passes allocate nothing and
//! skip all map lookups. When enabled via [`crate::opt::optimize_with_telemetry`],
//! every evaluation trial, body invocation, and top-level inlining decision is
//! recorded in deterministic order alongside static IR shape counts.

use std::collections::BTreeMap;

use flick_ir::{Expr, ExprKind, ItemKind, Module, Span, Stage};
use serde_json::{Map, Value as JsonValue, json};

use super::StopReason;
use crate::opt::fuse_list::FusionReport;
use crate::opt::{BoundsRewrite, ModuleInlineStats, OptimizeReport};

/// Semantic identity of an evaluated IR body (never a raw memory address).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum BodyKey {
    /// Top-level `ItemKind::Value` body or its outer `Lambda`.
    Global { module: String, name: String },
    /// Class `ItemKind::Instance` method body or its outer `Lambda`.
    Method {
        module: String,
        instance: String,
        method: String,
    },
    /// Anonymous or local closure body identified by its source span.
    Closure { file: u32, start: u32, end: u32 },
}

impl BodyKey {
    /// Stable human-readable label for deterministic reports and JSON output.
    #[must_use]
    pub fn label(&self) -> String {
        match self {
            Self::Global { module, name } => format!("{module}.{name}"),
            Self::Method {
                module,
                instance,
                method,
            } => format!("{module}::{instance}.{method}"),
            Self::Closure { file, start, end } => format!("<closure@{file}:{start}..{end}>"),
        }
    }
}

/// Cumulative invocation and step counts for one evaluated body.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct BodyStats {
    pub calls: u64,
    pub steps: u64,
}

/// Kind of expression site attempted by the bounded concrete evaluator.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EvalDecisionKind {
    CallSite,
    Compound,
}

impl EvalDecisionKind {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CallSite => "call_site",
            Self::Compound => "compound",
        }
    }
}

/// Outcome of a single bounded concrete evaluation trial.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EvalDecisionOutcome {
    Accepted,
    Declined(StopReason),
}

impl EvalDecisionOutcome {
    #[must_use]
    pub const fn reason_str(self) -> &'static str {
        match self {
            Self::Accepted => "accepted",
            Self::Declined(reason) => stop_reason_str(reason),
        }
    }
}

/// Stable string tag for every [`StopReason`].
#[must_use]
pub const fn stop_reason_str(reason: StopReason) -> &'static str {
    match reason {
        StopReason::DynamicRead => "dynamic_read",
        StopReason::UnknownOp => "unknown_op",
        StopReason::UnsafeContext => "unsafe_context",
        StopReason::PossibleTrap => "possible_trap",
        StopReason::StepBudget => "step_budget",
        StopReason::FrameDepth => "frame_depth",
        StopReason::ModuleBudget => "module_budget",
        StopReason::ConstructedBytes => "constructed_bytes",
        StopReason::Unmaterializable => "unmaterializable",
        StopReason::ResidualGrowth => "residual_growth",
        StopReason::RetryCap => "retry_cap",
    }
}

/// Per-trial record captured by [`EvalTelemetry`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvalDecision {
    pub span: Span,
    pub kind: EvalDecisionKind,
    pub callee: Option<String>,
    pub outcome: EvalDecisionOutcome,
    pub steps: u32,
    pub constructed_bytes: u32,
    pub peak_frame_depth: u32,
    pub orig_nodes: u32,
    pub residual_nodes: Option<u32>,
    pub residual_bytes: Option<u32>,
}

/// Deterministic bounded-evaluator telemetry aggregated across a module pass.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct EvalTelemetry {
    pub trials_attempted: u64,
    pub trials_accepted: u64,
    pub trials_declined: u64,
    pub total_steps: u64,
    pub peak_constructed_bytes: u32,
    pub peak_frame_depth: u32,
    pub max_residual_nodes: u32,
    pub max_residual_bytes: u32,
    pub by_reason: BTreeMap<StopReason, u64>,
    pub body_invocations: BTreeMap<BodyKey, BodyStats>,
    pub decisions: Vec<EvalDecision>,
}

impl EvalTelemetry {
    /// Records one completed evaluator trial (accepted or declined).
    #[inline(never)]
    pub(crate) fn record_trial(&mut self, decision: EvalDecision) {
        self.trials_attempted = self.trials_attempted.saturating_add(1);
        match decision.outcome {
            EvalDecisionOutcome::Accepted => {
                self.trials_accepted = self.trials_accepted.saturating_add(1);
            }
            EvalDecisionOutcome::Declined(reason) => {
                self.trials_declined = self.trials_declined.saturating_add(1);
                let count = self.by_reason.entry(reason).or_insert(0);
                *count = count.saturating_add(1);
            }
        }
        self.total_steps = self.total_steps.saturating_add(u64::from(decision.steps));
        self.peak_constructed_bytes = self.peak_constructed_bytes.max(decision.constructed_bytes);
        self.peak_frame_depth = self.peak_frame_depth.max(decision.peak_frame_depth);
        if let Some(nodes) = decision.residual_nodes {
            self.max_residual_nodes = self.max_residual_nodes.max(nodes);
        }
        if let Some(bytes) = decision.residual_bytes {
            self.max_residual_bytes = self.max_residual_bytes.max(bytes);
        }
        self.decisions.push(decision);
    }

    #[inline(never)]
    pub(crate) fn record_body_call(&mut self, key: BodyKey) {
        let entry = self.body_invocations.entry(key).or_default();
        entry.calls = entry.calls.saturating_add(1);
    }

    #[inline(never)]
    pub(crate) fn record_body_step(&mut self, key: &BodyKey) {
        if let Some(entry) = self.body_invocations.get_mut(key) {
            entry.steps = entry.steps.saturating_add(1);
        }
    }

    /// Number of declined trials for `reason`.
    #[must_use]
    pub fn reason_count(&self, reason: StopReason) -> u64 {
        self.by_reason.get(&reason).copied().unwrap_or(0)
    }

    /// Total body invocations across all recorded bodies.
    #[must_use]
    pub fn total_body_calls(&self) -> u64 {
        self.body_invocations
            .values()
            .fold(0u64, |acc, s| acc.saturating_add(s.calls))
    }

    /// Serializes evaluator telemetry to deterministic JSON.
    #[must_use]
    pub fn to_json(&self) -> JsonValue {
        let mut by_reason = Map::new();
        for (reason, count) in &self.by_reason {
            by_reason.insert(stop_reason_str(*reason).to_owned(), json!(count));
        }
        let bodies: Vec<JsonValue> = self
            .body_invocations
            .iter()
            .map(|(k, v)| {
                json!({
                    "body": k.label(),
                    "calls": v.calls,
                    "steps": v.steps,
                })
            })
            .collect();
        let decisions: Vec<JsonValue> = self
            .decisions
            .iter()
            .map(|d| {
                json!({
                    "file": d.span.file.index(),
                    "start": d.span.start,
                    "end": d.span.end,
                    "kind": d.kind.as_str(),
                    "callee": d.callee,
                    "outcome": d.outcome.reason_str(),
                    "steps": d.steps,
                    "constructed_bytes": d.constructed_bytes,
                    "peak_frame_depth": d.peak_frame_depth,
                    "orig_nodes": d.orig_nodes,
                    "residual_nodes": d.residual_nodes,
                    "residual_bytes": d.residual_bytes,
                })
            })
            .collect();
        json!({
            "trials_attempted": self.trials_attempted,
            "trials_accepted": self.trials_accepted,
            "trials_declined": self.trials_declined,
            "total_steps": self.total_steps,
            "peak_constructed_bytes": self.peak_constructed_bytes,
            "peak_frame_depth": self.peak_frame_depth,
            "max_residual_nodes": self.max_residual_nodes,
            "max_residual_bytes": self.max_residual_bytes,
            "by_reason": by_reason,
            "body_invocations": bodies,
            "decisions": decisions,
        })
    }
}

/// Which release inlining policy tier evaluated a call site.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InlinePolicy {
    Projection,
    Small,
    SingleUsePrivate,
    Shaped,
    HintAlways,
    OptimizeSpeed,
    OptimizeSize,
    CostTrial,
}

impl InlinePolicy {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Projection => "projection",
            Self::Small => "small",
            Self::SingleUsePrivate => "single_use_private",
            Self::Shaped => "shaped",
            Self::HintAlways => "hint_always",
            Self::OptimizeSpeed => "optimize_speed",
            Self::OptimizeSize => "optimize_size",
            Self::CostTrial => "cost_trial",
        }
    }
}

/// Outcome of a top-level release inlining decision.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InlineDecisionOutcome {
    Accepted,
    DeclinedHintNever,
    DeclinedIneligible,
    DeclinedRecursive,
    DeclinedCost,
    DeclinedSizeBudget,
    DeclinedWorkBudget,
}

impl InlineDecisionOutcome {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Accepted => "accepted",
            Self::DeclinedHintNever => "declined_hint_never",
            Self::DeclinedIneligible => "declined_ineligible",
            Self::DeclinedRecursive => "declined_recursive",
            Self::DeclinedCost => "declined_cost",
            Self::DeclinedSizeBudget => "declined_size_budget",
            Self::DeclinedWorkBudget => "declined_work_budget",
        }
    }
}

/// Per-call-site inlining decision record captured by [`InlineTelemetry`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InlineDecision {
    pub span: Span,
    pub callee: String,
    pub policy: InlinePolicy,
    pub outcome: InlineDecisionOutcome,
    pub before_nodes: u32,
    pub after_nodes: Option<u32>,
    pub boundary_cost_saved: u32,
}

/// Deterministic call-site inlining decision log aggregated across a module.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct InlineTelemetry {
    pub decisions: Vec<InlineDecision>,
}

impl InlineTelemetry {
    #[inline(never)]
    pub(crate) fn record(&mut self, decision: InlineDecision) {
        let static_decline = matches!(
            decision.outcome,
            InlineDecisionOutcome::DeclinedHintNever
                | InlineDecisionOutcome::DeclinedIneligible
                | InlineDecisionOutcome::DeclinedRecursive
        );
        if static_decline
            && self.decisions.iter().any(|d| {
                d.span == decision.span
                    && d.callee == decision.callee
                    && d.outcome == decision.outcome
            })
        {
            return;
        }
        self.decisions.push(decision);
    }

    #[must_use]
    pub fn to_json(&self) -> JsonValue {
        let decisions: Vec<JsonValue> = self
            .decisions
            .iter()
            .map(|d| {
                json!({
                    "file": d.span.file.index(),
                    "start": d.span.start,
                    "end": d.span.end,
                    "callee": d.callee,
                    "policy": d.policy.as_str(),
                    "outcome": d.outcome.as_str(),
                    "before_nodes": d.before_nodes,
                    "after_nodes": d.after_nodes,
                    "boundary_cost_saved": d.boundary_cost_saved,
                })
            })
            .collect();
        json!({ "decisions": decisions })
    }
}

/// Static IR shape summary for an expression or module.
///
/// `inferred_allocations` counts syntactic constructor, collection, record,
/// tuple, and dictionary construction sites in IR; it is intentionally named
/// separately from runtime heap allocation measurements (#869).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct IrShapeCounts {
    pub nodes: u32,
    pub pure_calls: u32,
    pub effect_calls: u32,
    pub branches: u32,
    pub closures: u32,
    pub inferred_allocations: u32,
    pub method_calls: u32,
}

impl IrShapeCounts {
    #[must_use]
    pub fn to_json(self) -> JsonValue {
        json!({
            "nodes": self.nodes,
            "pure_calls": self.pure_calls,
            "effect_calls": self.effect_calls,
            "branches": self.branches,
            "closures": self.closures,
            "inferred_allocations": self.inferred_allocations,
            "method_calls": self.method_calls,
        })
    }
}

/// Counts static IR shape metrics across all executable items of `module`.
#[must_use]
pub fn count_module_ir_shape(module: &Module) -> IrShapeCounts {
    let mut counts = IrShapeCounts::default();
    for item in &module.items {
        match &item.kind {
            ItemKind::Value { body, .. } | ItemKind::Destructure { body, .. } => {
                walk_shape(body, false, &mut counts);
            }
            ItemKind::Instance { methods, .. } => {
                for (_, m) in methods {
                    walk_shape(m, false, &mut counts);
                }
            }
            ItemKind::Foreign(f) => {
                if let Some(catch) = &f.catch {
                    walk_shape(catch, false, &mut counts);
                }
            }
            ItemKind::Constructor(_) | ItemKind::Service { .. } => {}
        }
    }
    counts
}

/// Counts static IR shape metrics inside one expression `expr`.
#[must_use]
pub fn count_expr_ir_shape(expr: &Expr) -> IrShapeCounts {
    let mut counts = IrShapeCounts::default();
    walk_shape(expr, false, &mut counts);
    counts
}

fn walk_shape(e: &Expr, inside_pure_spine: bool, out: &mut IrShapeCounts) {
    let mut stack = vec![(e, inside_pure_spine)];
    while let Some((cur, inside_pure_spine)) = stack.pop() {
        out.nodes = out.nodes.saturating_add(1);
        match &cur.kind {
            ExprKind::App {
                func, arg, stage, ..
            } => {
                let is_pure = *stage == Stage::Pure;
                if is_pure && !inside_pure_spine {
                    let (head, _) = cur.pure_spine();
                    if matches!(head.kind, ExprKind::Con(_)) {
                        out.inferred_allocations = out.inferred_allocations.saturating_add(1);
                    } else {
                        out.pure_calls = out.pure_calls.saturating_add(1);
                    }
                } else if !is_pure {
                    out.effect_calls = out.effect_calls.saturating_add(1);
                }
                stack.push((arg, false));
                stack.push((func, is_pure));
                continue;
            }
            ExprKind::If(..) | ExprKind::Match(..) => {
                out.branches = out.branches.saturating_add(1);
            }
            ExprKind::Lambda { .. } | ExprKind::Abstract(..) => {
                out.closures = out.closures.saturating_add(1);
            }
            ExprKind::Method { .. } => {
                out.method_calls = out.method_calls.saturating_add(1);
            }
            ExprKind::Con(ctor) if !inside_pure_spine && ctor.arity > 0 => {
                out.inferred_allocations = out.inferred_allocations.saturating_add(1);
            }
            ExprKind::List(items) | ExprKind::Tuple(items) if !items.is_empty() => {
                out.inferred_allocations = out.inferred_allocations.saturating_add(1);
            }
            ExprKind::Record(fields) | ExprKind::Dictionary(fields) if !fields.is_empty() => {
                out.inferred_allocations = out.inferred_allocations.saturating_add(1);
            }
            ExprKind::Update(..) | ExprKind::RecordOverlay(..) => {
                out.inferred_allocations = out.inferred_allocations.saturating_add(1);
            }
            _ => {}
        }
        cur.each_child(&mut |child| stack.push((child, false)));
    }
}

/// Deterministic combined telemetry for evaluator, inliner, bounds, and
/// pipeline fusion decisions.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct OptimizeTelemetry {
    pub eval: EvalTelemetry,
    pub inline: InlineTelemetry,
    pub shape_before: IrShapeCounts,
    pub shape_after: IrShapeCounts,
    pub bounds: Vec<BoundsRewrite>,
    pub fusion: FusionReport,
}

/// Full report returned by [`crate::opt::optimize_with_telemetry`], separating
/// deterministic counts/decisions from wall-clock timing.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct OptimizeTelemetryReport {
    pub report: OptimizeReport,
    pub telemetry: OptimizeTelemetry,
    /// Wall-clock time spent inside evaluator passes (nanoseconds; `0` on `wasm32`).
    pub eval_wall_nanos: u64,
    /// Total wall-clock time spent inside `optimize_with_telemetry` (nanoseconds; `0` on `wasm32`).
    pub total_wall_nanos: u64,
}

impl OptimizeTelemetryReport {
    /// Serializes the full report (stats, shape before/after, decisions, timings) to JSON.
    #[must_use]
    pub fn to_json(&self) -> JsonValue {
        let inline_stats = inline_stats_json(&self.report.inline);
        let bounds: Vec<_> = (self.telemetry.bounds.iter())
            .map(|r| json!({"module": r.module, "before": r.before, "after": r.after}))
            .collect();
        json!({
            "eval_wall_nanos": self.eval_wall_nanos,
            "total_wall_nanos": self.total_wall_nanos,
            "shape_before": self.telemetry.shape_before.to_json(),
            "shape_after": self.telemetry.shape_after.to_json(),
            "inline_stats": inline_stats,
            "eval": self.telemetry.eval.to_json(),
            "inline": self.telemetry.inline.to_json(),
            "bounds": bounds,
            "fusion": self.telemetry.fusion.to_json(),
        })
    }
}

fn inline_stats_json(s: &ModuleInlineStats) -> JsonValue {
    json!({
        "ir_nodes_before": s.ir_nodes_before,
        "ir_nodes_after": s.ir_nodes_after,
        "inline_node_growth": s.inline_node_growth,
        "max_module_growth": s.max_module_growth,
        "calls_inlined": s.calls_inlined,
        "calls_inlined_small": s.calls_inlined_small,
        "calls_inlined_once": s.calls_inlined_once,
        "calls_inlined_projection": s.calls_inlined_projection,
        "calls_inlined_shaped": s.calls_inlined_shaped,
        "calls_inlined_always": s.calls_inlined_always,
        "total_calls_inlined": s.total_calls_inlined(),
        "trials_run": s.trials_run,
        "trial_work_used": s.trial_work_used,
        "calls_declined_cost": s.calls_declined_cost,
        "calls_declined_budget": s.calls_declined_budget,
        "calls_declined_work_budget": s.calls_declined_work_budget,
        "boundary_cost_saved": s.boundary_cost_saved,
    })
}

/// Best-effort callee label for diagnostic attribution of an evaluator trial.
#[must_use]
pub(crate) fn callee_label(e: &Expr) -> Option<String> {
    let mut head = e;
    while let ExprKind::App { func, .. } = &head.kind {
        head = func;
    }
    if let ExprKind::Dicts(inner, _) = &head.kind {
        head = inner;
    }
    match &head.kind {
        ExprKind::Global { module, name, .. } => Some(format!("{module}.{name}")),
        ExprKind::Method { name, .. } => Some(format!("method.{name}")),
        ExprKind::Local(name) => Some(name.clone()),
        _ => None,
    }
}
