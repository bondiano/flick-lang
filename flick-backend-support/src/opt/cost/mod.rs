//! Target-specific boundary cost hook and budgets for release inlining.
//!
//! Backends where polymorphic functions compile over an erased runtime value
//! (such as `flickrt.Value` on Go) implement [`InlineCost`] to report the
//! boxing and unboxing cost saved by inlining a concrete full application.
//! The default [`NoInlineCost`] keeps existing JS-calibrated decisions intact.

#[cfg(feature = "typed-ir")]
mod candidates;
#[cfg(feature = "typed-ir")]
mod helpers;
#[cfg(feature = "typed-ir")]
mod pass;
#[cfg(all(test, feature = "typed-ir"))]
mod tests;

use crate::Known;
use crate::ir::{Expr, Item, ItemKind, Module, Pat};
use flick_ir::TypeRef;

use super::eval::{EvalConfig, EvalCounters, NoPrimitives, PrimitiveEval};
use super::inline::Foreign;
use super::walk::size;
use super::{Arity, Generics};
#[cfg(feature = "typed-ir")]
use candidates::CostLookup;
#[cfg(feature = "typed-ir")]
pub(super) use pass::ItemMode;
#[cfg(feature = "typed-ir")]
use pass::{PassEnv, inline_body};

#[cfg(not(feature = "typed-ir"))]
#[derive(Clone, Copy)]
pub(super) enum ItemMode {
    Value,
    Destructure,
    InstanceMethod,
}

/// Deterministic size budgets governing target-cost-driven release inlining.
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

/// Per-module IR size and boundary-inlining counters recorded during release optimization.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ModuleInlineStats {
    /// Total IR expression and pattern nodes in the module before optimization.
    pub ir_nodes_before: u32,
    /// Total IR expression and pattern nodes in the module after optimization.
    pub ir_nodes_after: u32,
    /// Cumulative IR node growth charged to cost-driven inlining (`<= max_module_growth`).
    pub inline_node_growth: u32,
    /// Configured per-module IR node growth budget.
    pub max_module_growth: u32,
    /// Number of call sites inlined because they reduced target boundary cost.
    pub calls_inlined: u32,
    /// Number of profitable call sites declined due to per-call or per-module budgets.
    pub calls_declined_budget: u32,
    /// Total target boundary cost units eliminated across accepted inlinings.
    pub boundary_cost_saved: u32,
}

/// Combined outcome report returned by [`super::optimize_with_cost`].
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct OptimizeReport {
    /// Bounded concrete evaluation counters.
    pub eval: EvalCounters,
    /// Per-module IR size and cost-driven inlining statistics.
    pub inline: ModuleInlineStats,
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
    /// Whether target-specific boundary cost inlining is enabled.
    fn is_enabled(&self) -> bool {
        false
    }

    /// Size budgets governing cost-driven inlining for this target.
    fn budget(&self) -> InlineBudget {
        InlineBudget::default()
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

    /// Whether the shared optimizer specializes canonical primitive `Eq`/`Ord`/`Hash`
    /// instances (#1071). Backends running whole-program #743 specialization
    /// (such as Go via #1049) return `false` so #743 owns those specializations.
    fn specialize_prim_classes(&self) -> bool {
        true
    }
}

/// Default cost hook that keeps all existing JS-calibrated inlining decisions unchanged.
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
    pub builtin: &'a dyn Fn(&str) -> bool,
    pub eval_config: &'a EvalConfig,
    pub primitives: &'a dyn PrimitiveEval,
    pub inline_cost: &'a dyn InlineCost,
}

impl<'a> OptimizeContext<'a> {
    /// Constructs a context with `NoPrimitives` and `NoInlineCost`, whose
    /// evaluator sees only what `generics` gives.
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

#[cfg(feature = "typed-ir")]
pub(super) struct CostRound<'a> {
    lookup: CostLookup<'a>,
    budget: InlineBudget,
}

#[cfg(feature = "typed-ir")]
impl<'a> CostRound<'a> {
    pub(super) fn new(
        module_name: &'a str,
        items: &[Item],
        ctx: &'a OptimizeContext<'a>,
    ) -> Option<Self> {
        if !ctx.inline_cost.is_enabled() {
            return None;
        }
        let budget = ctx.inline_cost.budget();
        let lookup = CostLookup::new(module_name, items, ctx, budget);
        Some(Self { lookup, budget })
    }

    pub(super) fn mode_of(item: &Item) -> ItemMode {
        match &item.kind {
            ItemKind::Value { .. } => ItemMode::Value,
            ItemKind::Destructure { .. } => ItemMode::Destructure,
            _ => ItemMode::InstanceMethod,
        }
    }

    #[expect(clippy::too_many_arguments, reason = "internal pass boundary")]
    pub(super) fn run_body(
        &self,
        body: &mut Expr,
        mode: ItemMode,
        ctx: &OptimizeContext<'_>,
        foreign: &Foreign<'_>,
        arities: Arity<'_>,
        preserve_types: bool,
        fresh: &mut usize,
        stats: &mut ModuleInlineStats,
    ) -> bool {
        let env = PassEnv {
            lookup: &self.lookup,
            foreign,
            arities,
            lang: ctx.lang,
            primitives: ctx.primitives,
            inline_cost: ctx.inline_cost,
            budget: self.budget,
            preserve_types,
        };
        inline_body(body, mode, &env, fresh, stats)
    }
}

#[cfg(not(feature = "typed-ir"))]
pub(super) enum CostRound {}

#[cfg(not(feature = "typed-ir"))]
impl CostRound {
    pub(super) fn new(_: &str, _: &[Item], _: &OptimizeContext<'_>) -> Option<Self> {
        None
    }

    pub(super) fn mode_of(item: &Item) -> ItemMode {
        match &item.kind {
            ItemKind::Value { .. } => ItemMode::Value,
            ItemKind::Destructure { .. } => ItemMode::Destructure,
            _ => ItemMode::InstanceMethod,
        }
    }

    #[expect(clippy::too_many_arguments, reason = "internal pass boundary")]
    pub(super) fn run_body(
        &self,
        _: &mut Expr,
        _: ItemMode,
        _: &OptimizeContext<'_>,
        _: &Foreign<'_>,
        _: Arity<'_>,
        _: bool,
        _: &mut usize,
        _: &mut ModuleInlineStats,
    ) -> bool {
        match *self {}
    }
}
