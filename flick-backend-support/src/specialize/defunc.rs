//! Shared bounded closure-family defunctionalization over [`SpecializedProgram`] (`#2560`).
//!
//! Runs locally and summary-driven after whole-program specialization and before
//! backend lowering so LLVM native and any [`SpecializedProgram`] consumer
//! eliminate per-call heap closure allocation and indirect function-pointer
//! dispatch on admitted finite closure families (`2..=MAX_FAMILY_SIZE`).
//!
//! Single-callee bindings (`size == 1`) are explicitly declined with
//! [`DefuncSkipReason::SingleCalleeDirect`] so the existing direct-call and
//! scalar-replacement (`#2534`) paths remain unchanged.

mod analyze;
mod emit_hoist;
mod emit_tag;
mod lift;
mod rewrite;
#[cfg(test)]
mod skip_tests;
mod summary;
#[cfg(test)]
mod tests;
mod uses;
mod walk;
mod worker;

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{IrType, Lang, LangItem, TypeRef};

use self::rewrite::rewrite_definition_body;
use self::summary::{ProgramSummaries, is_local_family_candidate};
use self::walk::{LocalEnv, collect_param_env, for_each_child};
use super::{DefMode, SpecExpr, SpecExprKind, SpecializedDef, SpecializedProgram, SymbolId};
#[cfg(any(feature = "opt", test))]
use crate::opt::cost::InlineBudget;

/// Default upper bound on distinct callees admitted into a closure family.
pub const MAX_FAMILY_SIZE: usize = 4;

/// Default maximum packed branch-local captures (`(tag, c0, c1, c2)` fits in 4 unboxed slots).
pub const MAX_PACKED_CAPTURES: usize = 3;

/// Default per-site IR node growth budget (aligned with `InlineBudget::default()`).
pub const DEFAULT_MAX_SITE_GROWTH: u32 = 64;

/// Default per-program IR node growth budget (aligned with `InlineBudget::default()`).
pub const DEFAULT_MAX_PROGRAM_GROWTH: u32 = 1_024;

/// Dispatch lowering policy for admitted bounded closure families.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum DispatchStrategy {
    /// Hoist dispatch outside loop-bearing continuations when within per-site
    /// growth budget, falling back to compact in-place tag switching otherwise.
    #[default]
    Auto,
    /// Prefer sinking the continuation into each branch (dispatch once outside
    /// loops/traversals) whenever within the growth budget.
    DispatchOutsideLoop,
    /// Pack `(tag, live_captures...)` into an unboxed scalar/tuple and dispatch
    /// via a compact tag check at each call site.
    TagSwitch,
}

/// Resolved `@lang` primitive type references used when synthesizing tag and
/// neutral-capture expressions without hard-coding module names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LangTypes {
    pub int_ty: TypeRef,
    pub bool_ty: TypeRef,
    pub string_ty: TypeRef,
    pub unit_ty: TypeRef,
    pub int8_ty: Option<TypeRef>,
    pub int16_ty: Option<TypeRef>,
    pub int64_ty: Option<TypeRef>,
    pub uint8_ty: Option<TypeRef>,
    pub uint16_ty: Option<TypeRef>,
    pub uint32_ty: Option<TypeRef>,
    pub uint64_ty: Option<TypeRef>,
    pub float_ty: Option<TypeRef>,
    pub float32_ty: Option<TypeRef>,
}

impl Default for LangTypes {
    fn default() -> Self {
        let named = |name: &str| {
            TypeRef::new(IrType::Named {
                module: "Prelude".into(),
                name: name.into(),
                args: Vec::new(),
            })
        };
        Self {
            int_ty: named("Int"),
            bool_ty: named("Bool"),
            string_ty: named("String"),
            unit_ty: named("Unit"),
            int8_ty: Some(named("Int8")),
            int16_ty: Some(named("Int16")),
            int64_ty: Some(named("Int64")),
            uint8_ty: Some(named("UInt8")),
            uint16_ty: Some(named("UInt16")),
            uint32_ty: Some(named("UInt32")),
            uint64_ty: Some(named("UInt64")),
            float_ty: Some(named("Float")),
            float32_ty: Some(named("Float32")),
        }
    }
}

impl LangTypes {
    /// Extracts target `@lang` type identities directly from `Program::lang`.
    #[must_use]
    pub fn from_lang(items: &[LangItem]) -> Self {
        let mut out = Self::default();
        for item in items {
            let Some(lang) = Lang::from_name(&item.lang) else {
                continue;
            };
            let tr = TypeRef::new(IrType::Named {
                module: item.module.clone(),
                name: item.name.clone(),
                args: Vec::new(),
            });
            match lang {
                Lang::Int => out.int_ty = tr,
                Lang::Bool => out.bool_ty = tr,
                Lang::String => out.string_ty = tr,
                Lang::Unit => out.unit_ty = tr,
                Lang::Int8 => out.int8_ty = Some(tr),
                Lang::Int16 => out.int16_ty = Some(tr),
                Lang::Int64 => out.int64_ty = Some(tr),
                Lang::UInt8 => out.uint8_ty = Some(tr),
                Lang::UInt16 => out.uint16_ty = Some(tr),
                Lang::UInt32 => out.uint32_ty = Some(tr),
                Lang::UInt64 => out.uint64_ty = Some(tr),
                Lang::Float => out.float_ty = Some(tr),
                Lang::Float32 => out.float32_ty = Some(tr),
                _ => {}
            }
        }
        out
    }
}

/// Configuration and growth budgets governing [`defunctionalize`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefuncConfig {
    /// Maximum distinct callees admitted in one local closure family (`>= 2`).
    pub max_family_size: usize,
    /// Maximum net IR node growth permitted at a single defunctionalized site.
    pub max_site_growth_nodes: u32,
    /// Maximum cumulative IR node growth permitted across the entire program.
    pub max_program_growth_nodes: u32,
    /// Maximum distinct branch-local captures packed alongside the family tag.
    pub max_captures: usize,
    /// Dispatch emission policy (`Auto`, `DispatchOutsideLoop`, or `TagSwitch`).
    pub strategy: DispatchStrategy,
    /// Resolved `@lang` primitive types for synthesized tag/default expressions.
    pub lang_types: LangTypes,
}

impl Default for DefuncConfig {
    fn default() -> Self {
        Self {
            max_family_size: MAX_FAMILY_SIZE,
            max_site_growth_nodes: DEFAULT_MAX_SITE_GROWTH,
            max_program_growth_nodes: DEFAULT_MAX_PROGRAM_GROWTH,
            max_captures: MAX_PACKED_CAPTURES,
            strategy: DispatchStrategy::Auto,
            lang_types: LangTypes::default(),
        }
    }
}

impl DefuncConfig {
    /// Populates `@lang` type names from `lang` items of the source `Program`.
    #[must_use]
    pub fn with_lang(mut self, lang: &[LangItem]) -> Self {
        self.lang_types = LangTypes::from_lang(lang);
        self
    }

    /// Sets the dispatch lowering strategy.
    #[must_use]
    pub const fn with_strategy(mut self, strategy: DispatchStrategy) -> Self {
        self.strategy = strategy;
        self
    }

    /// Aligns growth limits with the shared optimizer [`InlineBudget`].
    #[cfg(any(feature = "opt", test))]
    #[must_use]
    pub fn from_inline_budget(budget: &InlineBudget) -> Self {
        Self {
            max_site_growth_nodes: budget.max_call_growth,
            max_program_growth_nodes: budget.max_module_growth,
            ..Self::default()
        }
    }
}

/// Structured reason why a candidate function-typed binding was declined.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DefuncSkipReason {
    /// Binding resolves to a single known callee; retained for direct-call / SROA.
    SingleCalleeDirect,
    /// Producer includes an unknown, opaque, dynamic, or untyped callee.
    OpaqueCallee,
    /// Inferred closure family exceeds [`DefuncConfig::max_family_size`].
    FamilyTooLarge,
    /// Closure value escapes its local lexical scope or is referenced outside calls.
    EscapingValue,
    /// Binding is recursive or part of a recursive factory cycle.
    RecursiveCycle,
    /// Estimated IR node growth exceeds per-site or per-program growth budgets.
    BudgetExceeded,
    /// Branches disagree on arity or a call site partially/over-applies the binding.
    PartialAppMismatch,
    /// Producer, member body, or call context involves effects, suspension, or dynamic dicts.
    EffectfulOrSuspending,
}

/// Per-binding decision record collected in [`DefuncReport::sites`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefuncSiteOutcome {
    pub enclosing: SymbolId,
    pub binding: String,
    pub family_size: usize,
    pub admitted: bool,
    pub strategy_used: Option<DispatchStrategy>,
    pub call_sites_rewritten: usize,
    pub growth_nodes: u32,
    pub skip_reason: Option<DefuncSkipReason>,
}

/// Structured summary returned by [`defunctionalize`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DefuncReport {
    /// Number of local closure-family bindings rewritten.
    pub admitted_sites: usize,
    /// Number of closure construction sites eliminated across admitted families.
    pub eliminated_closures: usize,
    /// Number of indirect call sites rewritten into direct tag/branch dispatches.
    pub eliminated_indirect_calls: usize,
    /// Number of lifted monomorphic helper definitions added to the program.
    pub lifted_functions: usize,
    /// Cumulative net IR node growth charged against [`DefuncConfig::max_program_growth_nodes`].
    pub code_growth_nodes: u32,
    /// Count of declined candidate sites grouped by [`DefuncSkipReason`].
    pub skipped: BTreeMap<DefuncSkipReason, usize>,
    /// Deterministic per-site decision trace in traversal order.
    pub sites: Vec<DefuncSiteOutcome>,
}

impl DefuncReport {
    pub(super) fn record_skip(
        &mut self,
        enclosing: &SymbolId,
        binding: &str,
        family_size: usize,
        reason: DefuncSkipReason,
    ) {
        *self.skipped.entry(reason).or_insert(0) += 1;
        self.sites.push(DefuncSiteOutcome {
            enclosing: enclosing.clone(),
            binding: binding.to_owned(),
            family_size,
            admitted: false,
            strategy_used: None,
            call_sites_rewritten: 0,
            growth_nodes: 0,
            skip_reason: Some(reason),
        });
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "internal report helper capturing all admitted-site accounting fields"
    )]
    pub(super) fn record_admit(
        &mut self,
        enclosing: &SymbolId,
        binding: &str,
        family_size: usize,
        strategy: DispatchStrategy,
        call_sites_rewritten: usize,
        lifted_count: usize,
        growth_nodes: u32,
    ) {
        self.admitted_sites += 1;
        self.eliminated_closures += family_size;
        self.eliminated_indirect_calls += call_sites_rewritten;
        self.lifted_functions += lifted_count;
        self.code_growth_nodes = self.code_growth_nodes.saturating_add(growth_nodes);
        self.sites.push(DefuncSiteOutcome {
            enclosing: enclosing.clone(),
            binding: binding.to_owned(),
            family_size,
            admitted: true,
            strategy_used: Some(strategy),
            call_sites_rewritten,
            growth_nodes,
            skip_reason: None,
        });
    }
}

/// Runs bounded closure-family defunctionalization across all specialized
/// definitions in `program`.
pub fn defunctionalize(program: &mut SpecializedProgram, config: &DefuncConfig) -> DefuncReport {
    let mut report = DefuncReport::default();
    if config.max_family_size < 2 {
        return report;
    }

    let summaries = ProgramSummaries::build(program, config);
    let symbols: Vec<SymbolId> = program.definitions.keys().cloned().collect();
    let mut new_defs: BTreeMap<SymbolId, SpecializedDef> = BTreeMap::new();
    let mut existing_syms: BTreeSet<SymbolId> = symbols.iter().cloned().collect();
    let mut next_site_id = 0usize;

    for sym in symbols {
        let Some(def) = program.definitions.get(&sym) else {
            continue;
        };
        if def.mode != DefMode::Specialized || !def.runtime_dicts.is_empty() {
            continue;
        }
        if !is_local_family_candidate(&def.body) {
            continue;
        }
        let source_module = def.source.0.clone();
        let source_name = def.source.1.clone();
        let mut body = def.body.clone();
        let mut env = LocalEnv::default();
        if let SpecExprKind::Lambda { params, .. } = &body.kind {
            collect_param_env(params, def.ty.as_ref(), &mut env);
        }
        let changed = rewrite_definition_body(
            &sym,
            &source_module,
            &source_name,
            &mut body,
            &env,
            &summaries,
            config,
            &mut existing_syms,
            &mut new_defs,
            &mut next_site_id,
            &mut report,
        );
        if changed && let Some(def_mut) = program.definitions.get_mut(&sym) {
            def_mut.body = body;
        }
    }

    for (sym, def) in new_defs {
        program.definitions.insert(sym, def);
    }
    if report.admitted_sites > 0 {
        prune_unreachable_defs(program);
    }
    report
}

fn prune_unreachable_defs(program: &mut SpecializedProgram) {
    let mut visited: BTreeSet<SymbolId> = BTreeSet::new();
    let mut worklist: Vec<SymbolId> = Vec::new();
    for sym in program.roots.values() {
        if visited.insert(sym.clone()) {
            worklist.push(sym.clone());
        }
    }
    for inst in program.instances.values() {
        for method_expr in inst.methods.values() {
            collect_def_refs(method_expr, &mut visited, &mut worklist);
        }
    }
    while let Some(sym) = worklist.pop() {
        if let Some(def) = program.definitions.get(&sym) {
            collect_def_refs(&def.body, &mut visited, &mut worklist);
        }
    }
    program.definitions.retain(|sym, _| visited.contains(sym));
}

fn collect_def_refs(
    expr: &SpecExpr,
    visited: &mut BTreeSet<SymbolId>,
    worklist: &mut Vec<SymbolId>,
) {
    if let SpecExprKind::CallDirect { target, .. } | SpecExprKind::CallFallback { target, .. } =
        &expr.kind
        && visited.insert(target.clone())
    {
        worklist.push(target.clone());
    }
    for_each_child(expr, &mut |child| {
        collect_def_refs(child, visited, worklist);
    });
}

/// Unwraps transparent `Lift` wrappers around an expression.
pub(super) fn strip_lift(mut expr: &SpecExpr) -> &SpecExpr {
    while let SpecExprKind::Lift(inner, _) = &expr.kind {
        expr = inner;
    }
    expr
}
