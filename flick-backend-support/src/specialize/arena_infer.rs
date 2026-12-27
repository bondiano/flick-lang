//! Conservative intra-procedural escape and bounded-arena placement analysis
//! over [`SpecializedProgram`] (`#2564`).
//!
//! Identifies groups of short-lived heap allocations (ADTs, records, tuples,
//! lists, and temporary strings/buffers) that share a provably bounded lifetime
//! inside a function call or a single loop iteration without requiring explicit
//! `Arena` annotations in user source.
//!
//! Pure scalar functions bail out immediately with near-zero compiler overhead.
//! Any site whose escape, suspension, foreign visibility, mutable storage,
//! unbounded loop growth, or mixed-child finalization safety is uncertain is
//! conservatively declined with an explicit [`ArenaSkipReason`] and kept on
//! ordinary Perceus RC.

mod analyze;
mod borrow;
mod collect;
mod solve;
#[cfg(test)]
mod tests;
mod walk;

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{Lang, LangItem, Span};

use super::{SpecializedProgram, SymbolId};

/// Default initial slab size (8 KiB) for inferred bounded bump arenas.
pub const DEFAULT_INIT_SLAB_BYTES: u32 = 8 * 1024;

/// Default maximum retained capacity cap (256 KiB) after large-input spikes.
pub const DEFAULT_MAX_RETAINED_BYTES: u32 = 256 * 1024;

/// Default minimum non-escaping heap allocations in a non-loop function scope.
pub const DEFAULT_MIN_FUNCTION_ALLOCS: usize = 2;

/// Default minimum non-escaping heap allocations inside a loop iteration scope.
pub const DEFAULT_MIN_LOOP_ALLOCS: usize = 1;

/// Configuration and cost budgets for [`infer_arenas`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArenaConfig {
    /// Minimum non-escaping heap allocations required in a function scope to
    /// justify creating a function-local bump arena.
    pub min_function_allocs: usize,
    /// Minimum non-escaping heap allocations required inside a loop body to
    /// justify a loop-local bump arena reset at each iteration end.
    pub min_loop_allocs: usize,
    /// Initial slab size in bytes (`flick_bump_arena_create`).
    pub initial_slab_bytes: u32,
    /// Maximum retained capacity in bytes kept across resets after spikes.
    pub max_retained_bytes: u32,
    /// Whether arena-allocated nodes holding ordinary RC-managed children are
    /// admitted by registering their drop callback with the arena's LIFO
    /// finalizer list.
    pub allow_mixed_rc_children: bool,
    /// Known `@lang` scalar type `(module, name)` pairs from `Program::lang`.
    pub scalar_types: BTreeSet<(String, String)>,
}

impl Default for ArenaConfig {
    fn default() -> Self {
        let mut scalar_types = BTreeSet::new();
        for name in [
            "Bool", "Int", "Int8", "Int16", "Int32", "Int64", "UInt8", "UInt16", "UInt32",
            "UInt64", "Float", "Float32", "Float64", "Unit", "Never",
        ] {
            scalar_types.insert(("Prelude".into(), name.into()));
            scalar_types.insert(("Core".into(), name.into()));
        }
        Self {
            min_function_allocs: DEFAULT_MIN_FUNCTION_ALLOCS,
            min_loop_allocs: DEFAULT_MIN_LOOP_ALLOCS,
            initial_slab_bytes: DEFAULT_INIT_SLAB_BYTES,
            max_retained_bytes: DEFAULT_MAX_RETAINED_BYTES,
            allow_mixed_rc_children: true,
            scalar_types,
        }
    }
}

impl ArenaConfig {
    /// Registers `@lang` scalar types from `Program::lang` so type-based
    /// scalar checks stay independent of module names.
    #[must_use]
    pub fn with_lang(mut self, lang: &[LangItem]) -> Self {
        for item in lang {
            if let Some(kind) = Lang::from_name(&item.lang)
                && matches!(
                    kind,
                    Lang::Bool
                        | Lang::Int
                        | Lang::Int8
                        | Lang::Int16
                        | Lang::Int64
                        | Lang::UInt8
                        | Lang::UInt16
                        | Lang::UInt32
                        | Lang::UInt64
                        | Lang::Float
                        | Lang::Float32
                        | Lang::Unit
                        | Lang::Never
                )
            {
                self.scalar_types
                    .insert((item.module.clone(), item.name.clone()));
            }
        }
        self
    }

    #[must_use]
    pub const fn with_min_function_allocs(mut self, min: usize) -> Self {
        self.min_function_allocs = min;
        self
    }

    #[must_use]
    pub const fn with_min_loop_allocs(mut self, min: usize) -> Self {
        self.min_loop_allocs = min;
        self
    }

    #[must_use]
    pub const fn with_slab_limits(
        mut self,
        initial_slab_bytes: u32,
        max_retained_bytes: u32,
    ) -> Self {
        self.initial_slab_bytes = initial_slab_bytes;
        self.max_retained_bytes = max_retained_bytes;
        self
    }

    #[must_use]
    pub const fn with_mixed_rc_children(mut self, allow: bool) -> Self {
        self.allow_mixed_rc_children = allow;
        self
    }
}

/// Explicit conservative reason why an allocation site or scope stayed on
/// ordinary Perceus RC.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ArenaSkipReason {
    /// Value flows into function return, `LoopExit`, or a non-borrowing call.
    EscapesReturn,
    /// Backing storage may be aliased by an escaping slice/view.
    EscapesSlice,
    /// Value is captured by an escaping closure, task, or generator.
    EscapesCapture,
    /// Value is passed to an unknown foreign binding, callback, or indirect call.
    EscapesForeign,
    /// Enclosing function or scope performs effects, handles, suspends, or uses
    /// dynamic runtime dictionaries / explicit scopes.
    SuspendingOrEffectful,
    /// Value is stored into mutable `var`, `Ref`, or mutable container storage.
    EscapesMutableStore,
    /// Loop-body allocation escapes its iteration and would grow unboundedly.
    UnboundedGrowth,
    /// Arena object holds ordinary RC children without a permitted finalizer.
    MixedChildNotFinalizable,
    /// Scope has too few heap allocations to amortize bump-arena setup cost.
    BelowCostThreshold,
}

/// Kind of heap allocation eligible for bounded bump-arena placement.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ArenaAllocKind {
    Adt,
    Tuple,
    Record,
    List,
    StringConcat,
    StringSlice,
    StringFromInt,
    Bytes,
}

/// Bounded lexical scope owning one inferred bump arena.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ArenaScopeKind {
    /// Created on function entry and destroyed on every function exit.
    Function,
    /// Created before a loop, reset at iteration end, destroyed on loop exit.
    LoopIteration { loop_node_id: usize },
}

/// Decision trace entry for one candidate allocation site.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArenaSite {
    pub enclosing: SymbolId,
    /// Pointer identity (`ptr::from_ref(expr) as usize`) within the immutable
    /// [`SpecializedProgram`] during codegen.
    pub node_id: usize,
    pub binding: Option<String>,
    pub kind: ArenaAllocKind,
    pub span: Span,
    pub scope_id: Option<usize>,
    pub admitted: bool,
    /// True when the arena-allocated object may contain pointers to ordinary
    /// RC-managed heap objects and must register its drop callback with the arena.
    pub needs_finalizer: bool,
    /// Estimated RC retain/release operations omitted for this site.
    pub omitted_rc_ops: usize,
    pub skip_reason: Option<ArenaSkipReason>,
}

/// One admitted bounded arena scope inside a function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArenaScope {
    pub id: usize,
    pub kind: ArenaScopeKind,
    pub initial_slab_bytes: u32,
    pub max_retained_bytes: u32,
    /// Admitted allocation expression `node_id`s routed into this arena.
    pub alloc_nodes: BTreeSet<usize>,
    /// Local variable names whose values are provably always arena-local here.
    pub arena_locals: BTreeSet<String>,
    /// Subset of `alloc_nodes` that require registering a drop finalizer.
    pub finalizable_nodes: BTreeSet<usize>,
}

/// Per-function bounded arena plan consumed by backend lowering.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FnArenaPlan {
    pub scopes: Vec<ArenaScope>,
    /// Allocation expression `node_id` -> `(scope_id, needs_finalizer)`.
    pub site_to_scope: BTreeMap<usize, (usize, bool)>,
    /// Loop expression `node_id` -> `scope_id`.
    pub loop_scopes: BTreeMap<usize, usize>,
    /// Function-level arena scope id, if admitted.
    pub function_scope: Option<usize>,
}

impl FnArenaPlan {
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.scopes.is_empty()
    }

    #[must_use]
    pub fn scope(&self, id: usize) -> Option<&ArenaScope> {
        self.scopes.iter().find(|s| s.id == id)
    }
}

/// Whole-program bounded arena placement plan.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ArenaPlan {
    pub functions: BTreeMap<SymbolId, FnArenaPlan>,
    /// Conservative callee parameter-borrowing summary (`true` = param never escapes).
    pub param_borrows: BTreeMap<SymbolId, Vec<bool>>,
}

impl ArenaPlan {
    #[must_use]
    pub fn for_fn(&self, sym: &SymbolId) -> Option<&FnArenaPlan> {
        self.functions.get(sym)
    }
}

/// Structured analysis summary and skip counts emitted by [`infer_arenas`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ArenaReport {
    pub analyzed_functions: usize,
    pub fast_skipped_functions: usize,
    pub admitted_functions: usize,
    pub admitted_scopes: usize,
    pub admitted_allocs: usize,
    pub mixed_finalizable_allocs: usize,
    pub omitted_rc_ops: usize,
    pub slice_promotions: usize,
    pub skipped: BTreeMap<ArenaSkipReason, usize>,
    pub sites: Vec<ArenaSite>,
}

impl ArenaReport {
    pub(super) fn record_skip(
        &mut self,
        enclosing: &SymbolId,
        node_id: usize,
        binding: Option<String>,
        kind: ArenaAllocKind,
        span: Span,
        reason: ArenaSkipReason,
    ) {
        *self.skipped.entry(reason).or_insert(0) += 1;
        self.sites.push(ArenaSite {
            enclosing: enclosing.clone(),
            node_id,
            binding,
            kind,
            span,
            scope_id: None,
            admitted: false,
            needs_finalizer: false,
            omitted_rc_ops: 0,
            skip_reason: Some(reason),
        });
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "internal report helper capturing all admitted arena site fields"
    )]
    pub(super) fn record_admit(
        &mut self,
        enclosing: &SymbolId,
        node_id: usize,
        binding: Option<String>,
        kind: ArenaAllocKind,
        span: Span,
        scope_id: usize,
        needs_finalizer: bool,
        omitted_rc_ops: usize,
    ) {
        self.admitted_allocs += 1;
        if needs_finalizer {
            self.mixed_finalizable_allocs += 1;
        }
        self.omitted_rc_ops = self.omitted_rc_ops.saturating_add(omitted_rc_ops);
        self.sites.push(ArenaSite {
            enclosing: enclosing.clone(),
            node_id,
            binding,
            kind,
            span,
            scope_id: Some(scope_id),
            admitted: true,
            needs_finalizer,
            omitted_rc_ops,
            skip_reason: None,
        });
    }
}

/// Runs fast conservative escape and bounded-arena inference across `program`.
///
/// The returned [`ArenaPlan`] references expression `node_id`s derived from
/// `ptr::from_ref(expr) as usize` and remains valid while `program` is
/// borrowed immutably during codegen.
#[must_use]
pub fn infer_arenas(
    program: &SpecializedProgram,
    config: &ArenaConfig,
) -> (ArenaPlan, ArenaReport) {
    analyze::run_infer(program, config)
}
