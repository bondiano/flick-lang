//! Target-capability-gated dead-version analysis for automatic transient
//! collection sessions (`#1055`).
//!
//! When every intermediate version in a chain of pure collection updates is
//! provably dead (used once, solely by the next update, and never captured by a
//! closure, stored in data, sent across a fiber, or passed to unknown code), a
//! backend whose component declares edit-token transient sessions for that
//! collection can execute the chain inside a single session and close the edit
//! token on every normal or failing exit.
//!
//! Specification and proof obligations: `docs/formal/transients.md` and
//! `formal/Formal/Equiv/Transient.lean`.

mod analyze;
mod analyze_chains;
pub mod materialize;
mod materialize_emit;
mod materialize_mut;
mod materialize_tail;
#[cfg(test)]
mod materialize_tests;
pub mod ops;
mod safety;
mod safety_escape;
pub mod session;
#[cfg(test)]
mod tests;

use std::collections::HashMap;
use std::ptr;

use crate::Known;
use crate::ir::{Expr, Module};

pub use analyze::{analyze_module, analyze_module_stats};
pub use materialize::{MaterializeResult, materialize_expr, materialize_module};
pub use session::{SessionMarker, SessionOp, TRANSIENT_MODULE};

/// Collection families for which a target backend provides edit-token transient
/// sessions. Disabled (`TransientCaps::NONE`) by default so targets without
/// session primitives (JS, Wasm) remain unaffected.
#[expect(
    clippy::struct_excessive_bools,
    reason = "explicit per-collection target capability flags"
)]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct TransientCaps {
    pub hashmap: bool,
    pub hashset: bool,
    pub trie: bool,
    pub hashring: bool,
}

impl TransientCaps {
    /// No collection transient sessions supported (default for JS/Wasm).
    pub const NONE: Self = Self {
        hashmap: false,
        hashset: false,
        trie: false,
        hashring: false,
    };

    /// Full Go backend transient session support (`HashMap`, `HashSet`, `Trie`, `HashRing`).
    pub const ALL_GO: Self = Self {
        hashmap: true,
        hashset: true,
        trie: true,
        hashring: true,
    };

    /// Full VM transient session support (`HashMap`, `HashSet`, `Trie`, `HashRing`).
    pub const ALL_VM: Self = Self {
        hashmap: true,
        hashset: true,
        trie: true,
        hashring: true,
    };

    /// Full LLVM native transient session support (`HashMap`, `HashSet`, `Trie`, `HashRing`).
    pub const ALL_NATIVE: Self = Self {
        hashmap: true,
        hashset: true,
        trie: true,
        hashring: true,
    };

    /// Returns `true` when no collection family is enabled.
    #[must_use]
    pub const fn is_empty(self) -> bool {
        !(self.hashmap || self.hashset || self.trie || self.hashring)
    }

    /// Reports whether `kind` has transient session primitives on this target.
    #[must_use]
    pub const fn supports(self, kind: CollectionKind) -> bool {
        match kind {
            CollectionKind::HashMap => self.hashmap,
            CollectionKind::HashSet => self.hashset,
            CollectionKind::Trie => self.trie,
            CollectionKind::HashRing => self.hashring,
        }
    }
}

/// Persistent collection families supported by the dead-version transient pass.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CollectionKind {
    HashMap,
    HashSet,
    Trie,
    HashRing,
}

impl CollectionKind {
    /// Canonical stdlib module name implementing this collection.
    #[must_use]
    pub const fn module_name(self) -> &'static str {
        match self {
            Self::HashMap => "HashMap",
            Self::HashSet => "HashSet",
            Self::Trie => "Trie",
            Self::HashRing => "HashRing",
        }
    }
}

/// Single-step persistent update operations that map to in-session edits.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UpdateOp {
    Insert,
    Remove,
    Modify,
    Add,
}

/// Deterministic reason a candidate update chain was declined.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DeclineReason {
    DisabledByTarget,
    MultiUse,
    CapturedByClosure,
    StoredInData,
    CrossesFiber,
    UnknownCall,
    EscapesHandle,
    TooShort,
    MixedCollection,
}

/// Deterministic per-module acceptance and decline counters for automatic
/// transient-session analysis.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct TransientStats {
    pub fold_left_sessions: u32,
    pub fold_right_sessions: u32,
    pub tail_loop_sessions: u32,
    pub let_mut_sessions: u32,
    pub pipeline_sessions: u32,
    pub declined_disabled: u32,
    pub declined_multi_use: u32,
    pub declined_captured: u32,
    pub declined_stored: u32,
    pub declined_fiber: u32,
    pub declined_unknown_call: u32,
    pub declined_handle: u32,
    pub declined_too_short: u32,
    pub declined_mixed: u32,
}

impl TransientStats {
    /// Total approved transient sessions across all chain shapes.
    #[must_use]
    pub const fn total_sessions(&self) -> u32 {
        self.fold_left_sessions
            .saturating_add(self.fold_right_sessions)
            .saturating_add(self.tail_loop_sessions)
            .saturating_add(self.let_mut_sessions)
            .saturating_add(self.pipeline_sessions)
    }

    pub(crate) fn record_decline(&mut self, reason: DeclineReason) {
        let slot = match reason {
            DeclineReason::DisabledByTarget => &mut self.declined_disabled,
            DeclineReason::MultiUse => &mut self.declined_multi_use,
            DeclineReason::CapturedByClosure => &mut self.declined_captured,
            DeclineReason::StoredInData => &mut self.declined_stored,
            DeclineReason::CrossesFiber => &mut self.declined_fiber,
            DeclineReason::UnknownCall => &mut self.declined_unknown_call,
            DeclineReason::EscapesHandle => &mut self.declined_handle,
            DeclineReason::TooShort => &mut self.declined_too_short,
            DeclineReason::MixedCollection => &mut self.declined_mixed,
        };
        *slot = slot.saturating_add(1);
    }
}

/// Approved `List.fold_left` or `List.fold_right` accumulator session.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FoldSessionPlan {
    pub collection: CollectionKind,
    pub right: bool,
    pub acc_param: String,
}

/// Approved self-tail-recursive accumulator session on a function parameter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TailSessionPlan {
    pub collection: CollectionKind,
    pub param_idx: usize,
    pub param_name: String,
}

/// Approved uncaptured `Stmt::Var` (`let mut`) session inside a `Block`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LetMutSessionPlan {
    pub collection: CollectionKind,
    pub var_idx: usize,
    /// Statement index where the session must finish (right before `stmts[k]`),
    /// or `None` to finish right before the block's result expression.
    pub end_stmt_idx: Option<usize>,
}

/// Approved single-use `let`-binding update chain inside a `Block`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LetChainPlan {
    pub collection: CollectionKind,
    pub start_stmt: usize,
    pub end_stmt: usize,
    /// Statement indices forming the linear chain in source order.
    pub step_stmts: Vec<usize>,
    /// Whether the block's final `result` expression is itself one final update
    /// step consuming the last chain binding.
    pub result_is_step: bool,
}

/// Per-module transient-session plan keyed by immutable IR expression pointer
/// identity (`*const Expr as usize`) for backend codegen.
#[derive(Debug, Default)]
pub struct TransientPlan {
    pub folds: HashMap<usize, FoldSessionPlan>,
    pub tail_loops: HashMap<usize, TailSessionPlan>,
    pub let_muts: HashMap<(usize, String), LetMutSessionPlan>,
    pub nested_pipelines: HashMap<usize, CollectionKind>,
    pub let_chains: HashMap<(usize, usize), LetChainPlan>,
    pub stats: TransientStats,
}

impl TransientPlan {
    /// Returns an empty plan when transient sessions are disabled.
    #[must_use]
    pub fn empty() -> Self {
        Self::default()
    }

    /// Analyzes `module` against `builtins` and `lang` under `caps`.
    #[must_use]
    pub fn for_module(
        module: &Module,
        builtins: &[&Module],
        lang: &Known<'_>,
        caps: TransientCaps,
    ) -> Self {
        analyze_module(module, builtins, lang, caps)
    }
}

/// Stable pointer identity key for an immutable IR expression node.
#[must_use]
pub fn expr_key(e: &Expr) -> usize {
    ptr::from_ref(e) as usize
}
