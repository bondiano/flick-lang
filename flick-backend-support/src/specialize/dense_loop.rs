//! Symbolic dense collection loop bounds, aliasing, alignment, and SIMD proof
//! analyzer (`#2562`), extending `#2535` beyond scalar remainder recurrences.
//!
//! Proves contiguous loop properties over `Bytes`, flat unboxed `List`,
//! `OwnedArray`/`Slice`, and `Local.Array`. Every proof carries explicit
//! premises (`DenseLoopProof`) keyed by stable structural [`ExprPath`]s (never
//! raw AST pointers) and fails closed with a structured [`DenseLoopSkipReason`]
//! whenever any soundness premise cannot be established.

mod access;
mod header;
mod scan;
mod walk;

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::memory::TypedMemoryProgram;
use flick_ir::{IrType, Lang, LangItem, OwnershipEvidence, TypeRef};

use super::SpecExpr;

/// Upper bound on AST nodes in an admitted dense loop body to bound code growth.
pub const MAX_DENSE_LOOP_NODES: usize = 96;

/// Maximum number of atomic byte predicates combined in a SIMD byte scan.
pub const MAX_SCAN_PREDICATES: usize = 8;

/// One deterministic structural step inside a [`SpecExpr`] tree.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PathStep {
    Stmt(u16),
    Tail,
    Cond,
    Then,
    Else,
    Lhs,
    Rhs,
    Func,
    Arg,
    Inner,
    StorageArg(u16),
    TupleElem(u16),
    ListElem(u16),
    ArmGuard(u16),
    ArmBody(u16),
}

/// Stable structural path from a loop body root to a sub-expression node.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExprPath(pub Vec<PathStep>);

impl ExprPath {
    /// Returns a child path with `step` appended.
    #[must_use]
    pub fn child(&self, step: PathStep) -> Self {
        let mut next = self.0.clone();
        next.push(step);
        Self(next)
    }
}

/// Contiguous collection family admitted for dense loop hoisting and SIMD.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DenseCollectionKind {
    /// Immutable packed `Bytes` (`flick:rt` `bytesLength`/`bytesAt`/`bytesGet`).
    Bytes,
    /// Contiguous unboxed `List` (`flick:rt` `listLength`/`listGet` or `Each`).
    List,
    /// Contiguous `OwnedArray` or `Slice` (`flick:rt` `ownedArray*` / `ownedArraySlice*`).
    OwnedArray,
    /// Mutable region-scoped `Local.Array` (`StorageOp::Array*` / `Slot*`).
    LocalArray,
}

/// Flat unboxed scalar element representation eligible for dense SIMD loops.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DenseElemKind {
    Byte,
    Int16,
    Int32,
    Int64,
    Float32,
    Float64,
    Bool,
}

impl DenseElemKind {
    /// Exact contiguous element stride in bytes inside `flick_array_t` / `flick_bytes_t`.
    #[must_use]
    pub const fn byte_size(self) -> u32 {
        match self {
            Self::Byte | Self::Bool => 1,
            Self::Int16 => 2,
            Self::Int32 | Self::Float32 => 4,
            Self::Int64 | Self::Float64 => 8,
        }
    }

    /// Natural scalar alignment in bytes.
    #[must_use]
    pub const fn natural_align(self) -> u32 {
        self.byte_size()
    }

    /// Whether this element type is an IEEE 754 floating-point type.
    #[must_use]
    pub const fn is_float(self) -> bool {
        matches!(self, Self::Float32 | Self::Float64)
    }

    /// Resolves a concrete [`TypeRef`] against `lang` items to a flat scalar element kind.
    #[must_use]
    pub fn from_type_ref(lang: &[LangItem], ty: &TypeRef) -> Option<Self> {
        let IrType::Named { module, name, args } = &**ty else {
            return None;
        };
        if !args.is_empty() {
            return None;
        }
        let item = lang
            .iter()
            .find(|l| l.module == *module && l.name == *name)?;
        match Lang::from_name(&item.lang)? {
            Lang::Int8 | Lang::UInt8 => Some(Self::Byte),
            Lang::Int16 | Lang::UInt16 => Some(Self::Int16),
            Lang::Int | Lang::UInt32 => Some(Self::Int32),
            Lang::Int64 | Lang::UInt64 => Some(Self::Int64),
            Lang::Float32 => Some(Self::Float32),
            Lang::Float => Some(Self::Float64),
            Lang::Bool => Some(Self::Bool),
            _ => None,
        }
    }
}

/// Aliasing guarantee for all buffers touched by a proved dense loop.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AliasingProof {
    /// Zero buffer writes; read-only loops have no cross-iteration memory dependence.
    ReadOnly,
    /// Single buffer read and written strictly at the same induction index `i`.
    SingleBufferSameIndex,
    /// Disjointness statically proved via `OwnershipEvidence` or distinct fresh allocations.
    ProvenDisjoint,
    /// Multiple buffers with writes; codegen MUST emit a runtime byte-range overlap
    /// guard (`dst_end <= src_start || src_end <= dst_start`) with a scalar fallback.
    RequiresRuntimeGuard,
}

/// Alignment guarantee for a buffer's base pointer.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AlignmentProof {
    /// Stronger alignment (in bytes) proven via required `MemoryProperty::Alignment`.
    Known(u32),
    /// Only natural element alignment (in bytes) is guaranteed (e.g. arbitrary sub-slice).
    ElementOnly(u32),
}

impl AlignmentProof {
    /// Guaranteed alignment in bytes safe to emit on LLVM loads/stores.
    #[must_use]
    pub const fn bytes(self) -> u32 {
        match self {
            Self::Known(a) | Self::ElementOnly(a) => a,
        }
    }
}

/// Symbolic upper-bound expression extracted from `i < bound`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DenseBoundExpr {
    /// Inline length query on an invariant collection (`len(buffer)`).
    BufferLen {
        buffer: String,
        kind: DenseCollectionKind,
    },
    /// Invariant `i32` local variable, optionally known equal to `len(buffer)`.
    LocalVar {
        name: String,
        known_len_of: Option<(String, DenseCollectionKind)>,
    },
    /// Non-negative compile-time constant upper bound.
    Const(i32),
}

/// Per-buffer summary aggregated across all accesses inside a dense loop.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DenseBufferSummary {
    pub var_name: String,
    pub collection: DenseCollectionKind,
    pub elem_kind: DenseElemKind,
    pub has_read: bool,
    pub has_write: bool,
    pub alignment: AlignmentProof,
}

/// One verified dense buffer read or write anchored at a stable [`ExprPath`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DenseBufferAccess {
    pub path: ExprPath,
    pub base_var: String,
    pub collection: DenseCollectionKind,
    pub elem_kind: DenseElemKind,
    pub is_write: bool,
    pub returns_option: bool,
    pub alignment: AlignmentProof,
}

/// One atomic comparison predicate against an unsigned byte `b` (`0..=255`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BytePred {
    EqConst(u8),
    EqLocal(String),
    LtConst(u8),
    LeConst(u8),
    GtConst(u8),
    GeConst(u8),
    BitAndNonZero(u8),
}

/// How a verified early-exit byte scan reports the first matching index.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ByteScanExit {
    /// `ControlLoop` `break i` or `break (Some i)`.
    BreakIndex { loop_id: String, wrap_some: bool },
    /// `while` loop assigning `result_var = i` (and optional `stop_flag = true`).
    AssignAndStop {
        result_var: String,
        stop_flag: Option<String>,
    },
}

/// Verified early-exit byte scan plan (byte search, UTF-8 ASCII prefix, JSON delimiter).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ByteScanPlan {
    pub buffer_var: String,
    pub predicates: Vec<BytePred>,
    pub exit_kind: ByteScanExit,
}

/// High-level kernel classification for a proved dense loop.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DenseLoopKind {
    /// Elementwise array/slice transform (`dst[i] = f(src[i])` or in-place).
    Transform,
    /// Associative wrapping integer reduction or count over dense buffers.
    IntReduction,
    /// Early-exit byte search, UTF-8 ASCII prefix scan, or JSON delimiter scan.
    ByteScan(ByteScanPlan),
    /// General proved dense indexed loop with hoisted base pointers and bounds.
    DenseIndexed,
}

/// Explicit reason a loop declined dense-loop bounds hoisting or SIMD vectorization.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DenseLoopSkipReason {
    /// Loop body exceeds `MAX_DENSE_LOOP_NODES`.
    BodyTooLarge { nodes: usize, limit: usize },
    /// Loop condition is not a monotonic `i < bound` upper-bound check.
    NonCanonicalCondition,
    /// Induction variable is mutated outside its single trailing `i = i + 1` step.
    MutatedIndexInBody { index_var: String },
    /// Induction step is not a constant `+ 1` stride.
    NonUnitStride { index_var: String },
    /// Bound variable or base buffer binding is mutated inside the loop body.
    MutatedBoundOrBuffer { name: String },
    /// Loop body contains no contiguous dense collection access.
    NoDenseAccess,
    /// Collection element type is boxed/managed or not a supported flat scalar.
    BoxedOrUnsupportedElement { buffer: String },
    /// Buffer index does not provably stay within `0 <= idx < len` for all iterations.
    UnprovenBounds { buffer: String },
    /// Multiple buffers with writes lack static proof and cannot be runtime-guarded.
    UnknownAliasing {
        write_buffer: String,
        other_buffer: String,
    },
    /// Floating-point reduction across iterations would violate IEEE 754 order if reassociated.
    FloatingPointReductionOrder { acc_var: String },
    /// Body contains division, remainder, traps, checked ops, or opaque calls.
    TrappingOrSideEffectingOp { detail: String },
    /// Body contains effects, handlers, tasks, awaits, yields, or indirect calls.
    EffectfulOrSuspending,
    /// Early exit combines with writes or unsupported exit shape.
    UnsupportedEarlyExit,
}

/// Complete verified proof certificate for a dense collection loop (`#2562`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DenseLoopProof {
    /// Monotonic `i32` loop induction variable name.
    pub index_var: String,
    /// Primary invariant base buffer variable name.
    pub base_var: String,
    /// Symbolic upper bound from the loop header (`i < len_expr`).
    pub len_expr: DenseBoundExpr,
    /// Constant positive induction stride (always `1`).
    pub stride: u32,
    /// Primary flat element kind.
    pub elem_kind: DenseElemKind,
    /// Aliasing / disjointness guarantee across all accessed buffers.
    pub non_aliasing: AliasingProof,
    /// Explicit stronger alignment in bytes if proved across all accessed buffers.
    pub alignment_known: Option<u32>,
    /// True when `0 <= i < len(buf)` holds for every accessed buffer without an entry guard;
    /// false requires a single pre-loop guard `0 <= start && bound <= len(buf)` + scalar fallback.
    pub bounds_proven: bool,
    /// Classified dense kernel shape.
    pub loop_kind: DenseLoopKind,
    /// Whether the loop can exit early before `len_expr` (preserving first-match index).
    pub has_early_exit: bool,
    /// All unique buffers accessed by the loop in deterministic order.
    pub buffers: Vec<DenseBufferSummary>,
    /// Every proved access site keyed by stable structural [`ExprPath`].
    pub accesses: Vec<DenseBufferAccess>,
    /// Structural paths of the proved non-wrapping induction increment (`i + 1`).
    pub step_paths: BTreeSet<ExprPath>,
    /// AST node count of the proved loop body (`<= MAX_DENSE_LOOP_NODES`).
    pub body_nodes: usize,
}

impl DenseLoopProof {
    /// Looks up a proved buffer summary by variable name.
    #[must_use]
    pub fn buffer(&self, name: &str) -> Option<&DenseBufferSummary> {
        self.buffers.iter().find(|b| b.var_name == name)
    }

    /// Whether codegen must emit a pre-loop guard and reachable scalar fallback loop.
    #[must_use]
    pub const fn needs_runtime_guard(&self) -> bool {
        !self.bounds_proven || matches!(self.non_aliasing, AliasingProof::RequiresRuntimeGuard)
    }
}

/// Callback resolving `(module, name)` of a `CallForeign` to `(foreign_module, foreign_export)`.
pub type ForeignResolver<'a> = &'a dyn Fn(&str, &str) -> Option<(String, String)>;

/// Surrounding lexical facts and ownership evidence supplied by the caller.
pub struct DenseLoopContext<'a> {
    /// Mutable `var` names known initialized to `0` at loop entry.
    pub known_zero_vars: &'a BTreeSet<String>,
    /// Invariant `let` bindings known equal to `len(buffer)` (`var -> (buf, kind)`).
    pub known_len_bindings: &'a BTreeMap<String, (String, DenseCollectionKind)>,
    /// Local buffer bindings freshly allocated without aliasing or slicing.
    pub fresh_exclusive_buffers: &'a BTreeSet<String>,
    /// Validated ownership evidence from `TypedMemoryProgram` and module exports.
    pub ownership_evidence: &'a [OwnershipEvidence],
    /// Current top-level item name (for matching `OwnershipEvidence.item`).
    pub current_item: Option<&'a str>,
    /// Language items for flat element type resolution.
    pub lang: &'a [LangItem],
    /// Resolves a `CallForeign(module, name)` target to `(foreign_module, foreign_export)`.
    pub foreign_resolver: ForeignResolver<'a>,
}

/// Collects validated ownership evidence from an optional [`TypedMemoryProgram`] and
/// module export tables, dropping any malformed claim fail-closed.
#[must_use]
pub fn collect_ownership_evidence(
    typed_memory: Option<&TypedMemoryProgram>,
    module_evidence: &[OwnershipEvidence],
) -> Vec<OwnershipEvidence> {
    let mut out = Vec::new();
    if let Some(tm) = typed_memory {
        for claim in tm.ownership_evidence.values() {
            if claim.validate_shape().is_ok() && !out.contains(claim) {
                out.push(claim.clone());
            }
        }
    }
    for claim in module_evidence {
        if claim.validate_shape().is_ok() && !out.contains(claim) {
            out.push(claim.clone());
        }
    }
    out
}

/// Attempts to prove dense contiguous collection loop properties for a `while` or
/// `ControlLoop` (`cond`, `body`), returning either a verified [`DenseLoopProof`]
/// or the exact [`DenseLoopSkipReason`] that failed.
pub fn prove_dense_while_loop(
    cond: &SpecExpr,
    body: &SpecExpr,
    loop_id: Option<&str>,
    ctx: &DenseLoopContext<'_>,
) -> Result<DenseLoopProof, DenseLoopSkipReason> {
    walk::prove_while(cond, body, loop_id, ctx)
}

/// Attempts to prove dense contiguous properties for a flat `List` `Each` loop
/// (`for elem in source do body`), enabling hoisted base pointers and LLVM vectorization.
pub fn prove_dense_each_loop(
    source: &SpecExpr,
    elem_binder: &str,
    body: &SpecExpr,
    ctx: &DenseLoopContext<'_>,
) -> Result<DenseLoopProof, DenseLoopSkipReason> {
    walk::prove_each(source, elem_binder, body, ctx)
}
