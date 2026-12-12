//! Prepared bytecode image, pass options, pool tables, and preparation errors.

use std::collections::BTreeMap;
use std::{error, fmt};

#[cfg(not(target_arch = "wasm32"))]
use flick_core::ir::memory::ForeignCallSpec;
use flick_core::ir::memory::{
    self, CellLayout, CodeId, DebugSite, Intrinsic, MemorySpan, Name, ValueRep,
};
use flick_core::types::OpClass;
#[cfg(feature = "vm-plugins")]
use serde::{Deserialize, Serialize};

#[cfg(feature = "vm-plugins")]
use crate::plugins::PluginError;
use crate::reference::DictLabelId;

use super::machine_try_fuse::ScalarTryTemplate;
use super::opcode::{Immediate, Instr};
use super::opt_scalar_handlers::ScalarTailTemplate;

/// Toggleable Engine bytecode preparation passes (`#981`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[allow(clippy::struct_excessive_bools)]
pub struct PrepareOpts {
    pub fuse: bool,
    pub closed_dict_pool: bool,
    pub closure_spec: bool,
    pub short_apply: bool,
    pub owned_proj: bool,
    pub scalar_handlers: bool,
    pub try_unit_arm: bool,
    pub direct_calls: bool,
    pub scalarize_calls: bool,
}

impl Default for PrepareOpts {
    fn default() -> Self {
        Self::all()
    }
}

impl PrepareOpts {
    /// Enables intra-block fusion and all 6 bytecode preparation optimizations.
    #[must_use]
    pub const fn all() -> Self {
        Self {
            fuse: true,
            closed_dict_pool: true,
            closure_spec: true,
            short_apply: true,
            owned_proj: true,
            scalar_handlers: true,
            try_unit_arm: true,
            direct_calls: true,
            scalarize_calls: true,
        }
    }

    /// Disables fusion and all bytecode preparation passes (`prepare_base`).
    #[must_use]
    pub const fn base() -> Self {
        Self {
            fuse: false,
            closed_dict_pool: false,
            closure_spec: false,
            short_apply: false,
            owned_proj: false,
            scalar_handlers: false,
            try_unit_arm: false,
            direct_calls: false,
            scalarize_calls: false,
        }
    }

    /// Enables baseline intra-block fusion only, with all `#981` passes off.
    #[must_use]
    pub const fn fused_only() -> Self {
        Self {
            fuse: true,
            ..Self::base()
        }
    }
}

/// Summary statistics for a prepared Engine bytecode image.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct PreparedStats {
    pub functions: usize,
    pub instructions: usize,
    pub fused_compute: usize,
    pub fused_compare_branch: usize,
    pub fused_update_cell: usize,
    pub fused_match_flag: usize,
    pub fused_tail_calls: usize,
    pub dict_pool: usize,
    pub load_pool: usize,
    pub closure_spec: usize,
    pub spec_functions: usize,
    pub guard_inlined: usize,
    pub unpack_owned: usize,
    pub perform_scalar: usize,
    pub try_call: usize,
    pub perform_unit_memo: usize,
    pub call_direct: usize,
    pub tail_call_direct: usize,
    pub return_multi: usize,
}

/// Closed compile-time value operand stored inside [`PoolEntry`].
#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub(crate) enum PoolVal {
    Immediate(Immediate),
    String(String),
    StaticClosure(usize),
    Node(usize),
}

/// Heap-allocated node template inside [`Prepared::dict_pool`].
#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub(crate) enum PoolNodeKind {
    Closure {
        code: usize,
        captures: Vec<PoolVal>,
    },
    Dictionary {
        entries: Vec<(usize, bool, PoolVal)>,
    },
    Tagged {
        tag: usize,
        fields: Vec<PoolVal>,
        dicts: Vec<PoolVal>,
        rep: ValueRep,
        layout: Option<CellLayout>,
    },
    Record {
        fields: Vec<(String, PoolVal)>,
    },
}

/// Topological DAG entry in [`Prepared::dict_pool`]; all `PoolVal::Node(id)`
/// children satisfy `id < pool_id`.
#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub(crate) struct PoolEntry {
    pub(crate) kind: PoolNodeKind,
    /// `(global_idx, expected_init_code)` guards checked before pool hit.
    pub(crate) guard_globals: Vec<(usize, usize)>,
}

/// Reconstruction source for an original closure capture on [`SpecRecipe`].
#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub(crate) enum SpecCaptureSource {
    Kept(usize),
    Pool(PoolVal),
}

/// Canonical `(base_ir_code, base_captures)` recipe for a specialized closure
/// function so escaping session closures normalize back to `Program` codes.
#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub(crate) struct SpecRecipe {
    pub(crate) base_ir_code: CodeId,
    pub(crate) base_captures: Vec<SpecCaptureSource>,
}

/// Interned effect operation descriptor for fast handler lookup and caching.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub(crate) struct PreparedOp {
    pub(crate) effect: String,
    pub(crate) op: String,
    pub(crate) console_fallback: Option<Intrinsic>,
}

/// Compiled operation entry installed by [`Instr::Handle`].
#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub(crate) struct CompiledHandlerOp {
    pub(crate) op_id: usize,
    pub(crate) class: OpClass,
    pub(crate) dicts: usize,
    pub(crate) arity: usize,
    pub(crate) function: usize,
}

/// A validated, bytecode-compiled Engine VM image rooted at one entry global.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub struct Prepared {
    pub(crate) functions: Vec<CompiledFunction>,
    pub(crate) record_read_sites: usize,
    pub(crate) ir_codes: Vec<CodeId>,
    pub(crate) code_indices: BTreeMap<CodeId, usize>,
    pub(crate) globals: Vec<usize>,
    pub(crate) global_names: Vec<Name>,
    pub(crate) entry: usize,
    pub(crate) root: Option<usize>,
    pub(crate) tags: Vec<String>,
    pub(crate) dictionary_fields: Vec<String>,
    pub(crate) dictionary_label_ids: Vec<DictLabelId>,
    pub(crate) loops: Vec<String>,
    pub(crate) operations: Vec<PreparedOp>,
    #[cfg(not(target_arch = "wasm32"))]
    #[cfg_attr(feature = "vm-plugins", serde(default))]
    pub(crate) native_calls: Vec<ForeignCallSpec>,
    #[cfg_attr(feature = "vm-plugins", serde(default))]
    pub(crate) dict_pool: Vec<PoolEntry>,
    #[cfg_attr(feature = "vm-plugins", serde(default))]
    pub(crate) spec_origins: BTreeMap<usize, usize>,
    #[cfg_attr(feature = "vm-plugins", serde(default))]
    pub(crate) spec_recipes: BTreeMap<CodeId, SpecRecipe>,
    #[cfg_attr(feature = "vm-plugins", serde(default))]
    pub(crate) scalar_arms: BTreeMap<usize, ScalarTailTemplate>,
    #[cfg_attr(feature = "vm-plugins", serde(default))]
    pub(crate) scalar_try_callees: BTreeMap<usize, ScalarTryTemplate>,
    #[cfg_attr(feature = "vm-plugins", serde(default))]
    pub(crate) pure_unit_arms: BTreeMap<usize, Vec<(usize, usize)>>,
}

impl Prepared {
    /// Returns the source span preserved for bytecode instruction `(code, pc)`, if any.
    #[must_use]
    pub(crate) fn span(&self, code: usize, pc: usize) -> Option<MemorySpan> {
        self.functions
            .get(code)
            .and_then(|function| function.spans.get(pc).copied().flatten())
    }

    /// Returns instruction and fusion counts across all reachable functions.
    #[must_use]
    pub fn stats(&self) -> PreparedStats {
        let mut stats = PreparedStats {
            functions: self.functions.len(),
            dict_pool: self.dict_pool.len(),
            spec_functions: self.spec_origins.len(),
            ..PreparedStats::default()
        };
        for function in &self.functions {
            stats.instructions += function.instructions.len();
            for instr in &function.instructions {
                match instr {
                    Instr::Compute { .. } => stats.fused_compute += 1,
                    Instr::CompareBranch { .. } => stats.fused_compare_branch += 1,
                    Instr::UpdateCell { .. } => stats.fused_update_cell += 1,
                    Instr::MatchFlag { .. } | Instr::MatchBranch { .. } => {
                        stats.fused_match_flag += 1;
                    }
                    Instr::TailCall { .. } | Instr::TailApply { .. } => {
                        stats.fused_tail_calls += 1;
                    }
                    Instr::LoadPool { .. } => stats.load_pool += 1,
                    Instr::ClosureSpec(_) => stats.closure_spec += 1,
                    Instr::GuardInlined { .. } => stats.guard_inlined += 1,
                    Instr::UnpackOwned { .. } => stats.unpack_owned += 1,
                    Instr::PerformScalar { .. } => stats.perform_scalar += 1,
                    Instr::TryCall(_) => stats.try_call += 1,
                    Instr::PerformUnitMemo { .. } => stats.perform_unit_memo += 1,
                    Instr::CallDirect(_) => stats.call_direct += 1,
                    Instr::TailCallDirect(_) => stats.tail_call_direct += 1,
                    Instr::ReturnMulti { .. } => stats.return_multi += 1,
                    _ => {}
                }
            }
        }
        stats
    }
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub(crate) struct CompiledFunction {
    pub(crate) params: Vec<usize>,
    pub(crate) slots: usize,
    pub(crate) instructions: Vec<Instr>,
    pub(crate) spans: Vec<Option<MemorySpan>>,
    /// Precomputed straight-line batchable basic-block lengths per PC.
    #[cfg_attr(feature = "vm-plugins", serde(skip))]
    pub(crate) block_len: Box<[u16]>,
    /// Debugger metadata, which no instruction reads.
    #[cfg_attr(feature = "vm-plugins", serde(skip))]
    pub(crate) debug: FunctionDebug,
}

/// What a debugger knows of a compiled function.
#[derive(Debug, Clone, Default)]
pub(crate) struct FunctionDebug {
    pub(crate) helper: bool,
    pub(crate) prologue: Option<MemorySpan>,
    pub(crate) slots: Vec<(usize, DebugSite)>,
}

/// Structured failure when preparing a memory-IR program for the Engine.
#[derive(Debug, PartialEq, Eq)]
pub enum PrepareError {
    /// The input memory IR failed linear/ownership validation.
    Invalid(memory::Error),
    /// The requested entry global does not exist in the program.
    UnknownEntry(Name),
    /// A reachable memory-IR operation is not supported by the Engine yet.
    Unsupported {
        code: CodeId,
        operation: String,
        span: Option<MemorySpan>,
    },
    /// A VM plugin refused or broke the preparation, as a pass does.
    #[cfg(feature = "vm-plugins")]
    Plugin(PluginError),
}

impl PrepareError {
    #[must_use]
    pub const fn span(&self) -> Option<MemorySpan> {
        match self {
            Self::Unsupported { span, .. } => *span,
            Self::Invalid(_) | Self::UnknownEntry(_) => None,
            #[cfg(feature = "vm-plugins")]
            Self::Plugin(_) => None,
        }
    }

    #[must_use]
    pub fn operation(&self) -> Option<&str> {
        match self {
            Self::Unsupported { operation, .. } => Some(operation),
            Self::Invalid(_) | Self::UnknownEntry(_) => None,
            #[cfg(feature = "vm-plugins")]
            Self::Plugin(_) => None,
        }
    }
}

impl fmt::Display for PrepareError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Invalid(error) => write!(f, "invalid memory IR: {error}"),
            Self::UnknownEntry(name) => write!(f, "unknown entry {}.{}", name.module, name.name),
            Self::Unsupported {
                code,
                operation,
                span: Some(span),
            } => write!(
                f,
                "the Engine VM does not support operation `{operation}` in memory code {code} \
                 (file {}, bytes {}..{})",
                span.file, span.start, span.end
            ),
            Self::Unsupported {
                code,
                operation,
                span: None,
            } => write!(
                f,
                "the Engine VM does not support operation `{operation}` in memory code {code}"
            ),
            #[cfg(feature = "vm-plugins")]
            Self::Plugin(error) => write!(f, "{error}"),
        }
    }
}

impl error::Error for PrepareError {
    fn source(&self) -> Option<&(dyn error::Error + 'static)> {
        match self {
            Self::Invalid(error) => Some(error),
            #[cfg(feature = "vm-plugins")]
            Self::Plugin(error) => Some(error),
            Self::UnknownEntry(_) | Self::Unsupported { .. } => None,
        }
    }
}
