//! Prepared bytecode image, pass options, pool tables, and preparation errors.

use std::collections::BTreeMap;
use std::{error, fmt};

#[cfg(not(target_arch = "wasm32"))]
use flick_core::ir::memory::ForeignCallSpec;
use flick_core::ir::memory::{
    self, CStructLayout, CellLayout, CodeId, DebugSite, FixedWidthIntrinsic, IntIntrinsic,
    Intrinsic, MemorySpan, Name, ValueRep,
};
use flick_core::types::OpClass;
#[cfg(feature = "vm-plugins")]
use serde::{Deserialize, Serialize};

use flick_vm_core::DictLabelId;
#[cfg(feature = "vm-plugins")]
use flick_vm_core::plugins_abi::PluginError;

use super::flat_tables::FlatPreparedTables;
use super::machine_try_fuse::ScalarTryTemplate;
use super::opcode::{Immediate, Instr};
use super::opt_scalar_handlers::ScalarTailTemplate;

/// Checked string-indexing variant lowered into `Instr::StringCharCodeAtBranch`.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub enum StringReadKind {
    /// `String.char_code_at`: non-negative UTF-16 code unit (`Int`).
    #[default]
    CharCodeAt,
    /// `String.code_point_at`: non-negative Unicode scalar/surrogate code point (`Int`).
    CodePointAt,
    /// `String.char_at`: non-negative single UTF-16 code-unit `String`.
    CharAt,
    /// `String.at`: signed (negative-from-end) single UTF-16 code-unit `String`.
    At,
}

impl StringReadKind {
    #[must_use]
    pub const fn fusion_tag(self) -> &'static str {
        match self {
            Self::CharCodeAt => "str-char-code-at",
            Self::CodePointAt => "str-code-point-at",
            Self::CharAt => "str-char-at",
            Self::At => "str-at",
        }
    }
}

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
    pub join_calls: bool,
    pub adt_fuse: bool,
    pub list_get_fuse: bool,
    pub seq_next_fuse: bool,
    pub dict_spec: bool,
    pub match_unpack: bool,
    pub switch_tag: bool,
    pub tagged_sum_returns: bool,
}

impl Default for PrepareOpts {
    fn default() -> Self {
        Self::all()
    }
}

impl PrepareOpts {
    /// Enables intra-block fusion and all bytecode preparation optimizations.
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
            join_calls: true,
            adt_fuse: true,
            list_get_fuse: true,
            seq_next_fuse: true,
            dict_spec: true,
            match_unpack: true,
            switch_tag: true,
            tagged_sum_returns: true,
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
            join_calls: false,
            adt_fuse: false,
            list_get_fuse: false,
            seq_next_fuse: false,
            dict_spec: false,
            match_unpack: false,
            switch_tag: false,
            tagged_sum_returns: false,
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
    pub list_get_branch: usize,
    pub string_char_code_at_branch: usize,
    pub compare_ord_branch: usize,
    pub seq_next_branch: usize,
    pub switch_tag: usize,
}

/// Closed compile-time value operand stored inside [`PoolEntry`].
#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub enum PoolVal {
    Immediate(Immediate),
    String(String),
    StaticClosure(usize),
    Node(usize),
}

/// Heap-allocated node template inside [`Prepared::dict_pool`].
#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub enum PoolNodeKind {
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
pub struct PoolEntry {
    pub kind: PoolNodeKind,
    /// `(global_idx, expected_init_code)` guards checked before pool hit.
    pub guard_globals: Vec<(usize, usize)>,
}

/// Reconstruction source for an original closure capture on [`SpecRecipe`].
#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub enum SpecCaptureSource {
    Kept(usize),
    Pool(PoolVal),
}

/// Canonical `(base_ir_code, base_captures)` recipe for a specialized closure
/// function so escaping session closures normalize back to `Program` codes.
#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub struct SpecRecipe {
    pub base_ir_code: CodeId,
    pub base_captures: Vec<SpecCaptureSource>,
}

/// Interned effect operation descriptor for fast handler lookup and caching.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub struct PreparedOp {
    pub effect: String,
    pub op: String,
    pub console_fallback: Option<Intrinsic>,
}

/// Compiled operation entry installed by [`Instr::Handle`].
#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub struct CompiledHandlerOp {
    pub op_id: usize,
    pub class: OpClass,
    pub dicts: usize,
    pub arity: usize,
    pub function: usize,
}

/// A validated, bytecode-compiled Engine VM image rooted at one entry global.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub struct Prepared {
    pub functions: Vec<CompiledFunction>,
    pub record_read_sites: usize,
    pub ir_codes: Vec<CodeId>,
    pub code_indices: BTreeMap<CodeId, usize>,
    pub globals: Vec<usize>,
    pub global_names: Vec<Name>,
    pub entry: usize,
    pub root: Option<usize>,
    pub tags: Vec<String>,
    pub dictionary_fields: Vec<String>,
    pub dictionary_label_ids: Vec<DictLabelId>,
    pub loops: Vec<String>,
    pub operations: Vec<PreparedOp>,
    #[cfg(not(target_arch = "wasm32"))]
    #[cfg_attr(feature = "vm-plugins", serde(default))]
    pub native_calls: Vec<ForeignCallSpec>,
    #[cfg_attr(feature = "vm-plugins", serde(default))]
    pub dict_pool: Vec<PoolEntry>,
    #[cfg_attr(feature = "vm-plugins", serde(default))]
    pub spec_origins: BTreeMap<usize, usize>,
    #[cfg_attr(feature = "vm-plugins", serde(default))]
    pub spec_recipes: BTreeMap<CodeId, SpecRecipe>,
    #[cfg_attr(feature = "vm-plugins", serde(default))]
    pub scalar_arms: BTreeMap<usize, ScalarTailTemplate>,
    #[cfg_attr(feature = "vm-plugins", serde(default))]
    pub scalar_try_callees: BTreeMap<usize, ScalarTryTemplate>,
    #[cfg_attr(feature = "vm-plugins", serde(default))]
    pub pure_unit_arms: BTreeMap<usize, Vec<(usize, usize)>>,
    /// Direct 2-argument entry points synthesized from curried `(entry_code, outer_caps)` pairs.
    #[cfg_attr(feature = "vm-plugins", serde(default))]
    pub binary_closures: BTreeMap<(usize, usize), usize>,
    /// C layouts of the plain-data `@c "struct"` values, from `Program::c_structs`.
    #[cfg_attr(feature = "vm-plugins", serde(default))]
    pub c_structs: Vec<CStructLayout>,
    #[cfg_attr(feature = "vm-plugins", serde(skip))]
    pub flat_tables: FlatPreparedTables,
}

impl Prepared {
    /// Returns the source span preserved for bytecode instruction `(code, pc)`, if any.
    #[must_use]
    pub fn span(&self, code: usize, pc: usize) -> Option<MemorySpan> {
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
                    Instr::ListGetBranch { .. } => stats.list_get_branch += 1,
                    Instr::StringCharCodeAtBranch { .. } => stats.string_char_code_at_branch += 1,
                    Instr::CompareOrdBranch { .. } => stats.compare_ord_branch += 1,
                    Instr::SeqNextBranch { .. } => stats.seq_next_branch += 1,
                    Instr::SwitchTag(_) => stats.switch_tag += 1,
                    _ => {}
                }
            }
        }
        stats
    }
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub struct CompiledFunction {
    pub params: Vec<usize>,
    pub slots: usize,
    pub instructions: Vec<Instr>,
    pub spans: Vec<Option<MemorySpan>>,
    /// Precomputed straight-line batchable basic-block lengths per PC.
    #[cfg_attr(feature = "vm-plugins", serde(skip))]
    pub block_len: Box<[u16]>,
    /// Debugger metadata, which no instruction reads.
    #[cfg_attr(feature = "vm-plugins", serde(skip))]
    pub debug: FunctionDebug,
}

/// What a debugger knows of a compiled function.
#[derive(Debug, Clone, Default)]
pub struct FunctionDebug {
    pub helper: bool,
    pub prologue: Option<MemorySpan>,
    pub slots: Vec<(usize, DebugSite)>,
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

/// Pure 32-bit `Int` and 64-bit `Int64` bit operations executed directly by the Engine.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub enum BitOp {
    BitAnd,
    BitOr,
    BitXor,
    BitNot,
    ShiftLeft,
    ShiftRight,
    ShiftRightUnsigned,
    Int64BitAnd,
    Int64BitOr,
    Int64BitXor,
    Int64BitNot,
    Int64ShiftLeft,
    Int64ShiftRight,
    Int64ShiftRightUnsigned,
}

impl BitOp {
    #[must_use]
    pub const fn from_intrinsic(kind: Intrinsic) -> Option<Self> {
        match kind {
            Intrinsic::Int(IntIntrinsic::BitAnd) => Some(Self::BitAnd),
            Intrinsic::Int(IntIntrinsic::BitOr) => Some(Self::BitOr),
            Intrinsic::Int(IntIntrinsic::BitXor) => Some(Self::BitXor),
            Intrinsic::Int(IntIntrinsic::BitNot) => Some(Self::BitNot),
            Intrinsic::Int(IntIntrinsic::ShiftLeft) => Some(Self::ShiftLeft),
            Intrinsic::Int(IntIntrinsic::ShiftRight) => Some(Self::ShiftRight),
            Intrinsic::Int(IntIntrinsic::ShiftRightUnsigned) => Some(Self::ShiftRightUnsigned),
            Intrinsic::FixedWidth(FixedWidthIntrinsic::Int64BitAnd) => Some(Self::Int64BitAnd),
            Intrinsic::FixedWidth(FixedWidthIntrinsic::Int64BitOr) => Some(Self::Int64BitOr),
            Intrinsic::FixedWidth(FixedWidthIntrinsic::Int64BitXor) => Some(Self::Int64BitXor),
            Intrinsic::FixedWidth(FixedWidthIntrinsic::Int64BitNot) => Some(Self::Int64BitNot),
            Intrinsic::FixedWidth(FixedWidthIntrinsic::Int64ShiftLeft) => {
                Some(Self::Int64ShiftLeft)
            }
            Intrinsic::FixedWidth(FixedWidthIntrinsic::Int64ShiftRight) => {
                Some(Self::Int64ShiftRight)
            }
            Intrinsic::FixedWidth(FixedWidthIntrinsic::Int64ShiftRightUnsigned) => {
                Some(Self::Int64ShiftRightUnsigned)
            }
            _ => None,
        }
    }

    #[must_use]
    pub const fn intrinsic(self) -> Intrinsic {
        match self {
            Self::BitAnd => Intrinsic::Int(IntIntrinsic::BitAnd),
            Self::BitOr => Intrinsic::Int(IntIntrinsic::BitOr),
            Self::BitXor => Intrinsic::Int(IntIntrinsic::BitXor),
            Self::BitNot => Intrinsic::Int(IntIntrinsic::BitNot),
            Self::ShiftLeft => Intrinsic::Int(IntIntrinsic::ShiftLeft),
            Self::ShiftRight => Intrinsic::Int(IntIntrinsic::ShiftRight),
            Self::ShiftRightUnsigned => Intrinsic::Int(IntIntrinsic::ShiftRightUnsigned),
            Self::Int64BitAnd => Intrinsic::FixedWidth(FixedWidthIntrinsic::Int64BitAnd),
            Self::Int64BitOr => Intrinsic::FixedWidth(FixedWidthIntrinsic::Int64BitOr),
            Self::Int64BitXor => Intrinsic::FixedWidth(FixedWidthIntrinsic::Int64BitXor),
            Self::Int64BitNot => Intrinsic::FixedWidth(FixedWidthIntrinsic::Int64BitNot),
            Self::Int64ShiftLeft => Intrinsic::FixedWidth(FixedWidthIntrinsic::Int64ShiftLeft),
            Self::Int64ShiftRight => Intrinsic::FixedWidth(FixedWidthIntrinsic::Int64ShiftRight),
            Self::Int64ShiftRightUnsigned => {
                Intrinsic::FixedWidth(FixedWidthIntrinsic::Int64ShiftRightUnsigned)
            }
        }
    }

    #[must_use]
    pub const fn mnemonic(self) -> &'static str {
        match self {
            Self::BitAnd => "bit_and",
            Self::BitOr => "bit_or",
            Self::BitXor => "bit_xor",
            Self::BitNot => "bit_not",
            Self::ShiftLeft => "shl",
            Self::ShiftRight => "shr",
            Self::ShiftRightUnsigned => "ushr",
            Self::Int64BitAnd => "i64_bit_and",
            Self::Int64BitOr => "i64_bit_or",
            Self::Int64BitXor => "i64_bit_xor",
            Self::Int64BitNot => "i64_bit_not",
            Self::Int64ShiftLeft => "i64_shl",
            Self::Int64ShiftRight => "i64_shr",
            Self::Int64ShiftRightUnsigned => "i64_ushr",
        }
    }

    #[must_use]
    pub const fn is_unary(self) -> bool {
        matches!(self, Self::BitNot | Self::Int64BitNot)
    }

    #[must_use]
    pub const fn is_int64(self) -> bool {
        matches!(
            self,
            Self::Int64BitAnd
                | Self::Int64BitOr
                | Self::Int64BitXor
                | Self::Int64BitNot
                | Self::Int64ShiftLeft
                | Self::Int64ShiftRight
                | Self::Int64ShiftRightUnsigned
        )
    }
}
