//! Immediate scalar operands, value sources, and boxed instruction payloads
//! shared by [`super::opcode::Instr`].

#[cfg(feature = "vm-plugins")]
use serde::{Deserialize, Serialize};

use flick_vm_core::Value;
use flick_vm_core::flat::{FlatHeap, FlatVal};

/// Copyable immediate scalar values stored directly in bytecode instructions.
#[derive(Debug, Clone, Copy, PartialEq)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub enum Immediate {
    Unit,
    Bool(bool),
    Int(i32),
    Int8(i8),
    Int16(i16),
    Int64(i64),
    UInt8(u8),
    UInt16(u16),
    UInt32(u32),
    UInt64(u64),
    Float(f64),
    Float32(f32),
}

impl Immediate {
    pub const fn to_value(self) -> Value {
        match self {
            Self::Unit => Value::Unit,
            Self::Bool(v) => Value::Bool(v),
            Self::Int(v) => Value::Int(v),
            Self::Int8(v) => Value::Int8(v),
            Self::Int16(v) => Value::Int16(v),
            Self::Int64(v) => Value::Int64(v),
            Self::UInt8(v) => Value::UInt8(v),
            Self::UInt16(v) => Value::UInt16(v),
            Self::UInt32(v) => Value::UInt32(v),
            Self::UInt64(v) => Value::UInt64(v),
            Self::Float(v) => Value::Float(v),
            Self::Float32(v) => Value::Float32(v),
        }
    }

    #[inline]
    pub fn to_flat_val(self, heap: &mut FlatHeap) -> FlatVal {
        match self {
            Self::Unit => FlatVal::UNIT,
            Self::Bool(v) => FlatVal::from_bool(v),
            Self::Int(v) => FlatVal::from_int(v),
            Self::Int8(v) => FlatVal::from_int8(v),
            Self::Int16(v) => FlatVal::from_int16(v),
            Self::Int64(v) => heap.from_int64(v),
            Self::UInt8(v) => FlatVal::from_uint8(v),
            Self::UInt16(v) => FlatVal::from_uint16(v),
            Self::UInt32(v) => FlatVal::from_uint32(v),
            Self::UInt64(v) => heap.from_uint64(v),
            Self::Float(v) => heap.from_float(v),
            Self::Float32(v) => FlatVal::from_float32(v),
        }
    }
}

/// Source operand for fused arithmetic, comparison, and in-place cell updates.
#[derive(Debug, Clone, Copy, PartialEq)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub enum ValueSource {
    Slot(usize),
    Cell(usize),
    Immediate(Immediate),
}

/// One constructor arm in [`super::opcode::Instr::SwitchTag`].
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub struct SwitchTagArm {
    pub tag: usize,
    pub arity: usize,
    pub dicts: usize,
    pub target_pc: usize,
}

/// Boxed payload for [`super::opcode::Instr::SwitchTag`], keeping
/// `size_of::<Instr>()` compact.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub struct SwitchTagOp {
    pub object: usize,
    pub arms: Vec<SwitchTagArm>,
    pub default_pc: usize,
}

/// Boxed payload for [`super::opcode::Instr::CallDirect`] /
/// [`super::opcode::Instr::TailCallDirect`], keeping `size_of::<Instr>()` compact.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub struct DirectCallOp {
    pub dsts: Vec<usize>,
    pub code: usize,
    pub args: Vec<usize>,
    pub guard_globals: Vec<(usize, usize)>,
    pub hit_pc: usize,
}

/// Boxed payload for [`super::opcode::Instr::ClosureSpec`], keeping
/// `size_of::<Instr>()` compact.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub struct ClosureSpecOp {
    pub dst: usize,
    pub base_code: usize,
    pub spec_code: usize,
    pub captures: Vec<usize>,
    pub guard_globals: Vec<(usize, usize)>,
    pub kept_captures: Vec<usize>,
    pub hoisted: Vec<(usize, usize)>,
    pub hit_pc: usize,
}

/// Boxed payload for [`super::opcode::Instr::TryCall`], keeping
/// `size_of::<Instr>()` compact.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub struct TryCallOp {
    pub dst: usize,
    pub body_code: usize,
    pub callee_code: usize,
    pub callee_captures: Option<usize>,
    pub guard_globals: Vec<(usize, usize)>,
    pub args: Vec<usize>,
    pub sel_code: usize,
    pub sel_captures: Vec<usize>,
    pub hit_pc: usize,
}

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
    pub defunc_closures: bool,
    pub adt_fuse: bool,
    pub list_get_fuse: bool,
    pub seq_next_fuse: bool,
    pub dict_spec: bool,
    pub match_unpack: bool,
    pub hamt_get_fuse: bool,
    pub switch_tag: bool,
    pub tagged_sum_returns: bool,
    pub shared_tail_resume: bool,
    /// Infers bounded per-frame scratch arenas for non-escaping allocations (`#2564`).
    pub auto_arenas: bool,
    /// Lets code a debugger has no names for become a part of its caller, as a
    /// named helper does.
    pub nameless_helpers: bool,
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
            defunc_closures: true,
            adt_fuse: true,
            list_get_fuse: true,
            seq_next_fuse: true,
            dict_spec: true,
            match_unpack: true,
            hamt_get_fuse: true,
            switch_tag: true,
            tagged_sum_returns: true,
            shared_tail_resume: true,
            auto_arenas: true,
            nameless_helpers: true,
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
            defunc_closures: false,
            adt_fuse: false,
            list_get_fuse: false,
            seq_next_fuse: false,
            dict_spec: false,
            match_unpack: false,
            hamt_get_fuse: false,
            switch_tag: false,
            tagged_sum_returns: false,
            shared_tail_resume: false,
            auto_arenas: false,
            nameless_helpers: false,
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
    pub hamt_get_branch: usize,
    pub switch_tag: usize,
}
