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
