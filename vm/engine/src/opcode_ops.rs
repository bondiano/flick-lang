//! Boxed operand payloads of the larger [`Instr`] variants, which keep
//! `size_of::<Instr>()` compact.

#[cfg(feature = "vm-plugins")]
use serde::{Deserialize, Serialize};

#[cfg(doc)]
use super::opcode::Instr;

/// One constructor arm in [`Instr::SwitchTag`].
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub struct SwitchTagArm {
    pub tag: usize,
    pub arity: usize,
    pub dicts: usize,
    pub target_pc: usize,
}

/// Boxed payload for [`Instr::SwitchTag`], keeping `size_of::<Instr>()` compact.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub struct SwitchTagOp {
    pub object: usize,
    pub arms: Vec<SwitchTagArm>,
    pub default_pc: usize,
}

/// Boxed payload for [`Instr::DirectCall`] / [`Instr::TailCallDirect`],
/// keeping `size_of::<Instr>()` compact.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub struct DirectCallOp {
    pub dsts: Vec<usize>,
    pub code: usize,
    pub args: Vec<usize>,
    pub guard_globals: Vec<(usize, usize)>,
    pub hit_pc: usize,
}

/// Boxed payload for [`Instr::ClosureSpec`], keeping `size_of::<Instr>()` compact.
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

/// Boxed payload for [`Instr::TryCall`], keeping `size_of::<Instr>()` compact.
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
