//! Runtime scalar IR types, installation capture folding, and stack-register
//! evaluation for straight-line/acyclic scalar integer `OpClass::Tail` handlers.

use flick_core::numeric::{Arith, int_arith};
#[cfg(feature = "vm-plugins")]
use serde::{Deserialize, Serialize};

use flick_vm_core::Value;

/// Maximum stack-allocated `i32` slots per folded scalar handler arm.
pub const MAX_SCALAR_SLOTS: usize = 24;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub enum IntCmpOp {
    Eq,
    NotEq,
    Lt,
    Le,
    Gt,
    Ge,
}

impl IntCmpOp {
    pub const fn eval(self, a: i32, b: i32) -> bool {
        match self {
            Self::Eq => a == b,
            Self::NotEq => a != b,
            Self::Lt => a < b,
            Self::Le => a <= b,
            Self::Gt => a > b,
            Self::Ge => a >= b,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub enum ScalarSrc {
    Reg(u8),
    Const(i32),
}

impl ScalarSrc {
    const fn read(self, regs: &[i32; MAX_SCALAR_SLOTS]) -> i32 {
        match self {
            Self::Reg(r) => regs[r as usize],
            Self::Const(v) => v,
        }
    }
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub enum UnfoldedScalarOp {
    Const {
        dst: u8,
        val: i32,
    },
    LoadCapture {
        dst: u8,
        cap_idx: usize,
    },
    Copy {
        dst: u8,
        src: u8,
    },
    IntArith {
        dst: u8,
        op: Arith,
        left: ScalarSrc,
        right: ScalarSrc,
    },
    IntCmp {
        dst: u8,
        op: IntCmpOp,
        left: ScalarSrc,
        right: ScalarSrc,
    },
    IntNeg {
        dst: u8,
        src: u8,
    },
    IntUnsafeDivRem {
        dst: u8,
        is_rem: bool,
        left: u8,
        right: u8,
    },
    BoolBin {
        dst: u8,
        is_and: bool,
        left: u8,
        right: u8,
    },
    BoolNot {
        dst: u8,
        src: u8,
    },
    Jump {
        target: u8,
    },
    Branch {
        cond: u8,
        then_pc: u8,
        else_pc: u8,
    },
    CmpBranch {
        op: IntCmpOp,
        left: ScalarSrc,
        right: ScalarSrc,
        then_pc: u8,
        else_pc: u8,
    },
    RetInt {
        src: u8,
    },
    Bail,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub struct ScalarTailTemplate {
    pub arg_reg: u8,
    pub used_captures: Vec<usize>,
    pub guard_globals: Vec<(usize, usize)>,
    pub ops: Vec<UnfoldedScalarOp>,
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub enum FoldedScalarOp {
    Const {
        dst: u8,
        val: i32,
    },
    Copy {
        dst: u8,
        src: u8,
    },
    IntArith {
        dst: u8,
        op: Arith,
        left: ScalarSrc,
        right: ScalarSrc,
    },
    IntCmp {
        dst: u8,
        op: IntCmpOp,
        left: ScalarSrc,
        right: ScalarSrc,
    },
    IntNeg {
        dst: u8,
        src: u8,
    },
    IntUnsafeDivRem {
        dst: u8,
        is_rem: bool,
        left: u8,
        right: u8,
    },
    BoolBin {
        dst: u8,
        is_and: bool,
        left: u8,
        right: u8,
    },
    BoolNot {
        dst: u8,
        src: u8,
    },
    Jump {
        target: u8,
    },
    Branch {
        cond: u8,
        then_pc: u8,
        else_pc: u8,
    },
    CmpBranch {
        op: IntCmpOp,
        left: ScalarSrc,
        right: ScalarSrc,
        then_pc: u8,
        else_pc: u8,
    },
    RetInt {
        src: u8,
    },
    Bail,
}

#[derive(Debug, Clone)]
pub struct FoldedScalarArm {
    arg_reg: u8,
    pub guard_globals: Vec<(usize, usize)>,
    pub ops: Vec<FoldedScalarOp>,
}

impl ScalarTailTemplate {
    /// Folds immutable `Int` captures from an installed closure into immediate
    /// constants at `Handle` installation time.
    pub fn fold_captures(&self, captures: &[Value]) -> Option<FoldedScalarArm> {
        for &cap_idx in &self.used_captures {
            if !matches!(captures.get(cap_idx), Some(Value::Int(_))) {
                return None;
            }
        }
        let ops = self
            .ops
            .iter()
            .map(|op| match *op {
                UnfoldedScalarOp::Const { dst, val } => FoldedScalarOp::Const { dst, val },
                UnfoldedScalarOp::LoadCapture { dst, cap_idx } => {
                    let Value::Int(val) = captures[cap_idx] else {
                        unreachable!("verified Int capture");
                    };
                    FoldedScalarOp::Const { dst, val }
                }
                UnfoldedScalarOp::Copy { dst, src } => FoldedScalarOp::Copy { dst, src },
                UnfoldedScalarOp::IntArith {
                    dst,
                    op,
                    left,
                    right,
                } => FoldedScalarOp::IntArith {
                    dst,
                    op,
                    left,
                    right,
                },
                UnfoldedScalarOp::IntCmp {
                    dst,
                    op,
                    left,
                    right,
                } => FoldedScalarOp::IntCmp {
                    dst,
                    op,
                    left,
                    right,
                },
                UnfoldedScalarOp::IntNeg { dst, src } => FoldedScalarOp::IntNeg { dst, src },
                UnfoldedScalarOp::IntUnsafeDivRem {
                    dst,
                    is_rem,
                    left,
                    right,
                } => FoldedScalarOp::IntUnsafeDivRem {
                    dst,
                    is_rem,
                    left,
                    right,
                },
                UnfoldedScalarOp::BoolBin {
                    dst,
                    is_and,
                    left,
                    right,
                } => FoldedScalarOp::BoolBin {
                    dst,
                    is_and,
                    left,
                    right,
                },
                UnfoldedScalarOp::BoolNot { dst, src } => FoldedScalarOp::BoolNot { dst, src },
                UnfoldedScalarOp::Jump { target } => FoldedScalarOp::Jump { target },
                UnfoldedScalarOp::Branch {
                    cond,
                    then_pc,
                    else_pc,
                } => FoldedScalarOp::Branch {
                    cond,
                    then_pc,
                    else_pc,
                },
                UnfoldedScalarOp::CmpBranch {
                    op,
                    left,
                    right,
                    then_pc,
                    else_pc,
                } => FoldedScalarOp::CmpBranch {
                    op,
                    left,
                    right,
                    then_pc,
                    else_pc,
                },
                UnfoldedScalarOp::RetInt { src } => FoldedScalarOp::RetInt { src },
                UnfoldedScalarOp::Bail => FoldedScalarOp::Bail,
            })
            .collect();
        Some(FoldedScalarArm {
            arg_reg: self.arg_reg,
            guard_globals: self.guard_globals.clone(),
            ops,
        })
    }
}

impl FoldedScalarArm {
    /// Executes the capture-folded scalar arm entirely on stack `i32` registers,
    /// returning `None` if an unsafe division by zero must raise a language defect.
    pub fn eval(&self, arg: i32) -> Option<(i32, usize)> {
        let mut regs = [0i32; MAX_SCALAR_SLOTS];
        regs[self.arg_reg as usize] = arg;
        eval_folded_ops(&self.ops, &mut regs)
    }
}

#[allow(clippy::too_many_lines)]
pub fn eval_folded_ops(
    ops: &[FoldedScalarOp],
    regs: &mut [i32; MAX_SCALAR_SLOTS],
) -> Option<(i32, usize)> {
    let mut pc = 0usize;
    let mut steps = 0usize;
    while let Some(op) = ops.get(pc) {
        steps += 1;
        match *op {
            FoldedScalarOp::Const { dst, val } => {
                regs[dst as usize] = val;
                pc += 1;
            }
            FoldedScalarOp::Copy { dst, src } => {
                regs[dst as usize] = regs[src as usize];
                pc += 1;
            }
            FoldedScalarOp::IntArith {
                dst,
                op: arith,
                left,
                right,
            } => {
                regs[dst as usize] = int_arith(arith, left.read(regs), right.read(regs));
                pc += 1;
            }
            FoldedScalarOp::IntCmp {
                dst,
                op: cmp,
                left,
                right,
            } => {
                regs[dst as usize] = i32::from(cmp.eval(left.read(regs), right.read(regs)));
                pc += 1;
            }
            FoldedScalarOp::IntNeg { dst, src } => {
                regs[dst as usize] = regs[src as usize].wrapping_neg();
                pc += 1;
            }
            FoldedScalarOp::IntUnsafeDivRem {
                dst,
                is_rem,
                left,
                right,
            } => {
                let b = regs[right as usize];
                if b == 0 {
                    return None;
                }
                let a = regs[left as usize];
                regs[dst as usize] = if is_rem {
                    a.wrapping_rem(b)
                } else {
                    a.wrapping_div(b)
                };
                pc += 1;
            }
            FoldedScalarOp::BoolBin {
                dst,
                is_and,
                left,
                right,
            } => {
                let a = regs[left as usize] != 0;
                let b = regs[right as usize] != 0;
                regs[dst as usize] = i32::from(if is_and { a && b } else { a || b });
                pc += 1;
            }
            FoldedScalarOp::BoolNot { dst, src } => {
                regs[dst as usize] = i32::from(regs[src as usize] == 0);
                pc += 1;
            }
            FoldedScalarOp::Jump { target } => {
                pc = target as usize;
            }
            FoldedScalarOp::Branch {
                cond,
                then_pc,
                else_pc,
            } => {
                pc = if regs[cond as usize] != 0 {
                    then_pc as usize
                } else {
                    else_pc as usize
                };
            }
            FoldedScalarOp::CmpBranch {
                op: cmp,
                left,
                right,
                then_pc,
                else_pc,
            } => {
                pc = if cmp.eval(left.read(regs), right.read(regs)) {
                    then_pc as usize
                } else {
                    else_pc as usize
                };
            }
            FoldedScalarOp::RetInt { src } => return Some((regs[src as usize], steps)),
            FoldedScalarOp::Bail => return None,
        }
    }
    None
}
