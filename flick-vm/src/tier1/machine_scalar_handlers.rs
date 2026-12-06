//! Runtime scalar IR types, installation capture folding, and register-level
//! execution for straight-line/acyclic scalar integer `OpClass::Tail` handlers
//! (`#981` Commit 5).

use flick_core::ir::memory::MemorySpan;
use flick_core::numeric::{Arith, int_arith};
use flick_core::types::OpClass;
#[cfg(feature = "vm-plugins")]
use serde::{Deserialize, Serialize};

use crate::tier0::{Data, Error, Value};

use super::machine::{GlobalState, GuardMode, Machine, RegVal};
use super::machine_handlers::PerformLookup;

pub(crate) const MAX_SCALAR_SLOTS: usize = 24;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub(crate) enum IntCmpOp {
    Eq,
    NotEq,
    Lt,
    Le,
    Gt,
    Ge,
}

impl IntCmpOp {
    pub(crate) const fn eval(self, a: i32, b: i32) -> bool {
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
pub(crate) enum ScalarSrc {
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
pub(crate) enum UnfoldedScalarOp {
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
}

#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub(crate) struct ScalarTailTemplate {
    pub(crate) arg_reg: u8,
    pub(crate) used_captures: Vec<usize>,
    pub(crate) guard_globals: Vec<(usize, usize)>,
    pub(crate) ops: Vec<UnfoldedScalarOp>,
}

#[derive(Debug, Clone)]
pub(crate) enum FoldedScalarOp {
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
}

#[derive(Debug, Clone)]
pub(crate) struct FoldedScalarArm {
    arg_reg: u8,
    pub(crate) guard_globals: Vec<(usize, usize)>,
    ops: Vec<FoldedScalarOp>,
}

impl ScalarTailTemplate {
    /// Folds immutable `Int` captures from an installed closure into immediate
    /// constants at `Handle` installation time.
    pub(crate) fn fold_captures(&self, captures: &[Value]) -> Option<FoldedScalarArm> {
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
    #[allow(clippy::too_many_lines)]
    pub(crate) fn eval(&self, arg: i32) -> Option<(i32, usize)> {
        let mut regs = [0i32; MAX_SCALAR_SLOTS];
        regs[self.arg_reg as usize] = arg;
        let mut pc = 0usize;
        let mut steps = 0usize;
        while let Some(op) = self.ops.get(pc) {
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
                    regs[dst as usize] = int_arith(arith, left.read(&regs), right.read(&regs));
                    pc += 1;
                }
                FoldedScalarOp::IntCmp {
                    dst,
                    op: cmp,
                    left,
                    right,
                } => {
                    regs[dst as usize] = i32::from(cmp.eval(left.read(&regs), right.read(&regs)));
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
                    pc = if cmp.eval(left.read(&regs), right.read(&regs)) {
                        then_pc as usize
                    } else {
                        else_pc as usize
                    };
                }
                FoldedScalarOp::RetInt { src } => return Some((regs[src as usize], steps)),
            }
        }
        None
    }
}

impl Machine<'_, '_> {
    pub(super) fn fold_installed_scalar_arm(
        &self,
        class: OpClass,
        dicts: usize,
        arity: usize,
        func: &RegVal,
    ) -> Option<FoldedScalarArm> {
        if class != OpClass::Tail || dicts != 0 || arity != 1 || self.image.scalar_arms.is_empty() {
            return None;
        }
        match func {
            RegVal::StaticClosure(code) => self.image.scalar_arms.get(code)?.fold_captures(&[]),
            RegVal::Value(Value::Object(tok)) => {
                let obj = self.heap.object(tok.id).ok()?;
                let Data::Closure {
                    execution,
                    code,
                    captures,
                } = &obj.data
                else {
                    return None;
                };
                if *execution != self.execution {
                    return None;
                }
                let fn_idx = *self.image.code_indices.get(code)?;
                self.image.scalar_arms.get(&fn_idx)?.fold_captures(captures)
            }
            RegVal::Value(_) => None,
        }
    }

    pub(super) fn exec_perform_scalar(
        &mut self,
        dst: usize,
        op_id: usize,
        arg: usize,
        perform_span: Option<MemorySpan>,
    ) -> Result<(), Error> {
        if self.guard_mode == GuardMode::ForceFail || self.debug.is_some() {
            self.record_guard_fallback();
            return self.exec_perform(dst, op_id, &[], &[arg], perform_span);
        }
        let Ok(RegVal::Value(Value::Int(arg_int))) = self.peek_reg(arg) else {
            self.record_guard_fallback();
            return self.exec_perform(dst, op_id, &[], &[arg], perform_span);
        };
        let arg_int = *arg_int;

        let PerformLookup::Handler(hit) = self.lookup_perform(op_id)? else {
            self.record_guard_fallback();
            return self.exec_perform(dst, op_id, &[], &[arg], perform_span);
        };

        let eval_res = {
            let handler = &self.activations[&hit.activation_id];
            let op = &handler.operations[hit.op_index];
            op.scalar_arm.as_ref().and_then(|arm| {
                let globals_ok = arm.guard_globals.iter().all(|&(g_idx, init_code)| {
                    self.image.globals.get(g_idx) == Some(&init_code)
                        && !matches!(self.globals.get(g_idx), Some(GlobalState::Initializing))
                });
                globals_ok.then(|| arm.eval(arg_int)).flatten()
            })
        };
        let Some((res_int, arm_steps)) = eval_res else {
            self.record_guard_fallback();
            return self.exec_perform(dst, op_id, &[], &[arg], perform_span);
        };

        let transfer_frames = self.frames.len() - hit.frame_index;
        let needed_fuel =
            u64::try_from(transfer_frames.saturating_add(arm_steps)).unwrap_or(u64::MAX);
        if self.sandbox.fuel_limited && self.fuel < needed_fuel {
            self.record_guard_fallback();
            return self.exec_perform(dst, op_id, &[], &[arg], perform_span);
        }
        self.transfer_fuel(transfer_frames)?;
        self.charge_fuel(arm_steps)?;

        let _ = self.take_reg(arg)?;
        self.store_reg(dst, RegVal::Value(Value::Int(res_int)))
    }
}
