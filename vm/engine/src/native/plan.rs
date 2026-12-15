//! Target-independent integer loop recognizer and period-unrolling analysis for native code.
//!
//! Recognizes single-branch pure 32-bit integer `while` loops over `VarHandle`
//! (`let mut`) and `CellHandle` (`Ref`) cells from Engine bytecode (both fused
//! and unfused forms), preserving exact evaluation order and wrapping/guarded
//! `i32` arithmetic from `docs/backends/numeric-policy.md`.

use flick_core::ir::BinOp;
use flick_core::numeric::{Arith, Num};

use crate::opcode::{BitOp, CompiledFunction, Immediate, Instr, ValueSource};

use super::MAX_INPUTS;
use super::ref_globals::RefGlobals;

/// Maximum instruction count of a loop helper eligible for native compilation.
pub(super) const MAX_INSTRUCTIONS: usize = 256;

/// Upper bound on expression tree nodes to prevent exponential expansion on `Dup`.
const MAX_EXPR_NODES: usize = 256;

/// Kind of mutable cell backing a loop cell parameter.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CellKind {
    /// Lexical mutable variable (`Operation::VarMake` -> `Value::Var(VarHandle)`).
    Var,
    /// First-class mutable reference cell (`Intrinsic::RefMake` -> `Value::Cell(CellHandle)`).
    Ref,
}

/// Classification of one loop helper parameter.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum LoopInput {
    /// Parameter is only dropped and never read or written.
    Ignored,
    /// Parameter is read as an immediate `Int` (`i32`).
    Int,
    /// Parameter is a mutable `Var` or `Ref` cell holding an `Int` (`i32`).
    Cell { kind: CellKind, written: bool },
}

/// Structured plan for an eligible 32-bit integer loop.
#[derive(Debug, Clone)]
pub(crate) struct IntLoopPlan {
    pub(crate) exit: usize,
    pub(crate) inputs: Vec<LoopInput>,
    pub(crate) condition: Condition,
    pub(crate) steps: Vec<BodyStep>,
    pub(crate) iter_cost: u64,
}

/// Ordered control-flow and cell-update step inside a loop body.
#[derive(Debug, Clone)]
pub(crate) enum BodyStep {
    Update(Update),
    If {
        condition: Condition,
        then_steps: Vec<BodyStep>,
        else_steps: Vec<BodyStep>,
    },
}

/// One ordered cell update executed inside the loop body.
#[derive(Debug, Clone)]
pub(crate) struct Update {
    pub(crate) cell: usize,
    pub(crate) value: Expr,
}

/// Loop continuation predicate evaluated before each iteration.
#[derive(Debug, Clone)]
pub(crate) struct Condition {
    pub(crate) op: Comparison,
    pub(crate) left: Expr,
    pub(crate) right: Expr,
}

impl Condition {
    #[must_use]
    pub(super) fn inverted(&self) -> Self {
        Self {
            op: self.op.negated(),
            left: self.left.clone(),
            right: self.right.clone(),
        }
    }

    /// Estimates the simple bound distance for `i < limit` / `i > limit` loops
    /// so lazy browser backends skip Wasm instantiation on tiny loops.
    #[must_use]
    pub(crate) fn estimated_bound_span(&self, values: &[i32; MAX_INPUTS]) -> Option<u32> {
        super::plan_branch::estimate_bound_span(self, values)
    }
}

/// Supported signed 32-bit integer comparisons.
pub(crate) use super::period::Comparison;

/// Pure 32-bit integer expression tree evaluated against current loop inputs/cells.
#[derive(Debug, Clone)]
pub(crate) enum Expr {
    Constant(i32),
    Input(usize),
    Binary(Arith, Box<(Self, Self)>),
    BitBinary(BitOp, Box<(Self, Self)>),
    Neg(Box<Self>),
    BitNot(Box<Self>),
    Select {
        condition: Box<Condition>,
        then_val: Box<Self>,
        else_val: Box<Self>,
    },
}

impl IntLoopPlan {
    /// Attempts to recognize `function` as an eligible pure `i32` loop body.
    pub(crate) fn analyze(function: &CompiledFunction, ref_globals: &RefGlobals) -> Option<Self> {
        super::plan_branch::analyze_plan(function, ref_globals)
    }
}

#[derive(Clone)]
pub(super) struct BoolCondition {
    pub(super) cond: Condition,
    pub(super) read_epoch: Option<usize>,
}

#[derive(Clone)]
pub(super) enum Value {
    Unit,
    Bool(bool),
    Param(usize),
    Int(IntValue),
    Condition(BoolCondition),
    RefGetFn,
    RefSetFn,
    RefSetPartial(usize),
}

#[derive(Clone)]
pub(super) struct IntValue {
    pub(super) expr: Expr,
    // Any cell write invalidates deferred reads because distinct cells are checked dynamically.
    pub(super) read_epoch: Option<usize>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Phase {
    Condition,
    Body,
}

#[derive(Clone)]
pub(super) struct Builder<'a> {
    pub(super) ref_globals: &'a RefGlobals,
    pub(super) slots: Vec<Option<Value>>,
    pub(super) inputs: Vec<LoopInput>,
    pub(super) updates: Vec<Update>,
    pub(super) write_epoch: usize,
    pub(super) total_nodes: usize,
}

impl<'a> Builder<'a> {
    pub(super) fn new(function: &CompiledFunction, ref_globals: &'a RefGlobals) -> Option<Self> {
        let mut slots = vec![None; function.slots];
        for (index, &slot) in function.params.iter().enumerate() {
            write_slot(&mut slots, slot, Value::Param(index))?;
        }
        Some(Self {
            ref_globals,
            slots,
            inputs: vec![LoopInput::Ignored; function.params.len()],
            updates: Vec::new(),
            write_epoch: 0,
            total_nodes: 0,
        })
    }

    pub(super) fn push_update(&mut self, update: Update) {
        self.updates.push(update);
        self.write_epoch += 1;
    }

    pub(super) fn account_nodes(&mut self, expr: &Expr) -> Option<()> {
        self.total_nodes = self.total_nodes.checked_add(expr.node_count())?;
        (self.total_nodes <= MAX_EXPR_NODES).then_some(())
    }

    pub(super) fn take(&mut self, slot: usize) -> Option<Value> {
        self.slots.get_mut(slot)?.take()
    }

    pub(super) fn take_valid_condition(&mut self, slot: usize) -> Option<BoolCondition> {
        match self.take(slot)? {
            Value::Condition(bc)
                if bc.read_epoch.is_none() || bc.read_epoch == Some(self.write_epoch) =>
            {
                Some(bc)
            }
            Value::Bool(b) => Some(BoolCondition {
                cond: bool_to_condition(b),
                read_epoch: None,
            }),
            _ => None,
        }
    }

    pub(super) fn build_compare(
        &mut self,
        op: BinOp,
        left: ValueSource,
        right: ValueSource,
    ) -> Option<BoolCondition> {
        let cmp = Comparison::from_binop(op)?;
        let left_val = self.source_int(left)?;
        let right_val = self.source_int(right)?;
        Some(BoolCondition {
            cond: Condition {
                op: cmp,
                left: left_val.expr,
                right: right_val.expr,
            },
            read_epoch: left_val.read_epoch.or(right_val.read_epoch),
        })
    }

    fn mark_cell(&mut self, index: usize, kind: CellKind, write: bool) -> Option<usize> {
        let input = self.inputs.get_mut(index)?;
        match input {
            LoopInput::Ignored => {
                *input = LoopInput::Cell {
                    kind,
                    written: write,
                };
            }
            LoopInput::Cell {
                kind: existing,
                written,
            } if *existing == kind => {
                *written |= write;
            }
            LoopInput::Cell { .. } | LoopInput::Int => return None,
        }
        Some(index)
    }

    fn peek_cell(&mut self, slot: usize, kind: CellKind, write: bool) -> Option<usize> {
        let Value::Param(index) = self.slots.get(slot)?.as_ref()? else {
            return None;
        };
        let index = *index;
        self.mark_cell(index, kind, write)
    }

    fn take_cell(&mut self, slot: usize, kind: CellKind, write: bool) -> Option<usize> {
        let Value::Param(index) = self.take(slot)? else {
            return None;
        };
        self.mark_cell(index, kind, write)
    }

    pub(super) fn take_int(&mut self, slot: usize) -> Option<IntValue> {
        match self.take(slot)? {
            Value::Param(index) => {
                let input = self.inputs.get_mut(index)?;
                match input {
                    LoopInput::Ignored => *input = LoopInput::Int,
                    LoopInput::Int => {}
                    LoopInput::Cell { .. } => return None,
                }
                Some(IntValue {
                    expr: Expr::Input(index),
                    read_epoch: None,
                })
            }
            Value::Int(value)
                if value.read_epoch.is_none() || value.read_epoch == Some(self.write_epoch) =>
            {
                Some(value)
            }
            _ => None,
        }
    }

    pub(super) fn source_int(&mut self, source: ValueSource) -> Option<IntValue> {
        match source {
            ValueSource::Slot(slot) => self.take_int(slot),
            ValueSource::Cell(slot) => {
                let index = self.peek_cell(slot, CellKind::Var, false)?;
                Some(IntValue {
                    expr: Expr::Input(index),
                    read_epoch: Some(self.write_epoch),
                })
            }
            ValueSource::Immediate(Immediate::Int(value)) => Some(IntValue {
                expr: Expr::Constant(value),
                read_epoch: None,
            }),
            ValueSource::Immediate(_) => None,
        }
    }

    fn finish_int(&mut self, expr: Expr, read_epoch: Option<usize>) -> Option<Value> {
        self.account_nodes(&expr)?;
        Some(Value::Int(IntValue { expr, read_epoch }))
    }

    fn step_bitop(
        &mut self,
        op: BitOp,
        left: ValueSource,
        right: Option<ValueSource>,
    ) -> Option<Value> {
        let left_val = self.source_int(left)?;
        match right {
            None if op == BitOp::BitNot => {
                self.finish_int(Expr::BitNot(Box::new(left_val.expr)), left_val.read_epoch)
            }
            Some(right) if !op.is_unary() => {
                let right_val = self.source_int(right)?;
                self.finish_int(
                    Expr::BitBinary(op, Box::new((left_val.expr, right_val.expr))),
                    left_val.read_epoch.or(right_val.read_epoch),
                )
            }
            _ => None,
        }
    }

    fn step_binary(
        &mut self,
        op: BinOp,
        left: ValueSource,
        right: ValueSource,
        phase: Phase,
    ) -> Option<Value> {
        if let BinOp::Arith(arith, Num::Int) = op
            && arith != Arith::Pow
        {
            let left_val = self.source_int(left)?;
            let right_val = self.source_int(right)?;
            return self.finish_int(
                Expr::Binary(arith, Box::new((left_val.expr, right_val.expr))),
                left_val.read_epoch.or(right_val.read_epoch),
            );
        }
        if let Some(cmp) = Comparison::from_binop(op) {
            let left_val = self.source_int(left)?;
            let right_val = self.source_int(right)?;
            return Some(Value::Condition(BoolCondition {
                cond: Condition {
                    op: cmp,
                    left: left_val.expr,
                    right: right_val.expr,
                },
                read_epoch: left_val.read_epoch.or(right_val.read_epoch),
            }));
        }
        let _ = phase;
        None
    }

    fn read_cell_val(&self, index: usize) -> Value {
        Value::Int(IntValue {
            expr: Expr::Input(index),
            read_epoch: Some(self.write_epoch),
        })
    }

    fn step_apply(&mut self, function: usize, argument: usize, phase: Phase) -> Option<Value> {
        match self.take(function)? {
            Value::RefGetFn => {
                let index = self.take_cell(argument, CellKind::Ref, false)?;
                Some(self.read_cell_val(index))
            }
            Value::RefSetFn if phase == Phase::Body => {
                let index = self.take_cell(argument, CellKind::Ref, true)?;
                Some(Value::RefSetPartial(index))
            }
            Value::RefSetPartial(index) if phase == Phase::Body => {
                let value = self.take_int(argument)?.expr;
                self.push_update(Update { cell: index, value });
                Some(Value::Unit)
            }
            _ => None,
        }
    }

    fn step_cell_or_global(&mut self, instruction: &Instr, phase: Phase) -> Option<()> {
        let (dst, val) = match *instruction {
            Instr::VarGet { dst, var } => {
                let cell = self.take_cell(var, CellKind::Var, false)?;
                (dst, self.read_cell_val(cell))
            }
            Instr::ReadCell { dst, var } => {
                let cell = self.peek_cell(var, CellKind::Var, false)?;
                (dst, self.read_cell_val(cell))
            }
            Instr::VarSet { dst, var, value } if phase == Phase::Body => {
                let cell = self.take_cell(var, CellKind::Var, true)?;
                let value = self.take_int(value)?.expr;
                self.push_update(Update { cell, value });
                (dst, Value::Unit)
            }
            Instr::WriteCell { var, value } if phase == Phase::Body => {
                let cell = self.take_cell(var, CellKind::Var, true)?;
                let value = self.take_int(value)?.expr;
                self.push_update(Update { cell, value });
                return Some(());
            }
            Instr::UpdateCell {
                var,
                op: BinOp::Arith(arith, Num::Int),
                right,
            } if phase == Phase::Body && arith != Arith::Pow => {
                let left_cell = self.peek_cell(var, CellKind::Var, true)?;
                let right_val = self.source_int(right)?;
                let cell = self.take_cell(var, CellKind::Var, true)?;
                if left_cell != cell {
                    return None;
                }
                let expr = Expr::Binary(arith, Box::new((Expr::Input(cell), right_val.expr)));
                self.account_nodes(&expr)?;
                self.push_update(Update { cell, value: expr });
                return Some(());
            }
            Instr::RefGet { dst, cell } => {
                let index = self.take_cell(cell, CellKind::Ref, false)?;
                (dst, self.read_cell_val(index))
            }
            Instr::RefSet { dst, cell, value } if phase == Phase::Body => {
                let index = self.take_cell(cell, CellKind::Ref, true)?;
                let value = self.take_int(value)?.expr;
                self.push_update(Update { cell: index, value });
                (dst, Value::Unit)
            }
            Instr::Global { dst, global } if self.ref_globals.is_ref_get(global) => {
                (dst, Value::RefGetFn)
            }
            Instr::Global { dst, global } if self.ref_globals.is_ref_set(global) => {
                (dst, Value::RefSetFn)
            }
            Instr::Apply {
                dst,
                function,
                argument,
            }
            | Instr::TailApply {
                dst,
                function,
                argument,
            } => (dst, self.step_apply(function, argument, phase)?),
            _ => return None,
        };
        write_slot(&mut self.slots, dst, val)
    }

    pub(super) fn step(&mut self, instruction: &Instr, phase: Phase) -> Option<()> {
        let (dst, value) = match *instruction {
            Instr::Literal {
                dst,
                value: Immediate::Unit,
            } => (dst, Value::Unit),
            Instr::Literal {
                dst,
                value: Immediate::Bool(value),
            } => (dst, Value::Bool(value)),
            Instr::Literal {
                dst,
                value: Immediate::Int(value),
            } => (
                dst,
                Value::Int(IntValue {
                    expr: Expr::Constant(value),
                    read_epoch: None,
                }),
            ),
            Instr::Move { dst, src } => (dst, self.take(src)?),
            Instr::Not { dst, src } => {
                let bc = self.take_valid_condition(src)?;
                (
                    dst,
                    Value::Condition(BoolCondition {
                        cond: bc.cond.inverted(),
                        read_epoch: bc.read_epoch,
                    }),
                )
            }
            Instr::Dup { src, dst } => match self.slots.get(src)?.as_ref()? {
                Value::Unit => (dst, Value::Unit),
                Value::Bool(b) => (dst, Value::Bool(*b)),
                Value::Param(param) => (dst, Value::Param(*param)),
                Value::Int(val)
                    if val.read_epoch.is_none() || val.read_epoch == Some(self.write_epoch) =>
                {
                    let cloned = val.clone();
                    self.account_nodes(&cloned.expr)?;
                    (dst, Value::Int(cloned))
                }
                Value::Condition(bc)
                    if bc.read_epoch.is_none() || bc.read_epoch == Some(self.write_epoch) =>
                {
                    let cloned = bc.clone();
                    self.account_nodes(&cloned.cond.left)?;
                    self.account_nodes(&cloned.cond.right)?;
                    (dst, Value::Condition(cloned))
                }
                _ => return None,
            },
            Instr::Drop { src } => {
                self.take(src)?;
                return Some(());
            }
            Instr::Neg {
                dst,
                num: Num::Int,
                src,
            } => {
                let value = self.take_int(src)?;
                let expr = Expr::Neg(Box::new(value.expr));
                self.account_nodes(&expr)?;
                (
                    dst,
                    Value::Int(IntValue {
                        expr,
                        read_epoch: value.read_epoch,
                    }),
                )
            }
            Instr::Binary {
                dst,
                op,
                left,
                right,
            } => (
                dst,
                self.step_binary(op, ValueSource::Slot(left), ValueSource::Slot(right), phase)?,
            ),
            Instr::Compute {
                dst,
                op,
                left,
                right,
            } => (dst, self.step_binary(op, left, right, phase)?),
            Instr::IntBit {
                dst,
                op,
                left,
                right,
            } if !op.is_int64() => (dst, self.step_bitop(op, left, right)?),
            _ => return self.step_cell_or_global(instruction, phase),
        };
        write_slot(&mut self.slots, dst, value)
    }
}

pub(super) fn bool_to_condition(value: bool) -> Condition {
    Condition {
        op: if value {
            Comparison::Eq
        } else {
            Comparison::Ne
        },
        left: Expr::Constant(0),
        right: Expr::Constant(0),
    }
}

pub(super) fn write_slot(slots: &mut [Option<Value>], slot: usize, value: Value) -> Option<()> {
    let current = slots.get_mut(slot)?;
    if current.is_some() {
        return None;
    }
    *current = Some(value);
    Some(())
}
