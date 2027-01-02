//! Lowering of `AtomicRef` versioned snapshot publication (`#1288`) onto VM
//! `Ref` cells (`Intrinsic::RefMake`/`RefGet`/`RefModify`/`RefSame`).
//!
//! Representation:
//! - `AtomicRef a` is a `Ref (Int64, a)` holding `(version, value)`.
//! - `Snapshot a` is a 3-tuple `(cell, version, value)` where `cell` is the
//!   owning `Ref` (checked via `Intrinsic::RefSame` so tokens from distinct
//!   `AtomicRef`s never match, and `version` increments monotonically on every
//!   publication so `A -> B -> A` never aliases).

use flick_ir::{Arith, BinOp, Foreign, ForeignMode, Lit, Num};

use super::lazy_scope::has_standard_shape;
use super::{
    Code, Intrinsic, Local, Lower, LowerError, Operation, Span, SpannedFunction, ValueRep,
};

#[derive(Clone, Copy)]
enum AtomicRefOp {
    Make,
    Load,
    Value,
    Version,
    SamePublication,
    Store,
    Swap,
    CompareExchange,
}

impl Lower<'_> {
    pub(super) fn std_atomic_ref_foreign(
        &mut self,
        value: &Foreign,
        span: Span,
        block: &mut Code,
    ) -> Option<Result<Local, LowerError>> {
        if value.binding.from() != Some("flick:rt")
            || value.dicts != 0
            || !has_standard_shape(value)
        {
            return None;
        }
        let (op, arity) = match (
            value.binding.export_name().unwrap_or(""),
            value.mode,
            value.arity,
        ) {
            ("atomicRefMake", ForeignMode::Sync, 1) => (AtomicRefOp::Make, 1),
            ("atomicRefLoad", ForeignMode::Sync, 1) => (AtomicRefOp::Load, 1),
            ("atomicRefValue", ForeignMode::Pure, 1) => (AtomicRefOp::Value, 1),
            ("atomicRefVersion", ForeignMode::Pure, 1) => (AtomicRefOp::Version, 1),
            ("atomicRefSamePublication", ForeignMode::Pure, 2) => (AtomicRefOp::SamePublication, 2),
            ("atomicRefStore", ForeignMode::Sync, 2) => (AtomicRefOp::Store, 2),
            ("atomicRefSwap", ForeignMode::Sync, 2) => (AtomicRefOp::Swap, 2),
            ("atomicRefCompareExchange", ForeignMode::Sync, 3) => (AtomicRefOp::CompareExchange, 3),
            _ => return None,
        };
        Some(self.atomic_ref_curried(op, arity, vec![], block, span))
    }

    fn atomic_ref_curried(
        &mut self,
        op: AtomicRefOp,
        total: usize,
        collected: Vec<Local>,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        if collected.len() == total {
            return self.emit_atomic_ref_op(op, &collected, block, span);
        }
        let code = self.reserve(span)?;
        let mut function = Code::new(vec![0, 1]);
        let mut inside = Vec::with_capacity(collected.len() + 1);
        for field in 0..collected.len() {
            inside.push(function.emit(
                Operation::Project {
                    object: 0,
                    field,
                    rep: ValueRep::Cell,
                },
                span,
            )?);
        }
        inside.push(1);
        let result = self.atomic_ref_curried(op, total, inside, &mut function, span)?;
        self.finish(code, &function.finish(result))?;
        block.emit(
            Operation::Closure {
                code,
                captures: collected,
            },
            span,
        )
    }

    fn emit_atomic_ref_op(
        &mut self,
        op: AtomicRefOp,
        args: &[Local],
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        let rep = self.atomic_tuple_rep();
        match op {
            AtomicRefOp::Make => {
                let ver0 = block.emit(Operation::Literal(Lit::Int64(0)), span)?;
                let state = self.emit_atomic_tuple(vec![ver0, args[0]], block, span)?;
                block.emit(
                    Operation::Intrinsic {
                        kind: Intrinsic::RefMake,
                        args: vec![state],
                    },
                    span,
                )
            }
            AtomicRefOp::Load => {
                let state = block.emit(
                    Operation::Intrinsic {
                        kind: Intrinsic::RefGet,
                        args: vec![args[0]],
                    },
                    span,
                )?;
                let ver = block.emit(
                    Operation::Project {
                        object: state,
                        field: 0,
                        rep,
                    },
                    span,
                )?;
                let val = block.emit(
                    Operation::Project {
                        object: state,
                        field: 1,
                        rep,
                    },
                    span,
                )?;
                self.emit_atomic_tuple(vec![args[0], ver, val], block, span)
            }
            AtomicRefOp::Value => block.emit(
                Operation::Project {
                    object: args[0],
                    field: 2,
                    rep,
                },
                span,
            ),
            AtomicRefOp::Version => block.emit(
                Operation::Project {
                    object: args[0],
                    field: 1,
                    rep,
                },
                span,
            ),
            AtomicRefOp::SamePublication => self.emit_atomic_ref_same(args, block, span),
            AtomicRefOp::Store => self.emit_atomic_ref_store_or_swap(args, false, block, span),
            AtomicRefOp::Swap => self.emit_atomic_ref_store_or_swap(args, true, block, span),
            AtomicRefOp::CompareExchange => self.emit_atomic_ref_cas(args, block, span),
        }
    }

    fn emit_atomic_ref_same(
        &mut self,
        args: &[Local],
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        let rep = self.atomic_tuple_rep();
        let c1 = block.emit(
            Operation::Project {
                object: args[0],
                field: 0,
                rep,
            },
            span,
        )?;
        let c2 = block.emit(
            Operation::Project {
                object: args[1],
                field: 0,
                rep,
            },
            span,
        )?;
        let same_cell = block.emit(
            Operation::Intrinsic {
                kind: Intrinsic::RefSame,
                args: vec![c1, c2],
            },
            span,
        )?;
        let v1 = block.emit(
            Operation::Project {
                object: args[0],
                field: 1,
                rep,
            },
            span,
        )?;
        let v2 = block.emit(
            Operation::Project {
                object: args[1],
                field: 1,
                rep,
            },
            span,
        )?;
        let same_ver = block.emit(
            Operation::Binary {
                op: BinOp::Eq,
                left: v1,
                right: v2,
            },
            span,
        )?;
        let code = self.reserve(span)?;
        let mut cond_fn = Code::new(vec![0, 1]);
        let lhs = cond_fn.emit(
            Operation::Project {
                object: 0,
                field: 0,
                rep: ValueRep::Cell,
            },
            span,
        )?;
        let rhs = cond_fn.emit(
            Operation::Project {
                object: 0,
                field: 1,
                rep: ValueRep::Cell,
            },
            span,
        )?;
        let then_block = cond_fn.successor().finish(rhs).body;
        let mut else_code = cond_fn.successor();
        let f = else_code.emit(Operation::Literal(Lit::Bool(false)), span)?;
        let else_block = else_code.finish(f).body;
        let params = cond_fn.params.clone();
        let body = cond_fn.branch(lhs, then_block, else_block);
        self.finish(code, &SpannedFunction { params, body })?;
        let closure = block.emit(
            Operation::Closure {
                code,
                captures: vec![same_cell, same_ver],
            },
            span,
        )?;
        let unit = block.emit(Operation::Literal(Lit::Unit), span)?;
        block.emit(
            Operation::Apply {
                function: closure,
                argument: unit,
            },
            span,
        )
    }

    fn emit_atomic_ref_store_or_swap(
        &mut self,
        args: &[Local],
        return_previous: bool,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        // args: [next_val, cell]
        let rep = self.atomic_tuple_rep();
        let cb_code = self.reserve(span)?;
        let mut cb = Code::new(vec![0, 1]);
        let next_val = cb.emit(
            Operation::Project {
                object: 0,
                field: 0,
                rep: ValueRep::Cell,
            },
            span,
        )?;
        let cell = cb.emit(
            Operation::Project {
                object: 0,
                field: 1,
                rep: ValueRep::Cell,
            },
            span,
        )?;
        let cur_ver = cb.emit(
            Operation::Project {
                object: 1,
                field: 0,
                rep,
            },
            span,
        )?;
        let one = cb.emit(Operation::Literal(Lit::Int64(1)), span)?;
        let next_ver = cb.emit(
            Operation::Binary {
                op: BinOp::Arith(Arith::Add, Num::Int64),
                left: cur_ver,
                right: one,
            },
            span,
        )?;
        let next_state = self.emit_atomic_tuple(vec![next_ver, next_val], &mut cb, span)?;
        let out_snap = if return_previous {
            let cur_val = cb.emit(
                Operation::Project {
                    object: 1,
                    field: 1,
                    rep,
                },
                span,
            )?;
            self.emit_atomic_tuple(vec![cell, cur_ver, cur_val], &mut cb, span)?
        } else {
            self.emit_atomic_tuple(vec![cell, next_ver, next_val], &mut cb, span)?
        };
        let pair = self.emit_atomic_tuple(vec![out_snap, next_state], &mut cb, span)?;
        self.finish(cb_code, &cb.finish(pair))?;
        let closure = block.emit(
            Operation::Closure {
                code: cb_code,
                captures: vec![args[0], args[1]],
            },
            span,
        )?;
        block.emit(
            Operation::Intrinsic {
                kind: Intrinsic::RefModify,
                args: vec![args[1], closure],
            },
            span,
        )
    }

    fn emit_atomic_ref_cas(
        &mut self,
        args: &[Local],
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        // args: [expected_snap, desired_val, cell]
        let rep = self.atomic_tuple_rep();
        let exp_cell = project_field(block, args[0], 0, rep, span)?;
        let exp_ver = project_field(block, args[0], 1, rep, span)?;
        let same_cell = block.emit(
            Operation::Intrinsic {
                kind: Intrinsic::RefSame,
                args: vec![args[2], exp_cell],
            },
            span,
        )?;
        let cb_code = self.reserve(span)?;
        let mut cb = Code::new(vec![0, 1]);
        let same_owner = project_field(&mut cb, 0, 0, ValueRep::Cell, span)?;
        let want_ver = project_field(&mut cb, 0, 1, ValueRep::Cell, span)?;
        let desired = project_field(&mut cb, 0, 2, ValueRep::Cell, span)?;
        let cell = project_field(&mut cb, 0, 3, ValueRep::Cell, span)?;
        let cur_ver = project_field(&mut cb, 1, 0, rep, span)?;
        let cur_val = project_field(&mut cb, 1, 1, rep, span)?;
        let mut owner_ok = cb.successor();
        let ver_eq = owner_ok.emit(
            Operation::Binary {
                op: BinOp::Eq,
                left: cur_ver,
                right: want_ver,
            },
            span,
        )?;
        let commit_block = self.emit_atomic_ref_commit(&owner_ok, cell, cur_ver, desired, span)?;
        let conflict_block1 =
            self.emit_atomic_ref_conflict(&owner_ok, cell, cur_ver, cur_val, span)?;
        let owner_ok_block = owner_ok.branch(ver_eq, commit_block, conflict_block1);
        let conflict_block2 = self.emit_atomic_ref_conflict(&cb, cell, cur_ver, cur_val, span)?;

        let params = cb.params.clone();
        let body = cb.branch(same_owner, owner_ok_block, conflict_block2);
        self.finish(cb_code, &SpannedFunction { params, body })?;
        let closure = block.emit(
            Operation::Closure {
                code: cb_code,
                captures: vec![same_cell, exp_ver, args[1], args[2]],
            },
            span,
        )?;
        block.emit(
            Operation::Intrinsic {
                kind: Intrinsic::RefModify,
                args: vec![args[2], closure],
            },
            span,
        )
    }

    fn emit_atomic_ref_commit(
        &self,
        parent: &Code,
        cell: Local,
        cur_ver: Local,
        desired: Local,
        span: Span,
    ) -> Result<super::SpannedBlock, LowerError> {
        let mut commit = parent.successor();
        let one = commit.emit(Operation::Literal(Lit::Int64(1)), span)?;
        let next_ver = commit.emit(
            Operation::Binary {
                op: BinOp::Arith(Arith::Add, Num::Int64),
                left: cur_ver,
                right: one,
            },
            span,
        )?;
        let next_snap = self.emit_atomic_tuple(vec![cell, next_ver, desired], &mut commit, span)?;
        let yes = commit.emit(Operation::Literal(Lit::Bool(true)), span)?;
        let commit_res = self.emit_atomic_tuple(vec![yes, next_snap], &mut commit, span)?;
        let next_state = self.emit_atomic_tuple(vec![next_ver, desired], &mut commit, span)?;
        let commit_out = self.emit_atomic_tuple(vec![commit_res, next_state], &mut commit, span)?;
        Ok(commit.finish(commit_out).body)
    }

    fn emit_atomic_ref_conflict(
        &self,
        parent: &Code,
        cell: Local,
        cur_ver: Local,
        cur_val: Local,
        span: Span,
    ) -> Result<super::SpannedBlock, LowerError> {
        let mut conflict = parent.successor();
        let cur_snap = self.emit_atomic_tuple(vec![cell, cur_ver, cur_val], &mut conflict, span)?;
        let no = conflict.emit(Operation::Literal(Lit::Bool(false)), span)?;
        let res = self.emit_atomic_tuple(vec![no, cur_snap], &mut conflict, span)?;
        let out = self.emit_atomic_tuple(vec![res, 1], &mut conflict, span)?;
        Ok(conflict.finish(out).body)
    }

    pub(super) fn atomic_tuple_rep(&self) -> ValueRep {
        if self.cx.aggregates.is_aggregate_tag("$tuple") {
            ValueRep::Aggregate
        } else {
            ValueRep::Cell
        }
    }
}

fn project_field(
    code: &mut Code,
    object: Local,
    field: usize,
    rep: ValueRep,
    span: Span,
) -> Result<Local, LowerError> {
    code.emit(Operation::Project { object, field, rep }, span)
}
