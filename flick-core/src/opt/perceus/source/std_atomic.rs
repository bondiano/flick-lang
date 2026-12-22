//! Lowering of `Atomic` scalar field foreigns (`#1285`) onto VM storage-record
//! cells (`Intrinsic::RecordGet` + `RefGet`/`RefSet`/`RefModify`).
//!
//! Because `storage.rs` allocates every `StorageFieldMode::Atomic` field as a
//! `RefMake` cell inside the storage record, each explicit RMW operation lowers
//! to a single indivisible `Intrinsic::RefModify` without adding new VM opcodes.

use flick_ir::{Foreign, ForeignMode, Lit};

use super::lazy_scope::has_standard_shape;
use super::{
    Code, Intrinsic, Local, Lower, LowerError, Operation, Span, SpannedFunction, ValueRep,
};

#[derive(Clone, Copy)]
enum AtomicFieldOp {
    Load,
    Store,
    Swap,
    FetchBinOp,
    CompareExchange,
}

impl Lower<'_> {
    pub(super) fn std_atomic_foreign(
        &mut self,
        value: &Foreign,
        span: Span,
        block: &mut Code,
    ) -> Option<Result<Local, LowerError>> {
        if value.binding.from() != Some("flick:rt")
            || value.mode != ForeignMode::Sync
            || value.dicts != 0
            || !has_standard_shape(value)
        {
            return None;
        }
        let (op, arity) = match (value.binding.export_name().unwrap_or(""), value.arity) {
            ("atomicFieldLoad", 3) => (AtomicFieldOp::Load, 3),
            ("atomicFieldStore", 4) => (AtomicFieldOp::Store, 4),
            ("atomicFieldSwap", 4) => (AtomicFieldOp::Swap, 4),
            ("atomicFieldFetchAdd" | "atomicFieldFetchSub", 4) => (AtomicFieldOp::FetchBinOp, 4),
            ("atomicFieldCompareExchange", 4) => (AtomicFieldOp::CompareExchange, 4),
            _ => return None,
        };
        Some(self.atomic_curried(op, arity, vec![], block, span))
    }

    fn atomic_curried(
        &mut self,
        op: AtomicFieldOp,
        total: usize,
        collected: Vec<Local>,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        if collected.len() == total {
            return self.emit_atomic_field_op(op, &collected, block, span);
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
        let result = self.atomic_curried(op, total, inside, &mut function, span)?;
        self.finish(code, &function.finish(result))?;
        block.emit(
            Operation::Closure {
                code,
                captures: collected,
            },
            span,
        )
    }

    fn emit_atomic_field_op(
        &mut self,
        op: AtomicFieldOp,
        args: &[Local],
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        match op {
            AtomicFieldOp::Load => {
                // args: [_tag, label, record]
                let cell = emit_record_cell(args[1], args[2], block, span)?;
                block.emit(
                    Operation::Intrinsic {
                        kind: Intrinsic::RefGet,
                        args: vec![cell],
                    },
                    span,
                )
            }
            AtomicFieldOp::Store => {
                // args: [_tag, label, value, record]
                let cell = emit_record_cell(args[1], args[3], block, span)?;
                block.emit(
                    Operation::Intrinsic {
                        kind: Intrinsic::RefSet,
                        args: vec![cell, args[2]],
                    },
                    span,
                )
            }
            AtomicFieldOp::Swap => {
                // args: [_tag, label, value, record]
                let cell = emit_record_cell(args[1], args[3], block, span)?;
                let cb_code = self.reserve(span)?;
                let mut cb = Code::new(vec![0, 1]);
                let next = cb.emit(
                    Operation::Project {
                        object: 0,
                        field: 0,
                        rep: ValueRep::Cell,
                    },
                    span,
                )?;
                let pair = self.emit_atomic_tuple(vec![1, next], &mut cb, span)?;
                self.finish(cb_code, &cb.finish(pair))?;
                let closure = block.emit(
                    Operation::Closure {
                        code: cb_code,
                        captures: vec![args[2]],
                    },
                    span,
                )?;
                block.emit(
                    Operation::Intrinsic {
                        kind: Intrinsic::RefModify,
                        args: vec![cell, closure],
                    },
                    span,
                )
            }
            AtomicFieldOp::FetchBinOp => self.emit_atomic_fetch_binop(args, block, span),
            AtomicFieldOp::CompareExchange => self.emit_atomic_compare_exchange(args, block, span),
        }
    }

    fn emit_atomic_fetch_binop(
        &mut self,
        args: &[Local],
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        // args: [_tag, label, (binop, delta), record]
        let cell = emit_record_cell(args[1], args[3], block, span)?;
        let captures = self.atomic_operands(args[2], 2, block, span)?;
        let cb_code = self.reserve(span)?;
        let mut cb = Code::new(vec![0, 1]);
        let binop = cb.emit(
            Operation::Project {
                object: 0,
                field: 0,
                rep: ValueRep::Cell,
            },
            span,
        )?;
        let delta = cb.emit(
            Operation::Project {
                object: 0,
                field: 1,
                rep: ValueRep::Cell,
            },
            span,
        )?;
        let partial = cb.emit(
            Operation::Apply {
                function: binop,
                argument: 1,
            },
            span,
        )?;
        let next = cb.emit(
            Operation::Apply {
                function: partial,
                argument: delta,
            },
            span,
        )?;
        let pair = self.emit_atomic_tuple(vec![1, next], &mut cb, span)?;
        self.finish(cb_code, &cb.finish(pair))?;
        let closure = block.emit(
            Operation::Closure {
                code: cb_code,
                captures,
            },
            span,
        )?;
        block.emit(
            Operation::Intrinsic {
                kind: Intrinsic::RefModify,
                args: vec![cell, closure],
            },
            span,
        )
    }

    fn emit_atomic_compare_exchange(
        &mut self,
        args: &[Local],
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        // args: [_tag, label, (eq, expected, desired), record]
        let cell = emit_record_cell(args[1], args[3], block, span)?;
        let captures = self.atomic_operands(args[2], 3, block, span)?;
        let cb_code = self.reserve(span)?;
        let mut cb = Code::new(vec![0, 1]);
        let eq = cb.emit(
            Operation::Project {
                object: 0,
                field: 0,
                rep: ValueRep::Cell,
            },
            span,
        )?;
        let expected = cb.emit(
            Operation::Project {
                object: 0,
                field: 1,
                rep: ValueRep::Cell,
            },
            span,
        )?;
        let desired = cb.emit(
            Operation::Project {
                object: 0,
                field: 2,
                rep: ValueRep::Cell,
            },
            span,
        )?;
        let partial = cb.emit(
            Operation::Apply {
                function: eq,
                argument: 1,
            },
            span,
        )?;
        let matched = cb.emit(
            Operation::Apply {
                function: partial,
                argument: expected,
            },
            span,
        )?;
        let mut then_code = cb.successor();
        let yes = then_code.emit(Operation::Literal(Lit::Bool(true)), span)?;
        let then_res = self.emit_atomic_tuple(vec![yes, 1], &mut then_code, span)?;
        let then_out = self.emit_atomic_tuple(vec![then_res, desired], &mut then_code, span)?;
        let then_block = then_code.finish(then_out).body;

        let mut else_code = cb.successor();
        let no = else_code.emit(Operation::Literal(Lit::Bool(false)), span)?;
        let else_res = self.emit_atomic_tuple(vec![no, 1], &mut else_code, span)?;
        let else_out = self.emit_atomic_tuple(vec![else_res, 1], &mut else_code, span)?;
        let else_block = else_code.finish(else_out).body;

        let params = cb.params.clone();
        let body = cb.branch(matched, then_block, else_block);
        self.finish(cb_code, &SpannedFunction { params, body })?;
        let closure = block.emit(
            Operation::Closure {
                code: cb_code,
                captures,
            },
            span,
        )?;
        block.emit(
            Operation::Intrinsic {
                kind: Intrinsic::RefModify,
                args: vec![cell, closure],
            },
            span,
        )
    }

    fn atomic_tuple_rep(&self) -> ValueRep {
        if self.aggregates.is_aggregate_tag("$tuple") {
            ValueRep::Aggregate
        } else {
            ValueRep::Cell
        }
    }

    // Project the operand tuple before capturing its fields in the modify closure.
    fn atomic_operands(
        &self,
        object: Local,
        count: usize,
        block: &mut Code,
        span: Span,
    ) -> Result<Vec<Local>, LowerError> {
        let rep = self.atomic_tuple_rep();
        (0..count)
            .map(|field| block.emit(Operation::Project { object, field, rep }, span))
            .collect()
    }

    fn emit_atomic_tuple(
        &self,
        fields: Vec<Local>,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        let rep = self.atomic_tuple_rep();
        let layout = if rep.is_cell() {
            self.aggregates.cell_layout("$tuple")
        } else {
            None
        };
        block.emit(
            Operation::Construct {
                tag: "$tuple".into(),
                fields,
                rep,
                layout,
            },
            span,
        )
    }
}

fn emit_record_cell(
    label: Local,
    record: Local,
    block: &mut Code,
    span: Span,
) -> Result<Local, LowerError> {
    block.emit(
        Operation::Intrinsic {
            kind: Intrinsic::RecordGet,
            args: vec![label, record],
        },
        span,
    )
}
