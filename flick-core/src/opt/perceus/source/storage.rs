//! A private object is a record of execution-owned cells. Handles passed through
//! helpers keep the same slots. The VM releases its cell roots when execution finishes.

use flick_ir::{
    AtomicAccess, IrType, StorageExpr, StorageFieldMode, StorageLayout, StorageOp, StorageOwner,
};

use super::{
    Code, Env, Intrinsic, Local, Lower, LowerError, Operation, Span, ValueRep, unsupported,
};

impl Lower<'_> {
    pub(super) fn private_storage(
        &mut self,
        storage: &StorageExpr,
        ty: Option<&IrType>,
        env: &Env,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        match (&storage.op, storage.operands.as_slice()) {
            // the VM runs each step in place, so running at once adds nothing
            (
                StorageOp::Region { .. } | StorageOp::RegionParam { .. } | StorageOp::AtOnce,
                [body],
            ) => self.expr(body, env, block),
            (StorageOp::Alloc { labels, .. }, values) if labels.len() == values.len() => {
                let layout = ty.and_then(StorageLayout::from_type);
                let mut fields = Vec::with_capacity(labels.len());
                for (field, init) in labels.iter().zip(values) {
                    let value = self.expr(init, env, block)?;
                    let is_plain = layout
                        .as_ref()
                        .and_then(|l| l.slot(field))
                        .is_some_and(|(mode, _)| mode == StorageFieldMode::Plain);
                    let stored = if is_plain {
                        value
                    } else {
                        self.intrinsic(Intrinsic::RefMake, false, vec![value], block, span)?
                    };
                    fields.push((field.clone(), stored));
                }
                flick_ir::sort_by_utf16(&mut fields, |field| &field.0);
                block.emit(
                    Operation::Record {
                        fields,
                        rep: ValueRep::Cell,
                    },
                    span,
                )
            }
            (StorageOp::Load { field, .. }, [receiver]) => {
                let object = self.expr(receiver, env, block)?;
                let cell = block.emit(
                    Operation::Field {
                        object,
                        field: field.clone(),
                    },
                    span,
                )?;
                let is_plain = receiver
                    .ty
                    .as_deref()
                    .and_then(StorageLayout::from_type)
                    .and_then(|l| l.slot(field))
                    .is_some_and(|(mode, _)| mode == StorageFieldMode::Plain);
                if is_plain {
                    Ok(cell)
                } else {
                    self.intrinsic(Intrinsic::RefGet, false, vec![cell], block, span)
                }
            }
            (
                StorageOp::Atomic {
                    owner: StorageOwner::Local(_) | StorageOwner::Confined | StorageOwner::Exclusive,
                    field,
                    access: AtomicAccess::Load(_),
                },
                [receiver],
            ) => {
                let object = self.expr(receiver, env, block)?;
                let cell = block.emit(
                    Operation::Field {
                        object,
                        field: field.clone(),
                    },
                    span,
                )?;
                self.intrinsic(Intrinsic::RefGet, false, vec![cell], block, span)
            }
            (StorageOp::Store { field, .. }, [receiver, value]) => {
                let object = self.expr(receiver, env, block)?;
                let cell = block.emit(
                    Operation::Field {
                        object,
                        field: field.clone(),
                    },
                    span,
                )?;
                let value = self.expr(value, env, block)?;
                self.intrinsic(Intrinsic::RefSet, false, vec![cell, value], block, span)
            }
            (StorageOp::Borrow { .. }, [owner, callback]) => {
                let argument = self.expr(owner, env, block)?;
                let function = self.expr(callback, env, block)?;
                block.emit(Operation::Apply { function, argument }, span)
            }
            (op, operands) => match self.local_array(op, operands, env, block, span) {
                Some(code) => code,
                None => Err(unsupported(storage.op.capability(), span)),
            },
        }
    }
}
