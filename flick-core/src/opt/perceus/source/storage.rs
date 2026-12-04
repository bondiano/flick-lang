//! A private object is a record of execution-owned cells. Handles passed through
//! helpers keep the same slots. The VM releases its cell roots when execution finishes.

use flick_ir::{StorageExpr, StorageOp};

use super::{Code, Env, Intrinsic, Local, Lower, LowerError, Operation, Span, unsupported};

impl Lower<'_> {
    pub(super) fn private_storage(
        &mut self,
        storage: &StorageExpr,
        env: &Env,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        match (&storage.op, storage.operands.as_slice()) {
            (StorageOp::Region { .. } | StorageOp::RegionParam { .. }, [body]) => {
                self.expr(body, env, block)
            }
            (StorageOp::Alloc { labels, .. }, values) if labels.len() == values.len() => {
                let mut fields = Vec::with_capacity(labels.len());
                for (field, init) in labels.iter().zip(values) {
                    let value = self.expr(init, env, block)?;
                    let cell =
                        self.intrinsic(Intrinsic::RefMake, false, vec![value], block, span)?;
                    fields.push((field.clone(), cell));
                }
                flick_ir::sort_by_utf16(&mut fields, |field| &field.0);
                block.emit(Operation::Record { fields }, span)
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
            _ => Err(unsupported(storage.op.capability(), span)),
        }
    }
}
