//! Local arrays on the VM: a cell holding an immutable list. A handle shares
//! the cell, so a write through one is seen through every other, and a list
//! read out of it is independent of later writes.
//! shortcut: a store copies the list (O(n)); a contiguous VM array needs
//! instructions of its own once the VM is moved and split (issue #1880).

use flick_ir::memory::ListIntrinsic;
use flick_ir::{Expr, StorageOp};

use super::{Code, Env, Intrinsic, Local, Lower, LowerError, Operation, Span};

impl Lower<'_> {
    /// The VM code of an array operation; `None` for any other operation.
    pub(super) fn local_array(
        &mut self,
        op: &StorageOp,
        operands: &[Expr],
        env: &Env,
        block: &mut Code,
        span: Span,
    ) -> Option<Result<Local, LowerError>> {
        if !op.is_array() {
            return None;
        }
        let list = |l: ListIntrinsic| Intrinsic::List(l);
        Some((|| {
            let mut args = Vec::with_capacity(operands.len());
            for operand in operands {
                args.push(self.expr(operand, env, block)?);
            }
            match (op, args.as_slice()) {
                (StorageOp::ArrayMake { .. }, &[n, x]) => {
                    let elements = self.intrinsic(
                        list(ListIntrinsic::Repeat),
                        false,
                        vec![n, x],
                        block,
                        span,
                    )?;
                    self.intrinsic(Intrinsic::RefMake, false, vec![elements], block, span)
                }
                (StorageOp::ArrayFromList { .. }, &[xs]) => {
                    self.intrinsic(Intrinsic::RefMake, false, vec![xs], block, span)
                }
                (StorageOp::ArrayLength, &[array]) => {
                    let elements =
                        self.intrinsic(Intrinsic::RefGet, false, vec![array], block, span)?;
                    self.intrinsic(
                        list(ListIntrinsic::Length),
                        false,
                        vec![elements],
                        block,
                        span,
                    )
                }
                (StorageOp::ArrayLoad { .. }, &[array, index]) => {
                    let elements =
                        self.intrinsic(Intrinsic::RefGet, false, vec![array], block, span)?;
                    let found = self.intrinsic(
                        list(ListIntrinsic::Get),
                        false,
                        vec![index, elements],
                        block,
                        span,
                    )?;
                    block.emit(Operation::UnwrapOption(found), span)
                }
                (StorageOp::ArrayStore { .. }, &[array, index, value]) => {
                    let elements =
                        self.intrinsic(Intrinsic::RefGet, false, vec![array], block, span)?;
                    let updated = self.intrinsic(
                        list(ListIntrinsic::Set),
                        false,
                        vec![index, value, elements],
                        block,
                        span,
                    )?;
                    self.intrinsic(Intrinsic::RefSet, false, vec![array, updated], block, span)
                }
                (StorageOp::ArrayToList { .. }, &[array]) => {
                    self.intrinsic(Intrinsic::RefGet, false, vec![array], block, span)
                }
                _ => Err(super::unsupported(op.capability(), span)),
            }
        })())
    }
}
