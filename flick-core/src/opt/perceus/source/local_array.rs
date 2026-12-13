//! Preserve local array operations and source operand order through VM lowering.

use flick_ir::memory::LocalArrayIntrinsic as Array;
use flick_ir::{Expr, StorageOp};

use super::{Code, Env, Intrinsic, Local, Lower, LowerError, Span};

impl Lower<'_> {
    pub(super) fn local_array(
        &mut self,
        op: &StorageOp,
        operands: &[Expr],
        env: &Env,
        block: &mut Code,
        span: Span,
    ) -> Option<Result<Local, LowerError>> {
        let kind = match op {
            StorageOp::ArrayMake { .. } => Array::Make,
            StorageOp::ArrayFromList { .. } => Array::FromList,
            StorageOp::ArrayLength => Array::Length,
            StorageOp::ArrayLoad { .. } => Array::Load,
            StorageOp::ArrayStore { .. } => Array::Store,
            StorageOp::ArrayToList { .. } => Array::ToList,
            _ => return None,
        };
        if operands.len() != kind.arity() {
            return Some(Err(super::unsupported(op.capability(), span)));
        }
        let args = operands
            .iter()
            .map(|operand| self.expr(operand, env, block))
            .collect::<Result<Vec<_>, _>>();
        Some(
            args.and_then(|args| {
                self.intrinsic(Intrinsic::LocalArray(kind), false, args, block, span)
            }),
        )
    }
}
