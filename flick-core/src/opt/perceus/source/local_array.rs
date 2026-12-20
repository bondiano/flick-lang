//! Preserve local array and lent pool slot operations and source operand
//! order through VM lowering. A slot runs as the arena buffer it is.

use flick_ir::memory::{ArenaIntrinsic as Arena, LocalArrayIntrinsic as Array};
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
        let kind = Array::from_storage(op)
            .map(Intrinsic::LocalArray)
            .or_else(|| Arena::from_storage(op).map(Intrinsic::Arena))?;
        if operands.len() != kind.arity() {
            return Some(Err(super::unsupported(op.capability(), span)));
        }
        let args = operands
            .iter()
            .map(|operand| self.expr(operand, env, block))
            .collect::<Result<Vec<_>, _>>();
        Some(
            args.and_then(|args| {
                self.intrinsic(kind, false, args, block, span)
            }),
        )
    }
}
