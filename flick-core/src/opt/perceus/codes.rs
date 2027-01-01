//! The codes that the operations of a function name.

use crate::ir::memory::{CodeId, Exit, Function, Instruction, Operation};

/// The code `operation` runs or closes over.
pub fn code_mut(operation: &mut Operation) -> Option<&mut CodeId> {
    match operation {
        Operation::Closure { code, .. }
        | Operation::Task { code, .. }
        | Operation::Call { code, .. }
        | Operation::Within { code, .. }
        | Operation::WithOwnerEvidence { code, .. }
        | Operation::Loop { code, .. }
        | Operation::FunctionBoundary { code, .. }
        | Operation::GenerateStrict { code, .. }
        | Operation::GenerateLazy { code, .. } => Some(code),
        Operation::Literal(_)
        | Operation::Construct { .. }
        | Operation::ConstructWithDicts { .. }
        | Operation::Project { .. }
        | Operation::Record { .. }
        | Operation::Field { .. }
        | Operation::FieldSlot { .. }
        | Operation::Match { .. }
        | Operation::Update { .. }
        | Operation::Await(_)
        | Operation::Apply { .. }
        | Operation::ReadOwnerEvidence
        | Operation::Global(_)
        | Operation::Binary { .. }
        | Operation::Not(_)
        | Operation::Neg { .. }
        | Operation::Intrinsic { .. }
        | Operation::DropReuse(_)
        | Operation::Reuse { .. }
        | Operation::ReuseWithDicts { .. }
        | Operation::ReuseRecord { .. }
        | Operation::BoxAggregate { .. }
        | Operation::UnboxBorrow { .. }
        | Operation::UnboxConsume { .. }
        | Operation::Handle { .. }
        | Operation::Perform { .. }
        | Operation::ServiceTag(_)
        | Operation::Dictionary { .. }
        | Operation::Method { .. }
        | Operation::Structure { .. }
        | Operation::RecoveryResult { .. }
        | Operation::VarMake(_)
        | Operation::VarGet(_)
        | Operation::VarSet { .. }
        | Operation::LoopExit { .. }
        | Operation::UnwrapOption(_)
        | Operation::Yield(_)
        | Operation::SeqOpen(_)
        | Operation::SeqNext(_)
        | Operation::Label(_)
        | Operation::ForeignCall { .. } => None,
    }
}

/// Every operation of `function`, in no particular order.
pub fn each_operation_mut(function: &mut Function, mut f: impl FnMut(&mut Operation)) {
    let mut blocks = vec![&mut function.body];
    while let Some(block) = blocks.pop() {
        for instruction in &mut block.instructions {
            if let Instruction::Let { value, .. } = instruction {
                f(value);
            }
        }
        if let Exit::Branch { then_, else_, .. } = &mut block.exit {
            blocks.extend([&mut **then_, &mut **else_]);
        }
    }
}
