//! Code of a loaded program under the ids it gets in the session.

use std::collections::BTreeMap;

use flick_core::ir::memory::{Block, CodeId, Exit, Function, Instruction, NoAllocCode, Operation};

pub(super) fn remap_sites<'a, T: Clone>(
    sites: &'a BTreeMap<(CodeId, usize), T>,
    map: &'a BTreeMap<CodeId, CodeId>,
) -> impl Iterator<Item = ((CodeId, usize), T)> + 'a {
    sites
        .iter()
        .filter_map(|(&(code, index), value)| Some(((*map.get(&code)?, index), value.clone())))
}

pub(super) fn remap_demands<'a>(
    demands: &'a [NoAllocCode],
    map: &'a BTreeMap<CodeId, CodeId>,
) -> impl Iterator<Item = NoAllocCode> + 'a {
    demands.iter().filter_map(|demand| {
        let code = *map.get(&demand.code)?;
        Some(NoAllocCode {
            code,
            ..demand.clone()
        })
    })
}

pub(super) fn remap_function(func: &Function, map: &BTreeMap<CodeId, CodeId>) -> Function {
    Function {
        params: func.params.clone(),
        body: remap_block(&func.body, map),
    }
}

fn remap_block(block: &Block, map: &BTreeMap<CodeId, CodeId>) -> Block {
    let instructions = block
        .instructions
        .iter()
        .map(|inst| match inst {
            Instruction::Let { binding, value } => Instruction::Let {
                binding: *binding,
                value: remap_operation(value, map),
            },
            Instruction::Dup(local) => Instruction::Dup(*local),
            Instruction::Drop(local) => Instruction::Drop(*local),
        })
        .collect();
    let exit = match &block.exit {
        Exit::Return(local) => Exit::Return(*local),
        Exit::Branch {
            condition,
            then_,
            else_,
        } => Exit::Branch {
            condition: *condition,
            then_: Box::new(remap_block(then_, map)),
            else_: Box::new(remap_block(else_, map)),
        },
    };
    Block { instructions, exit }
}

fn remap_id(id: CodeId, map: &BTreeMap<CodeId, CodeId>) -> CodeId {
    map.get(&id).copied().unwrap_or(id)
}

fn remap_operation(op: &Operation, map: &BTreeMap<CodeId, CodeId>) -> Operation {
    match op {
        Operation::Closure { code, captures } => Operation::Closure {
            code: remap_id(*code, map),
            captures: captures.clone(),
        },
        Operation::Task { code, captures } => Operation::Task {
            code: remap_id(*code, map),
            captures: captures.clone(),
        },
        Operation::Call { code, args } => Operation::Call {
            code: remap_id(*code, map),
            args: args.clone(),
        },
        Operation::Within { owner, code, args } => Operation::Within {
            owner: *owner,
            code: remap_id(*code, map),
            args: args.clone(),
        },
        Operation::WithOwnerEvidence { owner, code, args } => Operation::WithOwnerEvidence {
            owner: *owner,
            code: remap_id(*code, map),
            args: args.clone(),
        },
        Operation::Loop { id, code, args } => Operation::Loop {
            id: id.clone(),
            code: remap_id(*code, map),
            args: args.clone(),
        },
        Operation::FunctionBoundary { code, args } => Operation::FunctionBoundary {
            code: remap_id(*code, map),
            args: args.clone(),
        },
        Operation::GenerateStrict { code, args } => Operation::GenerateStrict {
            code: remap_id(*code, map),
            args: args.clone(),
        },
        Operation::GenerateLazy {
            code,
            captures,
            limit,
            sync,
        } => Operation::GenerateLazy {
            code: remap_id(*code, map),
            captures: captures.clone(),
            limit: *limit,
            sync: *sync,
        },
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
        | Operation::ForeignCall { .. } => op.clone(),
    }
}
