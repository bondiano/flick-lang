//! Check the part of a storage request that survives conversion to owned ANF.
//! Region names have been erased from the instruction. A side table cannot
//! prove region identity or certify a physical address.

use super::{
    ArenaIntrinsic, Error, Exit, Instruction, Intrinsic, LocalArrayIntrinsic as Array, Operation,
    Program,
};
use crate::{MemoryProperty, StorageOp};
#[cfg(not(target_arch = "wasm32"))]
use crate::{OwnershipEvidence, OwnershipFact, OwnershipSite};

impl Program {
    /// Check all sites, including unselected branches and image fragments
    /// whose external symbols cannot be checked until linking.
    pub fn validate_evidence(&self) -> Result<(), Error> {
        let mut current = None;
        let mut instructions = Vec::new();
        for (&(code, index), evidence) in &self.op_evidence {
            let invalid = |reason| Error::InvalidEvidence {
                code,
                index,
                reason,
            };
            if current != Some(code) {
                let function = self.functions.get(&code).ok_or(Error::UnknownCode(code))?;
                current = Some(code);
                instructions.clear();
                let mut blocks = vec![&function.body];
                while let Some(block) = blocks.pop() {
                    instructions.extend(&block.instructions);
                    if let Exit::Branch { then_, else_, .. } = &block.exit {
                        blocks.push(else_);
                        blocks.push(then_);
                    }
                }
            }
            let Some(Instruction::Let { value, .. }) = instructions.get(index) else {
                return Err(invalid("expected a storage instruction"));
            };
            let op = &evidence.operation;
            evidence.validate(op).map_err(invalid)?;
            if !op.is_private_operation() || !matches_storage(value, op) {
                return Err(invalid("storage operation mismatch"));
            }
            if let Some(capability) = evidence
                .required
                .iter()
                .find_map(MemoryProperty::capability)
            {
                return Err(invalid(capability));
            }
        }
        #[cfg(not(target_arch = "wasm32"))]
        {
            current = None;
            instructions.clear();
            for (&(code, index), claim) in &self.op_ownership {
                let invalid = |reason| Error::InvalidEvidence {
                    code,
                    index,
                    reason,
                };
                if current != Some(code) {
                    let function = self.functions.get(&code).ok_or(Error::UnknownCode(code))?;
                    current = Some(code);
                    instructions.clear();
                    let mut blocks = vec![&function.body];
                    while let Some(block) = blocks.pop() {
                        instructions.extend(&block.instructions);
                        if let Exit::Branch { then_, else_, .. } = &block.exit {
                            blocks.push(else_);
                            blocks.push(then_);
                        }
                    }
                }
                let Some(instruction) = instructions.get(index) else {
                    return Err(invalid("ownership site index out of range"));
                };
                validate_memory_ownership(instruction, claim).map_err(invalid)?;
            }
        }
        Ok(())
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn validate_memory_ownership(
    instruction: &Instruction,
    claim: &OwnershipEvidence,
) -> Result<(), &'static str> {
    claim.validate_shape()?;
    if let Some(cap) = claim.required_capability {
        return Err(cap.as_str());
    }
    let Instruction::Let { value, .. } = instruction else {
        return Err("expected a value instruction for ownership evidence");
    };
    match (&claim.fact, &claim.site, value) {
        (
            OwnershipFact::ExclusiveAllocation { .. } | OwnershipFact::ReadOnlyLoan { .. },
            OwnershipSite::Storage { op, .. },
            op_val,
        ) if matches_storage(op_val, op) => Ok(()),
        (
            OwnershipFact::ExclusiveAllocation { .. },
            OwnershipSite::RecordUpdate { .. } | OwnershipSite::AggregateSlot { .. },
            Operation::Record { .. }
            | Operation::ReuseRecord { .. }
            | Operation::Update { .. }
            | Operation::Construct { .. }
            | Operation::Reuse { .. }
            | Operation::ConstructWithDicts { .. }
            | Operation::ReuseWithDicts { .. },
        )
        | (
            OwnershipFact::ReadOnlyLoan { .. },
            _,
            Operation::Field { .. } | Operation::Project { .. } | Operation::FieldSlot { .. },
        )
        | (
            OwnershipFact::NonDuplicableMove,
            OwnershipSite::MoveLocal { .. } | OwnershipSite::CallArg { .. },
            _,
        ) => Ok(()),
        _ => Err("ownership evidence does not match memory-IR instruction"),
    }
}

fn matches_storage(value: &Operation, op: &StorageOp) -> bool {
    match (value, op) {
        (
            Operation::Record { fields, .. } | Operation::ReuseRecord { fields, .. },
            StorageOp::Alloc { labels, .. },
        ) => {
            let mut labels = labels.clone();
            crate::sort_by_utf16(&mut labels, |label| label);
            fields.iter().map(|(name, _)| name).eq(&labels)
        }
        (Operation::Field { field, .. }, StorageOp::Load { field: name, .. }) => field == name,
        (
            Operation::Intrinsic {
                kind: Intrinsic::LocalArray(array),
                ..
            },
            _,
        ) => Array::from_storage(op) == Some(*array),
        (
            Operation::Intrinsic {
                kind: Intrinsic::Arena(arena),
                ..
            },
            _,
        ) => ArenaIntrinsic::from_storage(op) == Some(*arena),
        (
            Operation::Intrinsic {
                kind: Intrinsic::RefGet,
                ..
            },
            StorageOp::Load { .. },
        )
        | (
            Operation::Intrinsic {
                kind: Intrinsic::RefSet,
                ..
            },
            StorageOp::Store { .. },
        ) => true,
        _ => false,
    }
}

#[cfg(all(test, feature = "json"))]
mod tests {
    use std::collections::BTreeMap;

    use crate::MemoryEvidence;
    use crate::memory::{
        Block, Error, Exit, Function, Instruction, Intrinsic, LocalArrayIntrinsic, Operation,
        Program, validate_program,
    };

    #[test]
    fn storage_requests_round_trip_at_preorder_instruction_sites() {
        use crate::{MemoryProperty, StorageOp, StorageOwner};
        let mut program = Program::default();
        let arm = Block {
            instructions: vec![Instruction::Let {
                binding: 3,
                value: Operation::Intrinsic {
                    kind: Intrinsic::LocalArray(LocalArrayIntrinsic::Load),
                    args: vec![0, 1],
                },
            }],
            exit: Exit::Return(3),
        };
        program.functions.insert(
            12,
            Function {
                params: vec![0, 1, 2],
                body: Block {
                    instructions: vec![Instruction::Dup(0), Instruction::Drop(0)],
                    exit: Exit::Branch {
                        condition: 2,
                        then_: Box::new(arm.clone()),
                        else_: Box::new(arm),
                    },
                },
            },
        );
        let mut access = MemoryEvidence::access(&StorageOp::ArrayLoad {
            owner: StorageOwner::Local("s".into()),
        })
        .expect("array read");
        access.preferred.push(MemoryProperty::Alignment(4));
        program.op_evidence.insert((12, 3), access.clone());
        validate_program(&program).expect("else arm after Dup, Drop and then");
        let json = serde_json::to_string(&program).expect("serialize evidence");
        let back: Program = serde_json::from_str(&json).expect("deserialize evidence");
        assert_eq!(back, program);
        #[cfg(feature = "cbor")]
        {
            let mut bytes = vec![];
            ciborium::into_writer(&program, &mut bytes).expect("serialize evidence");
            let back: Program =
                ciborium::from_reader(bytes.as_slice()).expect("deserialize evidence");
            assert_eq!(back, program);
        }
        let mut duplicate = serde_json::to_value(&program).expect("metadata");
        let sites = duplicate["op_evidence"].as_array_mut().expect("site list");
        sites.push(sites[0].clone());
        assert!(serde_json::from_value::<Program>(duplicate).is_err());
        let wrong = MemoryEvidence::access(&StorageOp::ArrayStore {
            owner: StorageOwner::Local("s".into()),
        })
        .expect("array store");
        program.op_evidence.insert((12, 3), wrong);
        assert!(matches!(
            validate_program(&program),
            Err(Error::InvalidEvidence { .. })
        ));
        for key in [(12, 1), (12, 4), (13, 3)] {
            program.op_evidence = BTreeMap::from([(key, access.clone())]);
            assert!(validate_program(&program).is_err(), "bad site {key:?}");
        }
        access.required.push(MemoryProperty::NoAlloc);
        program.op_evidence = BTreeMap::from([((12, 3), access)]);
        assert!(matches!(
            validate_program(&program),
            Err(Error::InvalidEvidence {
                reason: "memory.no-alloc",
                ..
            })
        ));
    }
}
