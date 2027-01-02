use super::*;
use crate::memory::{Block, Exit, Function, Global, Instruction, Operation};
use crate::{
    Arith, BinOp, IrType, Lit, Num, OWNERSHIP_EVIDENCE_VERSION, OwnershipFact, OwnershipSite,
    Stage, SubobjectPath,
};

fn sample_ownership_claim() -> OwnershipEvidence {
    OwnershipEvidence {
        version: OWNERSHIP_EVIDENCE_VERSION,
        item: "opt".into(),
        fact: OwnershipFact::ExclusiveAllocation {
            path: SubobjectPath::default(),
        },
        site: OwnershipSite::AggregateSlot {
            binding: "some_val".into(),
        },
        required_capability: None,
    }
}

fn int_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Int".into(),
        args: Vec::new(),
    })
}

fn bool_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Bool".into(),
        args: Vec::new(),
    })
}

fn option_int_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Option".into(),
        args: vec![int_ty()],
    })
}

fn sample_program_body() -> Program {
    let mut program = Program::default();
    program.functions.insert(
        0,
        Function {
            params: vec![0, 1],
            body: Block {
                instructions: vec![Instruction::Let {
                    binding: 2,
                    value: Operation::Binary {
                        op: BinOp::Arith(Arith::Add, Num::Int),
                        left: 0,
                        right: 1,
                    },
                }],
                exit: Exit::Return(2),
            },
        },
    );
    program.functions.insert(
        1,
        Function {
            params: vec![0, 1],
            body: Block {
                instructions: vec![],
                exit: Exit::Branch {
                    condition: 0,
                    then_: Box::new(Block {
                        instructions: vec![Instruction::Let {
                            binding: 2,
                            value: Operation::Construct {
                                tag: "Prelude.Option.Some".into(),
                                fields: vec![1],
                                rep: ValueRep::Aggregate,
                                layout: None,
                            },
                        }],
                        exit: Exit::Return(2),
                    }),
                    else_: Box::new(Block {
                        instructions: vec![
                            Instruction::Drop(1),
                            Instruction::Let {
                                binding: 3,
                                value: Operation::Construct {
                                    tag: "Prelude.Option.None".into(),
                                    fields: vec![],
                                    rep: ValueRep::Aggregate,
                                    layout: None,
                                },
                            },
                        ],
                        exit: Exit::Return(3),
                    }),
                },
            },
        },
    );
    program.functions.insert(
        2,
        Function {
            params: vec![],
            body: Block {
                instructions: vec![
                    Instruction::Let {
                        binding: 0,
                        value: Operation::Literal(Lit::Int(42)),
                    },
                    Instruction::Let {
                        binding: 1,
                        value: Operation::Closure {
                            code: 0,
                            captures: vec![0],
                        },
                    },
                ],
                exit: Exit::Return(1),
            },
        },
    );
    program.globals.push(Global {
        name: Name::new("Main", "add"),
        initializer: 2,
    });
    program
}

fn sample_typed_program() -> TypedMemoryProgram {
    let mut typed =
        TypedMemoryProgram::new(sample_program_body(), TargetMemoryProfile::target_64());
    typed.global_types.push(GlobalType {
        name: Name::new("Main", "add"),
        ty: TypeRef::new(IrType::Fun {
            param: int_ty(),
            stage: Stage::Runtime,
            result: TypeRef::new(IrType::Fun {
                param: int_ty(),
                stage: Stage::Runtime,
                result: int_ty(),
            }),
        }),
    });
    typed.signatures.insert(
        0,
        TypedFunctionSig {
            params: vec![
                TypedParam {
                    local: 0,
                    name: Some("x".into()),
                    ty: Some(int_ty()),
                    rep: ValueRep::Cell,
                },
                TypedParam {
                    local: 1,
                    name: Some("y".into()),
                    ty: Some(int_ty()),
                    rep: ValueRep::Cell,
                },
            ],
            result: Some(int_ty()),
            result_rep: ValueRep::Cell,
        },
    );
    typed.signatures.insert(
        1,
        TypedFunctionSig {
            params: vec![
                TypedParam {
                    local: 0,
                    name: Some("flag".into()),
                    ty: Some(bool_ty()),
                    rep: ValueRep::Cell,
                },
                TypedParam {
                    local: 1,
                    name: Some("val".into()),
                    ty: Some(int_ty()),
                    rep: ValueRep::Cell,
                },
            ],
            result: Some(option_int_ty()),
            result_rep: ValueRep::Aggregate,
        },
    );
    typed.code_identities.insert(
        0,
        CodeIdentity {
            owner: Name::new("Main", "add"),
            kind: DebugFunctionKind::Entry,
            ordinal: 0,
            span: None,
        },
    );
    typed.local_facts.insert(
        (0, 2),
        LocalFact {
            name: Some("sum".into()),
            ty: Some(int_ty()),
            rep: ValueRep::Cell,
            layout: None,
        },
    );
    typed
        .ownership_evidence
        .insert((1, 0), sample_ownership_claim());
    typed.suspension_sites.insert(
        (0, 0),
        SuspensionFact {
            class: SuspensionClass::Direct,
            live_locals: vec![0, 1],
            unwind_targets: vec![],
        },
    );
    typed
}

#[test]
fn typed_memory_program_validates_and_round_trips() {
    let typed = sample_typed_program();
    validate_typed_memory_program(&typed).expect("valid typed memory program");

    #[cfg(feature = "json")]
    {
        let json = serde_json::to_string(&typed).expect("encode json");
        let decoded: TypedMemoryProgram = serde_json::from_str(&json).expect("decode json");
        assert_eq!(decoded, typed);
        validate_typed_memory_program(&decoded).expect("decoded json validates");
    }

    #[cfg(feature = "cbor")]
    {
        let cbor = typed.to_cbor().expect("encode cbor");
        let fast: TypedMemoryProgram =
            crate::from_cbor_slice(&cbor).expect("cbor4ii slice decode succeeds without fallback");
        assert_eq!(fast, typed);
        let decoded = TypedMemoryProgram::from_cbor(&cbor).expect("decode cbor");
        assert_eq!(decoded, typed);
        validate_typed_memory_program(&decoded).expect("decoded cbor validates");

        let mut trailing = cbor.clone();
        trailing.push(0);
        assert!(matches!(
            TypedMemoryProgram::from_cbor(&trailing),
            Err(TypedMemoryError::Codec(_))
        ));
    }
}

#[test]
fn validation_rejects_corrupted_schema_layout_type_site_and_ownership() {
    let mut bad = sample_typed_program();
    bad.schema_version = "9.9.9".into();
    assert!(matches!(
        validate_typed_memory_program(&bad),
        Err(TypedMemoryError::UnsupportedSchemaVersion { .. })
    ));

    let mut bad = sample_typed_program();
    bad.layout_version = 999;
    assert!(matches!(
        validate_typed_memory_program(&bad),
        Err(TypedMemoryError::UnsupportedLayoutVersion { .. })
    ));

    let mut bad = sample_typed_program();
    bad.signatures.get_mut(&0).expect("sig").result = Some(TypeRef::new(IrType::Named {
        module: String::new(),
        name: "Int".into(),
        args: Vec::new(),
    }));
    assert!(matches!(
        validate_typed_memory_program(&bad),
        Err(TypedMemoryError::InvalidType { .. })
    ));

    let mut bad = sample_typed_program();
    bad.ownership_evidence.clear();
    bad.ownership_evidence
        .insert((1, 99), sample_ownership_claim());
    assert!(matches!(
        validate_typed_memory_program(&bad),
        Err(TypedMemoryError::InvalidOwnershipSite { .. })
    ));

    let mut bad = sample_typed_program();
    bad.ownership_evidence
        .insert((0, 0), sample_ownership_claim());
    assert!(matches!(
        validate_typed_memory_program(&bad),
        Err(TypedMemoryError::InvalidOwnershipSite { .. })
    ));

    let mut bad = sample_typed_program();
    bad.suspension_sites.insert(
        (0, 0),
        SuspensionFact {
            class: SuspensionClass::ClosedTailResume {
                handler_site: 0,
                arm_code: 999,
            },
            live_locals: vec![],
            unwind_targets: vec![],
        },
    );
    assert!(matches!(
        validate_typed_memory_program(&bad),
        Err(TypedMemoryError::InvalidSuspensionSite { .. })
    ));

    let mut bad = sample_typed_program();
    bad.target_profile.require_ownership_evidence = true;
    bad.ownership_evidence.clear();
    assert!(matches!(
        validate_typed_memory_program(&bad),
        Err(TypedMemoryError::MissingRequiredEvidence(
            "ownership evidence"
        ))
    ));
}
