#[repr(C)]
struct PaddedSample {
    tag_byte: i8,
    big: i64,
    half: f32,
    precise: f64,
    tail_flag: bool,
}

#[repr(C)]
struct NestedSample {
    flag: u8,
    inner: PaddedSample,
    small: i16,
}

fn padded() -> CStructLayout {
    let fields = [
        CField::Int8,
        CField::Int64,
        CField::Float32,
        CField::Float64,
        CField::Bool,
    ];
    let placed: Vec<_> = fields.into_iter().enumerate().collect();
    let form = CStructForm::Tagged {
        tag: "App.Padded.Padded".into(),
    };
    CStructLayout::natural(form, &placed, &[]).expect("padded layout")
}

fn c_program(layouts: Vec<CStructLayout>, body: Vec<Instruction>, result: Local) -> Program {
    let mut functions = BTreeMap::new();
    functions.insert(
        0,
        Function {
            params: vec![0, 1],
            body: Block {
                instructions: body,
                exit: Exit::Return(result),
            },
        },
    );
    Program {
        functions,
        c_structs: layouts,
        ..Program::default()
    }
}

#[test]
fn natural_c_layouts_match_repr_c() {
    use std::mem::{align_of, offset_of, size_of};
    use std::slice;

    let padded = padded();
    let offsets: Vec<u32> = padded.fields.iter().map(|f| f.offset).collect();
    let expected = [
        offset_of!(PaddedSample, tag_byte),
        offset_of!(PaddedSample, big),
        offset_of!(PaddedSample, half),
        offset_of!(PaddedSample, precise),
        offset_of!(PaddedSample, tail_flag),
    ]
    .map(|offset| u32::try_from(offset).expect("small offset"));
    assert_eq!(offsets, expected);
    assert_eq!(padded.size as usize, size_of::<PaddedSample>());
    assert_eq!(padded.align as usize, align_of::<PaddedSample>());

    // written order (flag, inner, small) lands in value order (inner, small, flag)
    let nested = CStructLayout::natural(
        CStructForm::Record {
            name: "App.Nested".into(),
            labels: vec!["inner".into(), "small".into(), "flag".into()],
        },
        &[(2, CField::UInt8), (0, CField::Struct(0)), (1, CField::Int16)],
        slice::from_ref(&padded),
    )
    .expect("nested layout");
    let offsets: Vec<u32> = nested.fields.iter().map(|f| f.offset).collect();
    let expected = [
        offset_of!(NestedSample, inner),
        offset_of!(NestedSample, small),
        offset_of!(NestedSample, flag),
    ]
    .map(|offset| u32::try_from(offset).expect("small offset"));
    assert_eq!(offsets, expected);
    assert_eq!(nested.size as usize, size_of::<NestedSample>());
    assert_eq!(nested.fields[0].ty, CField::Struct(0));
}

#[test]
fn c_struct_layouts_and_reps_are_validated() {
    let bind = |binding, value| Instruction::Let { binding, value };
    let construct = |fields: Vec<Local>, rep| Operation::Construct {
        tag: "App.Padded.Padded".into(),
        fields,
        rep,
        layout: None,
    };
    let ok = c_program(
        vec![padded()],
        vec![bind(2, construct(vec![0, 1, 0, 1, 0], ValueRep::CStruct(0)))],
        2,
    );
    // token balance is not what this checks: only the C struct rules
    let check = |program: &Program| match validate_program(program) {
        Err(Error::InCode { error, .. }) if matches!(*error, Error::NoToken(_)) => Ok(()),
        other => other,
    };
    assert_eq!(check(&ok), Ok(()));

    let unknown = c_program(
        vec![],
        vec![bind(2, construct(vec![0, 1], ValueRep::CStruct(0)))],
        2,
    );
    assert!(matches!(
        check(&unknown),
        Err(Error::InCode { error, .. }) if *error == Error::UnknownCStruct(0)
    ));
    let short = c_program(
        vec![padded()],
        vec![bind(2, construct(vec![0, 1], ValueRep::CStruct(0)))],
        2,
    );
    assert!(matches!(
        check(&short),
        Err(Error::InCode { error, .. }) if matches!(*error, Error::CStructMismatch(_))
    ));

    let mut overlapping = padded();
    overlapping.fields[1].offset = 0;
    let mut forward = padded();
    forward.fields[0].ty = CField::Struct(0);
    let mut misaligned = padded();
    misaligned.fields[1].offset = 4;
    let duplicate = vec![padded(), padded()];
    for layouts in [
        vec![overlapping],
        vec![forward],
        vec![misaligned],
        duplicate,
    ] {
        assert!(
            matches!(
                validate_program(&c_program(layouts.clone(), vec![], 0)),
                Err(Error::InvalidCStruct { .. })
            ),
            "{layouts:?}"
        );
    }

    let mut body: Vec<Instruction> = (2..7)
        .map(|local| bind(local, Operation::Literal(Lit::Int(1))))
        .collect();
    body.push(bind(7, construct((2..7).collect(), ValueRep::CStruct(0))));
    body.push(bind(8, Operation::DropReuse(7)));
    let reuse = c_program(vec![padded()], body, 8);
    assert!(matches!(
        validate_program(&reuse),
        Err(Error::InCode { error, .. }) if *error == Error::AggregateReuseCandidate(7)
    ));
}

#[test]
fn c_struct_reps_and_layouts_round_trip_through_json_defaults() {
    let program = c_program(vec![padded()], vec![], 0);
    let json = serde_json::to_string(&program).expect("program JSON");
    assert!(json.contains("\"c_structs\""), "{json}");
    let back: Program = serde_json::from_str(&json).expect("program back");
    assert_eq!(back, program);
    let empty = serde_json::to_string(&Program::default()).expect("empty JSON");
    assert!(!empty.contains("c_structs"), "{empty}");
    let rep = serde_json::to_string(&ValueRep::CStruct(3)).expect("rep JSON");
    assert_eq!(rep, r#"{"CStruct":3}"#);
}
