//! The Engine builds `ValueRep::CStruct` values as C-layout objects.

use std::collections::BTreeMap;

use flick_core::ir::Lit;
use flick_core::ir::memory::{
    Block, CField, CStructField, CStructForm, CStructLayout, Exit, Function, Global, Instruction,
    Name, Operation, Program, ValueRep,
};
use flick_core::opt::perceus;
use flick_vm_core::{Heap, next_execution_id};
use flick_vm_stdlib::HostMode;

use crate as engine;
use crate::flat_cold_boundary::{export_outcome_preserving_error, new_flat_heap_like};
use crate::machine::Machine;
use crate::opcode::PrepareOpts;

fn let_op(binding: u32, value: Operation) -> Instruction {
    Instruction::Let { binding, value }
}

fn layout(form: CStructForm, fields: &[(u32, CField)]) -> CStructLayout {
    CStructLayout {
        form,
        size: 16,
        align: 8,
        fields: fields
            .iter()
            .map(|&(offset, ty)| CStructField { offset, ty })
            .collect(),
    }
}

/// The outcome, shown before it is released, and the C structs allocated.
fn run(main: &Function, c_structs: Vec<CStructLayout>, opts: PrepareOpts) -> (String, usize) {
    let entry = Name::new("App", "main");
    let program = Program {
        functions: BTreeMap::from([(0, perceus::insert(main).expect("valid main"))]),
        globals: vec![Global {
            name: entry.clone(),
            initializer: 0,
        }],
        c_structs,
        ..Program::default()
    };
    let prepared = engine::prepare_with_opts(&program, &entry, None, opts).expect("prepare");
    let mut heap = Heap::new();
    let mut flat = new_flat_heap_like(&heap);
    let mut machine = Machine::new(
        &mut flat,
        &prepared,
        next_execution_id(),
        Vec::new(),
        100_000,
        HostMode::Deterministic,
        Vec::new(),
        false,
    );
    let result = machine.start_entry().and_then(|()| machine.run());
    let outcome = machine.finish(result);
    let c_structs = flat.flat_stats().c_structs_allocated;
    let outcome = export_outcome_preserving_error(&mut flat, &mut heap, outcome);
    let shown = format!("{outcome:?}");
    flat.finish().expect("zero flat leaks");
    outcome.release(&mut heap).expect("release");
    heap.finish().expect("zero cold leaks");
    (shown, c_structs)
}

#[test]
fn construct_and_record_with_a_c_struct_rep_build_c_objects_read_by_field() {
    let vec2 = layout(
        CStructForm::Tagged {
            tag: "App.Vec2".into(),
        },
        &[(0, CField::Float64), (8, CField::Int64)],
    );
    let main = Function {
        params: vec![],
        body: Block {
            instructions: vec![
                let_op(0, Operation::Literal(Lit::Float(1.5))),
                let_op(1, Operation::Literal(Lit::Int64(-9_000_000_000))),
                let_op(
                    2,
                    Operation::Construct {
                        tag: "App.Vec2".into(),
                        fields: vec![0, 1],
                        rep: ValueRep::CStruct(0),
                        layout: None,
                    },
                ),
                let_op(
                    3,
                    Operation::Project {
                        object: 2,
                        field: 1,
                        rep: ValueRep::CStruct(0),
                    },
                ),
            ],
            exit: Exit::Return(3),
        },
    };
    let (outcome, c_structs) = run(&main, vec![vec2.clone()], PrepareOpts::base());
    assert_eq!(outcome, "Returned(Int64(-9000000000))");
    assert_eq!(c_structs, 1);

    // optimised, a constant struct comes from the pool, still in C layout
    let mut escaping = main;
    escaping.body.instructions.truncate(3);
    escaping.body.exit = Exit::Return(2);
    let (outcome, c_structs) = run(&escaping, vec![vec2], PrepareOpts::all());
    assert!(outcome.starts_with("Returned(Object"), "{outcome}");
    assert_eq!(c_structs, 1);

    let flat_record = layout(
        CStructForm::Record {
            name: "App.Flat".into(),
            labels: vec!["a".into(), "b".into()],
        },
        &[(0, CField::Int32), (8, CField::Float64)],
    );
    let main = Function {
        params: vec![],
        body: Block {
            instructions: vec![
                let_op(0, Operation::Literal(Lit::Int(7))),
                let_op(1, Operation::Literal(Lit::Float(0.25))),
                let_op(
                    2,
                    Operation::Record {
                        fields: vec![("a".into(), 0), ("b".into(), 1)],
                        rep: ValueRep::CStruct(0),
                    },
                ),
                let_op(
                    3,
                    Operation::Field {
                        object: 2,
                        field: "a".into(),
                    },
                ),
            ],
            exit: Exit::Return(3),
        },
    };
    let (outcome, c_structs) = run(&main, vec![flat_record], PrepareOpts::base());
    assert_eq!(outcome, "Returned(Int(7))");
    assert_eq!(c_structs, 1);
}
