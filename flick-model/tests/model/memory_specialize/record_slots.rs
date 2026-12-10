//! Record field selection from specialization through Tier 1 bytecode.

use flick_backend_support::specialize::SpecExprKind;
use flick_core::ir::memory::{Instruction, Operation};
use flick_vm::engine;
use flick_vm::reference::{Heap, Value};

use super::specialize_and_lower_source;

#[test]
fn specialized_record_field_keeps_its_slot_through_perceus_and_bytecode() {
    let source = r"
module Main exposing (main)

main : { a : Float; x : Float } -> Float
let main row = row.x
";
    let (specialized, program, entry) = specialize_and_lower_source(source, false);
    let main = &specialized.definitions[&specialized.roots[&("Main".into(), "main".into())]];
    let SpecExprKind::Lambda { body, .. } = &main.body.kind else {
        panic!(
            "expected the specialized accessor, got {:?}",
            main.body.kind
        );
    };
    let SpecExprKind::FieldOffset {
        label,
        index,
        offset,
        ..
    } = &body.kind
    else {
        panic!(
            "expected a statically known field offset, got {:?}",
            body.kind
        );
    };
    assert_eq!((label.as_str(), *index, *offset), ("x", 1, 8));
    let lowered_slot = program
        .functions
        .values()
        .flat_map(|f| &f.body.instructions)
        .find_map(|inst| match inst {
            Instruction::Let {
                value: Operation::FieldSlot { field, slot, .. },
                ..
            } if field == label => Some(*slot),
            _ => None,
        });
    assert_eq!(lowered_slot, Some(*index));

    let mut heap = Heap::new();
    let row = heap
        .record(vec![
            ("a".into(), Value::Float(91.0)),
            ("x".into(), Value::Float(7.0)),
        ])
        .expect("record");
    let value = engine::execute_program(&mut heap, &program, &entry, vec![row], 500)
        .expect("prepare specialized read")
        .expect("execute specialized read")
        .value;
    assert_eq!(value, Value::Float(7.0));
    heap.drop_value(value).expect("drop result");
    heap.finish().expect("all field and record tokens released");

    let open_source = r"
module Main exposing (main)

main : forall fields. { x : Float | fields } -> Float
let main row = row.x
";
    let (open, program, _) = specialize_and_lower_source(open_source, false);
    assert_eq!(open.stats.offset_field_reads, 0);
    assert_eq!(open.stats.label_field_reads, 1);
    let named_read = program
        .functions
        .values()
        .flat_map(|f| &f.body.instructions)
        .any(|inst| {
            matches!(
                inst, Instruction::Let { value: Operation::Field { field, .. }, .. } if field == "x"
            )
        });
    assert!(
        named_read,
        "the open accessor must retain its runtime label"
    );
}
