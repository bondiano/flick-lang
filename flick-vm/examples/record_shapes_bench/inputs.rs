//! Caller-supplied records and the standard-library add/remove workload.

use std::time::Instant;

use flick_core::ir::Lit;
use flick_core::ir::memory::Intrinsic;
use flick_vm::reference::{Error, Heap, Value};
use flick_vm::stdlib::{FuelCounter, eval_primitive};
use serde_json::{Value as Json, json};

use super::{Mode, Result, heap_stats};

pub(super) fn slot(width: usize, shape: usize) -> usize {
    (width / 2 + shape * (width / 2 + 1)) % width
}

// Within each shape the labels are already in canonical order, and all
// instances of a shape have independent values. The selected label moves
// as shapes change. Distinct layouts can place x in the same slot.
fn labels(width: usize, shape: usize) -> Vec<String> {
    let x = slot(width, shape);
    (0..width)
        .map(|column| {
            if column == x {
                "x".to_owned()
            } else {
                let prefix = if column < x { 'a' } else { 'z' };
                format!("{prefix}{shape:02}_{column:02}")
            }
        })
        .collect()
}

pub(super) fn expected(instance: usize) -> i32 {
    7 + 4 * i32::try_from(instance % 16).expect("instance modulo 16 fits in i32")
}

fn make_record(heap: &mut Heap, names: &[String], instance: usize) -> Result<Value> {
    let fields = names
        .iter()
        .enumerate()
        .map(|(i, label)| {
            let value = if label == "x" {
                expected(instance)
            } else {
                -i32::try_from(i + 1).expect("bounded width")
            };
            (label.clone(), Value::Int(value))
        })
        .collect();
    Ok(heap.record(fields)?)
}

pub(super) fn records(
    heap: &mut Heap,
    width: usize,
    shapes: usize,
    count: usize,
) -> Result<(Vec<Value>, u128)> {
    let names: Vec<_> = (0..shapes).map(|shape| labels(width, shape)).collect();
    let start = Instant::now();
    let rows = (0..count)
        .map(|i| make_record(heap, &names[i % shapes], i))
        .collect::<Result<_>>()?;
    Ok((rows, start.elapsed().as_nanos()))
}

pub(super) fn edit_sample(mode: Mode, width: usize, shapes: usize, count: usize) -> Result<Json> {
    if count < shapes {
        return Err("edits workload needs at least one instance per shape".into());
    }
    let mut heap = mode.heap();
    let (bases, create_ns) = records(&mut heap, width, shapes, count)?;
    let base_stats = heap_stats(&heap);
    let label = heap.literal(&Lit::String("new_field".to_owned()))?;
    let mut add_args = Vec::with_capacity(count);
    for base in bases {
        add_args.push([heap.dup(&label)?, Value::Int(1234), base]);
    }

    let mut fuel = u64::MAX;
    let mut added = Vec::with_capacity(count);
    let start = Instant::now();
    for args in &add_args {
        added.push(eval_primitive(
            &mut heap,
            Intrinsic::RecordExtend,
            args,
            &mut FuelCounter(&mut fuel),
        )?);
    }
    let add_ns = start.elapsed().as_nanos();
    let added_stats = heap_stats(&heap);
    let mut remove_args = Vec::with_capacity(count);
    for row in added {
        assert_eq!(heap.named_field(&row, "new_field")?, &Value::Int(1234));
        remove_args.push([heap.dup(&label)?, row]);
    }
    let mut restored = Vec::with_capacity(count);
    let start = Instant::now();
    for args in &remove_args {
        restored.push(eval_primitive(
            &mut heap,
            Intrinsic::RecordRemove,
            args,
            &mut FuelCounter(&mut fuel),
        )?);
    }
    let remove_ns = start.elapsed().as_nanos();
    let restored_stats = heap_stats(&heap);

    let mut checksum = 0i64;
    for (i, row) in restored.into_iter().enumerate() {
        let x = expected(i);
        assert_eq!(heap.named_field(&row, "x")?, &Value::Int(x));
        assert_eq!(heap.named_field(&add_args[i][2], "x")?, &Value::Int(x));
        assert!(matches!(
            heap.named_field(&row, "new_field"),
            Err(Error::MissingNamedField(_))
        ));
        checksum += i64::from(x);
        heap.drop_value(row)?;
    }
    for value in add_args
        .into_iter()
        .flatten()
        .chain(remove_args.into_iter().flatten())
    {
        heap.drop_value(value)?;
    }
    heap.drop_value(label)?;
    heap.finish()?;
    Ok(json!({
        "createNs": create_ns, "addNs": add_ns, "removeNs": remove_ns, "checksum": checksum,
        "basesLive": base_stats, "extendedLive": added_stats, "restoredLive": restored_stats,
        "afterRelease": heap_stats(&heap),
    }))
}
