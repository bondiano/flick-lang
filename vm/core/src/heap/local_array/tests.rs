use super::{Array, Data, Error, Heap, LimitKind, Value, value_inline_bytes};

fn apply(
    heap: &mut Heap,
    roots: &mut Vec<Value>,
    op: Array,
    mut args: Vec<Value>,
) -> Result<Value, Error> {
    let result = heap.local_array(1, roots, op, &mut args, &mut 100_000);
    heap.drop_values(args).expect("staged tokens");
    result
}

#[test]
fn stores_transfer_one_token_and_leave_snapshots_owned() {
    let mut heap = Heap::new();
    let mut roots = vec![];
    let item = heap
        .construct("item", vec![])
        .expect("valid array operation");
    let args = vec![Value::Int(1024), heap.dup(&item).expect("retain element")];
    let handle = apply(&mut heap, &mut roots, Array::Make, args).expect("valid array operation");
    assert_eq!(heap.reference_count(&item).expect("live element"), 1025);
    let list = apply(
        &mut heap,
        &mut roots,
        Array::ToList,
        vec![handle.representation()],
    )
    .expect("valid array operation");
    assert_eq!(heap.reference_count(&item).expect("live element"), 2049);
    let before = heap.stats();
    for index in 0..1024 {
        let args = vec![handle.representation(), Value::Int(index), Value::Unit];
        assert_eq!(
            apply(&mut heap, &mut roots, Array::Store, args),
            Ok(Value::Unit)
        );
    }
    let after = heap.stats();
    assert_eq!(after.allocations, before.allocations);
    assert_eq!(after.dups, before.dups);
    assert_eq!(after.drops - before.drops, 1024);
    assert_eq!(heap.reference_count(&item).expect("live element"), 1025);
    heap.drop_value(list).expect("release snapshot");
    assert_eq!(heap.reference_count(&item).expect("live element"), 1);
    heap.drop_value(item).expect("release element");
    heap.drop_values(roots).expect("release roots");
    heap.finish().expect("all tokens released");
}

#[test]
fn from_list_copies_only_the_visible_slice() {
    let mut heap = Heap::new();
    let mut roots = vec![];
    let backing = heap
        .construct("$list", vec![Value::Int(0), Value::Int(1), Value::Int(2)])
        .expect("valid array operation");
    let slice = heap.allocate(Data::ListSlice {
        backing,
        offset: 1,
        len: 1,
    });
    let handle =
        apply(&mut heap, &mut roots, Array::FromList, vec![slice]).expect("valid array operation");
    assert_eq!(heap.stats().live_objects, 1);
    for index in [-1, 1] {
        let args = vec![handle.representation(), Value::Int(index), Value::Int(40)];
        assert!(matches!(
            apply(&mut heap, &mut roots, Array::Store, args),
            Err(Error::RangeError(_))
        ));
    }
    assert_eq!(
        apply(
            &mut heap,
            &mut roots,
            Array::Load,
            vec![handle.representation(), Value::Int(0)]
        ),
        Ok(Value::Int(1))
    );
    assert_eq!(
        heap.local_array(2, &mut roots, Array::Length, &mut [handle], &mut 1),
        Err(Error::ForeignCell)
    );
    heap.drop_values(roots).expect("release roots");
    heap.finish().expect("all tokens released");
}

#[test]
fn refused_growth_and_exhaustion_preserve_the_array() {
    let mut heap = Heap::new();
    let mut roots = vec![];
    let mut args = [Value::Int(1), Value::Unit];
    assert_eq!(
        heap.local_array(1, &mut roots, Array::Make, &mut args, &mut 0),
        Err(Error::OutOfFuel)
    );
    assert!(roots.is_empty());
    let handle =
        apply(&mut heap, &mut roots, Array::Make, Vec::from(args)).expect("valid array operation");
    let baseline = heap.live_bytes();
    let large = heap
        .construct_aggregate("pair", vec![Value::Int(1), Value::Int(2)])
        .expect("valid array operation");
    let growth = value_inline_bytes(&large) - value_inline_bytes(&Value::Unit);
    let mut store = [handle.representation(), Value::Int(0), large];
    heap.set_byte_limit(Some(baseline + growth - 1));
    assert_eq!(
        heap.local_array(1, &mut roots, Array::Store, &mut store, &mut 0),
        Err(Error::LimitExceeded(LimitKind::HeapMemory))
    );
    assert_eq!(heap.live_bytes(), baseline);
    heap.clear_byte_limit_exceeded();
    heap.set_byte_limit(Some(baseline + growth));
    heap.local_array(1, &mut roots, Array::Store, &mut store, &mut 0)
        .expect("valid array operation");
    assert_eq!(store[2], Value::Unit);
    assert_eq!(heap.live_bytes(), baseline + growth);
    apply(
        &mut heap,
        &mut roots,
        Array::Store,
        vec![handle, Value::Int(0), Value::Unit],
    )
    .expect("valid array operation");
    assert_eq!(heap.live_bytes(), baseline);
    heap.drop_values(roots).expect("release roots");
    heap.finish().expect("all tokens released");
}

#[test]
fn nested_handles_are_shallow_and_do_not_own_their_roots() {
    let mut heap = Heap::new();
    let mut roots = vec![];
    let inner = apply(
        &mut heap,
        &mut roots,
        Array::Make,
        vec![Value::Int(1), Value::Int(2)],
    )
    .expect("inner array");
    let outer = apply(
        &mut heap,
        &mut roots,
        Array::Make,
        vec![Value::Int(2), inner.representation()],
    )
    .expect("outer array");
    let snapshot =
        apply(&mut heap, &mut roots, Array::ToList, vec![outer]).expect("shallow snapshot");
    let alias = heap
        .field(&snapshot, 1)
        .expect("second slot")
        .representation();
    apply(
        &mut heap,
        &mut roots,
        Array::Store,
        vec![inner.representation(), Value::Int(0), Value::Int(5)],
    )
    .expect("write through original");
    assert_eq!(
        apply(
            &mut heap,
            &mut roots,
            Array::Load,
            vec![alias, Value::Int(0)]
        ),
        Ok(Value::Int(5))
    );
    heap.drop_value(snapshot).expect("release list");
    heap.drop_values(roots).expect("release roots");
    assert!(apply(&mut heap, &mut vec![], Array::Length, vec![inner]).is_err());
    heap.finish().expect("all tokens released");
}

#[test]
fn execution_handles_cannot_be_serialized_and_failed_snapshots_retain_nothing() {
    use crate::heap_snap::HeapSnapper;
    use flick_core::ir::memory::Name;

    let mut heap = Heap::new();
    let mut roots = vec![];
    let item = heap.construct("item", vec![]).expect("heap item");
    let handle = apply(
        &mut heap,
        &mut roots,
        Array::Make,
        vec![Value::Int(3), item],
    )
    .expect("make");
    let mut image = HeapSnapper::new(&heap);
    let error = image
        .try_snapshot_root(&Name::new("App", "escaped"), &handle)
        .expect("serialization check")
        .expect_err("region-local handle");
    assert_eq!(error, "local array");
    assert!(image.finish().objects.is_empty());

    heap.set_byte_limit(Some(heap.live_bytes()));
    let before = heap.stats();
    let result = apply(&mut heap, &mut roots, Array::ToList, vec![handle]);
    assert_eq!(result, Err(Error::LimitExceeded(LimitKind::HeapMemory)));
    assert_eq!(heap.stats().dups, before.dups);
    heap.drop_values(roots).expect("release roots");
    heap.finish().expect("all tokens released");
}
