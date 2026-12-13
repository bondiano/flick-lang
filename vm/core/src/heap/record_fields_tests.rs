use std::mem::size_of;
use std::sync::{Arc, Weak};

use crate::record_shapes::{RecordReadCache, RecordShapeConfig};

use super::{Data, Error, Heap, LimitKind, RecordFields, RecordShape, Value, record_update};

fn shared_heap() -> Heap {
    Heap::with_record_shapes(RecordShapeConfig::Shared {
        read_cache: RecordReadCache::Off,
        cache_transitions: false,
    })
}

fn fields<'a>(heap: &'a Heap, record: &Value) -> &'a RecordFields {
    let object = heap
        .object(record.object_id().expect("record token"))
        .expect("live record");
    let Data::Record(fields) = &object.data else {
        panic!("expected record storage")
    };
    fields
}

#[test]
fn permutations_share_labels_and_keep_each_records_presentation_order() {
    let mut heap = shared_heap();
    let first = heap
        .record(vec![
            ("z".into(), Value::Int(90)),
            ("2".into(), Value::Int(7)),
            ("10".into(), Value::Int(80)),
        ])
        .expect("first record");
    let second = heap
        .record(vec![
            ("10".into(), Value::Int(11)),
            ("z".into(), Value::Int(12)),
            ("2".into(), Value::Int(13)),
        ])
        .expect("second record");
    let a = fields(&heap, &first);
    let b = fields(&heap, &second);
    let shape = a.shape().expect("shared labels");
    assert!(Arc::ptr_eq(shape, b.shape().expect("same label set")));
    assert_eq!(shape.labels(), ["2", "10", "z"]);
    assert_eq!(a.lookup_slot("10"), Some(1));
    assert_eq!(a.entry(0), (&"z".to_owned(), &Value::Int(90)));
    assert_eq!(b.entry(0), (&"10".to_owned(), &Value::Int(11)));
    assert_eq!(a.canonical_value(1), Some(&Value::Int(80)));
    assert_eq!(b.canonical_value(1), Some(&Value::Int(11)));
    assert_eq!(heap.record_shape_stats().descriptor_allocations, 1);
    heap.drop_values(vec![first, second])
        .expect("release both records");
    assert_eq!(heap.record_shape_stats().descriptor_bytes, 0);
    heap.finish().expect("all children released");
}

#[test]
fn shared_and_unique_updates_preserve_the_descriptor_order_and_field_ownership() {
    for shared_input in [false, true] {
        let mut heap = shared_heap();
        let base = heap
            .record(vec![
                ("z".into(), Value::Int(5)),
                ("a".into(), Value::Int(3)),
            ])
            .expect("base record");
        let alias = shared_input.then(|| heap.dup(&base).expect("alias"));
        let base_id = base.object_id();
        let shape_id = fields(&heap, &base).shape().expect("base shape").id();
        let replacement = heap.construct("Child", vec![]).expect("counted child");
        let mut operands = vec![base, replacement];
        let result =
            record_update::update_labels(&mut heap, &mut operands, &["z".to_owned()], &mut 1000)
                .expect("record update");
        assert_eq!(base_id == result.object_id(), !shared_input);
        let output = fields(&heap, &result);
        assert_eq!(output.shape().expect("output shape").id(), shape_id);
        assert_eq!(output.entry(0).0, "z");
        assert_eq!(output.entry(1), (&"a".to_owned(), &Value::Int(3)));
        let retained = heap
            .project_named(&result, "z")
            .expect("borrowed read owns the result");
        if let Some(alias) = alias {
            assert_eq!(heap.named_field(&alias, "z"), Ok(&Value::Int(5)));
            operands.push(alias);
        }
        operands.push(result);
        heap.drop_values(operands).expect("release records");
        assert_eq!(heap.reference_count(&retained), Ok(1));
        heap.drop_value(retained).expect("last field reference");
        heap.finish().expect("no leak");
    }
}

#[test]
fn churn_reclaims_labels_without_reusing_old_shape_ids() {
    let mut heap = shared_heap();
    let mut previous = 0;
    for id in 0..1024 {
        let record = heap
            .record(vec![(format!("field{id}"), Value::Int(id))])
            .expect("record");
        let shape = fields(&heap, &record).shape().expect("interned shape");
        assert!(shape.id() > previous);
        previous = shape.id();
        heap.drop_value(record).expect("retire record");
    }
    let stats = heap.record_shape_stats();
    assert_eq!(stats.descriptor_allocations, 1024);
    assert_eq!(stats.descriptor_bytes, 0, "weak entries retain no labels");
    let per_entry =
        size_of::<(u64, Weak<RecordShape>)>() + 2 * size_of::<usize>() + size_of::<RecordShape>();
    assert!(
        stats.interner_bytes < 128 * per_entry,
        "bounded weak metadata under churn: {stats:?}"
    );
    heap.finish().expect("no leak");
}

#[test]
fn shape_sharing_preserves_the_logical_heap_limit_and_failure_cleanup() {
    let mut named = Heap::new();
    let plain = named
        .record(vec![("x".into(), Value::Int(7))])
        .expect("plain record");
    let budget = named.live_bytes();
    named.drop_value(plain).expect("release baseline");
    let mut heap = shared_heap();
    heap.set_byte_limit(Some(budget));
    let first = heap
        .record(vec![("x".into(), Value::Int(7))])
        .expect("first record fits");
    assert_eq!(heap.live_bytes(), budget);
    assert_eq!(
        heap.record(vec![("x".into(), Value::Int(11))]),
        Err(Error::LimitExceeded(LimitKind::HeapMemory))
    );
    assert_eq!(heap.named_field(&first, "x"), Ok(&Value::Int(7)));
    heap.drop_value(first).expect("release remaining record");
    heap.finish().expect("limit failure did not leak");
}

#[test]
fn live_instance_storage_counts_shared_labels_once_across_records() {
    let labels = ["alpha", "beta", "delta", "omega"];
    let mut measurements = Vec::new();
    for mut heap in [Heap::new(), shared_heap()] {
        let mut records = Vec::new();
        for value in 0..16 {
            let entries = labels
                .iter()
                .map(|&name| (name.to_owned(), Value::Int(value)))
                .collect();
            records.push(heap.record(entries).expect("record"));
        }
        measurements.push(heap.record_shape_stats());
        heap.drop_values(records).expect("release all instances");
        assert_eq!(heap.record_shape_stats().record_storage_bytes, 0);
    }
    let plain = measurements[0];
    let shared = measurements[1];
    assert_eq!(plain.record_storage_buffers, 16 * (1 + labels.len()));
    assert_eq!(shared.record_storage_buffers, 16);
    assert_eq!(shared.descriptor_allocations, 1);
    assert!(
        shared.record_storage_bytes + shared.descriptor_bytes + shared.interner_bytes
            < plain.record_storage_bytes
    );
}
