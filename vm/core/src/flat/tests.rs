use std::mem::size_of;

use super::*;
use crate::LimitKind;
use crate::heap::{Error, Heap, Value};

#[test]
fn flat_val_size_is_at_most_8_bytes() {
    assert!(size_of::<FlatVal>() <= 8);
    assert!(size_of::<FlatVal>() <= 16);
}

#[test]
fn scalars_and_boxed_64bit_numbers_roundtrip() {
    let mut flat = FlatHeap::new();
    let v_unit = FlatVal::UNIT;
    let v_bool = FlatVal::from_bool(true);
    let int_val = FlatVal::from_int(-12345);
    let flt_val = flat.from_float(3.25);
    let v_nan = flat.from_float(f64::from_bits(0xFFFF_0000_0000_0001));
    let boxed_signed = flat.from_int64(i64::MIN + 7);
    let boxed_unsigned = flat.from_uint64(u64::MAX - 9);

    assert!(v_unit.is_unit());
    assert_eq!(v_bool.as_bool(), Some(true));
    assert_eq!(int_val.as_int(), Some(-12345));
    assert!((flat.as_float(flt_val).expect("float") - 3.25).abs() < f64::EPSILON);
    assert!(flt_val.is_unboxed_float());
    assert!(!v_nan.is_unboxed_float());
    assert_eq!(
        flat.as_float(v_nan).expect("nan bits").to_bits(),
        0xFFFF_0000_0000_0001
    );
    assert_eq!(flat.as_int64(boxed_signed).expect("i64"), i64::MIN + 7);
    assert_eq!(flat.as_uint64(boxed_unsigned).expect("u64"), u64::MAX - 9);
    assert_eq!(flat.stats().live_objects, 3);
    assert_eq!(
        flat.block_bytes(boxed_signed.ptr_word_idx().expect("ptr")),
        16
    );
    assert_eq!(
        flat.block_bytes(boxed_unsigned.ptr_word_idx().expect("ptr")),
        16
    );

    flat.drop_values(vec![v_nan, boxed_signed, boxed_unsigned])
        .expect("drop");
    let stats = flat.finish().expect("finish");
    assert_eq!(stats.live_objects, 0);
    assert_eq!(stats.allocations, stats.frees);
}

#[test]
fn construct_match_field_have_zero_string_allocs() {
    let mut flat = FlatHeap::new();
    let tag_pair = intern_tag("Pair");
    let f_x = intern_field("x");
    let f_y = intern_field("y");
    let shape = intern_shape(&[f_x, f_y]);

    let before = flat.flat_stats().string_allocations;
    for i in 0..1000 {
        let rec =
            flat.alloc_record_shaped(shape, &[FlatVal::from_int(i), FlatVal::from_int(i + 1)]);
        let mut cache = 0u64;
        let x = flat
            .record_field_by_id(rec, f_x, Some(&mut cache))
            .expect("field x");
        let y = flat
            .record_field_by_id(rec, f_y, Some(&mut cache))
            .expect("field y");
        let pair = flat.construct_tagged(tag_pair, 2, &[x, y]);
        let ptr = flat.match_tagged_fast(pair, tag_pair, 2).expect("match");
        assert_eq!(
            FlatVal::from_raw(flat.words[ptr as usize + HEADER_WORDS]).as_int(),
            Some(i)
        );
        let p0 = flat.project(pair, 0).expect("project 0");
        assert_eq!(p0.as_int(), Some(i));
        flat.drop_values(vec![rec, pair]).expect("drop rec/pair");
    }
    assert_eq!(flat.flat_stats().string_allocations, before);
    flat.finish().expect("finish");
}

#[test]
fn cold_marshal_roundtrip_zero_leaks() {
    use crate::heap::Data;
    let mut cold = Heap::new();
    let r = cold.allocate_record(vec![
        ("a".into(), Value::Int(10)),
        ("b".into(), Value::Int64(1_000_000_000_000)),
    ]);
    let s = cold.allocate(Data::String("hello".into()));
    let tup = cold.construct("$tuple", vec![r, s]).expect("construct");

    let mut flat = FlatHeap::new();
    let mut in_st = MarshalInState::default();
    let fv = import_value(&cold, &mut flat, &tup, &mut in_st).expect("import");

    let mut out_st = MarshalOutState::default();
    let back = export_value(&flat, &mut cold, fv, &mut out_st).expect("export");

    flat.drop_val(fv).expect("drop fv");
    flat.finish().expect("flat finish");
    cold.drop_values(vec![tup, back]).expect("cold drop");
    cold.finish().expect("cold finish");
}

#[test]
fn reuse_tagged_record_and_local_array_work_with_zero_leaks() {
    use flick_core::ir::memory::LocalArrayIntrinsic;
    let mut flat = FlatHeap::new();
    let tag_node = intern_tag("Node");
    let n1 = flat.construct_tagged(tag_node, 2, &[FlatVal::from_int(1), FlatVal::from_int(2)]);
    let tok = flat.drop_reuse(n1).expect("drop_reuse");
    assert!(!tok.is_reuse_null());
    let n2 = flat
        .reuse_tagged(
            tok,
            tag_node,
            2,
            &[FlatVal::from_int(3), FlatVal::from_int(4)],
        )
        .expect("reuse_tagged");
    assert_eq!(flat.project(n2, 0).expect("proj 0").as_int(), Some(3));
    assert_eq!(flat.project(n2, 1).expect("proj 1").as_int(), Some(4));

    let arr = flat
        .local_array_op(
            0,
            LocalArrayIntrinsic::Make,
            &[FlatVal::from_int(3), FlatVal::from_int(9)],
        )
        .expect("array make");
    assert_eq!(
        flat.local_array_op(0, LocalArrayIntrinsic::Length, &[arr])
            .expect("array length")
            .as_int(),
        Some(3)
    );
    let arr = flat
        .local_array_op(
            0,
            LocalArrayIntrinsic::Store,
            &[arr, FlatVal::from_int(1), FlatVal::from_int(42)],
        )
        .expect("array store");
    // drop original alias consumed by Store rc=1 reuse (rc was bumped so Store returns arr; drop once)
    flat.drop_val(arr).expect("drop reused alias");
    assert_eq!(
        flat.local_array_op(0, LocalArrayIntrinsic::Load, &[arr, FlatVal::from_int(1)])
            .expect("array load")
            .as_int(),
        Some(42)
    );
    flat.drop_values(vec![n2, arr]).expect("drop values");
    let stats = flat.finish().expect("finish");
    assert!(stats.reuses >= 2);
}

#[test]
fn a_reused_cell_releases_its_old_fields_and_a_refused_one_keeps_the_new() {
    let mut flat = FlatHeap::new();
    let node = intern_tag("Node");
    let old = flat.from_int64(1);
    let cell = flat.construct_tagged(node, 2, &[old, FlatVal::from_int(2)]);
    let mut values = vec![flat.from_int64(3), FlatVal::from_int(4)];
    let reused = flat
        .reuse_with_dicts_and_layout(cell, node, &mut values, 2, None)
        .expect("reuse");
    assert_eq!(reused.ptr_word_idx(), cell.ptr_word_idx());
    assert!(values.is_empty());
    let first = flat.project(reused, 0).expect("first field");
    assert_eq!(flat.as_int64(first), Ok(3));
    flat.drop_val(first).expect("drop first field");

    // a value that is no constructor field: everything goes back to the caller
    let token = flat.drop_reuse(reused).expect("token");
    let mut values = vec![flat.from_int64(5), FlatVal::reuse_null()];
    assert_eq!(
        flat.reuse_with_dicts_and_layout(token, node, &mut values, 2, None),
        Err(Error::ReuseTokenEscape)
    );
    assert_eq!(values.pop(), Some(token));
    flat.drop_values(values).expect("drop values");
    flat.drop_val(token).expect("drop token");
    let stats = flat.finish().expect("nothing left");
    assert_eq!(stats.reuses, 1);
}

#[cfg(debug_assertions)]
#[test]
fn debug_generation_check_catches_stale_ptr() {
    let mut flat = FlatHeap::new();
    let a = flat.from_int64(11);
    flat.drop_val(a).expect("drop a");
    let b = flat.from_int64(22);
    assert!(flat.check_ptr(a).is_err());
    flat.drop_val(b).expect("drop b");
    flat.finish().expect("finish");
}

#[test]
fn pattern_ptr_helper_clamps_gen14_across_16k_boundary() {
    use super::patterns_checks::FlatHeapPatExt;

    let mut flat = FlatHeap::new();
    for i in 0..16_400_i64 {
        let v = flat.from_int64(i);
        let ptr = v.ptr_word_idx().expect("boxed i64 ptr");
        let pat_ptr = FlatHeapPatExt::id_to_ptr(&flat, ptr);
        assert_eq!(flat.check_ptr(pat_ptr), Ok(ptr));
        flat.drop_val(v).expect("drop boxed i64");
    }
    flat.finish().expect("finish");
}

#[test]
fn queue_marshal_roundtrip_preserves_flat_identity() {
    use std::mem;

    use super::cold::FlatQueueState;
    use crate::QueueStrategy;
    let mut flat = FlatHeap::new();
    let q = flat
        .alloc_queue(FlatQueueState::new(
            None,
            QueueStrategy::Suspend,
            FlatVal::UNIT,
        ))
        .expect("alloc_queue");
    let mut cold = Heap::new();
    let mut out_st = MarshalOutState::default();
    let cold_q = export_value(&flat, &mut cold, q, &mut out_st).expect("export");
    let mut in_st = MarshalInState {
        seen: mem::take(&mut out_st.reverse_seen),
    };
    let back = import_value(&cold, &mut flat, &cold_q, &mut in_st).expect("import");
    assert_eq!(back.raw(), q.raw());
    flat.drop_values(vec![q, back]).expect("drop flat");
    flat.finish().expect("flat finish");
    cold.drop_value(cold_q).expect("drop cold");
    out_st.drain_owned(&mut cold).expect("drain");
    cold.finish().expect("cold finish");
}

#[test]
fn inspect_seq_preserves_list_slice_bounds() {
    use super::ops_kernel_lazy::{FlatSeqKind, FlatSeqNext};
    let mut flat = FlatHeap::new();
    let backing = flat.construct_tagged(
        TAG_LIST,
        3,
        &[
            FlatVal::from_int(10),
            FlatVal::from_int(20),
            FlatVal::from_int(30),
        ],
    );
    let slice = flat.alloc_list_slice(backing, 1, 1);
    let FlatSeqKind::ListBacking(kept) = flat.inspect_seq(1, slice).expect("inspect") else {
        panic!("expected list backing");
    };
    let (b, off, len) = flat.list_view(kept).expect("view");
    assert_eq!(off, 1);
    assert_eq!(len, 1);
    let backing_copy = flat.dup_id(b).expect("dup");
    let (_, iter) = flat.alloc_list_iter(1, backing_copy, off, off + len);
    assert_eq!(
        match flat.advance_iter(1, iter).expect("next 0") {
            FlatSeqNext::Element(v) => v.as_int(),
            _ => None,
        },
        Some(20)
    );
    assert!(matches!(
        flat.advance_iter(1, iter).expect("next 1"),
        FlatSeqNext::Exhausted
    ));
    flat.close_iter(1, iter).expect("close");
    flat.drop_values(vec![slice, kept, iter]).expect("drop");
    flat.finish().expect("finish");
}

#[test]
fn cause_reason_marshal_roundtrip_preserves_data_kind() {
    use crate::causes::StoredReason;
    use crate::heap::{Data, Heap};

    let mut cold = Heap::new();
    let cold_reason = cold.allocate(Data::CauseReason(StoredReason::Interrupt {
        fiber_id: Some(7),
    }));
    let mut flat = FlatHeap::new();
    let mut in_st = MarshalInState::default();
    let flat_reason = import_value(&cold, &mut flat, &cold_reason, &mut in_st).expect("import");
    let mut out_st = MarshalOutState::default();
    let exported = export_value(&flat, &mut cold, flat_reason, &mut out_st).expect("export");
    let obj_id = exported.object_id().expect("cause reason object");
    assert!(matches!(
        cold.object(obj_id).expect("obj").data,
        Data::CauseReason(StoredReason::Interrupt { fiber_id: Some(7) })
    ));
    flat.drop_val(flat_reason).expect("drop flat");
    flat.finish().expect("flat finish");
    cold.drop_values(vec![cold_reason, exported])
        .expect("drop cold");
    out_st.drain_owned(&mut cold).expect("drain");
    cold.finish().expect("cold finish");
}

#[test]
fn join_causes_dedups_equivalent_reasons_and_interrupts() {
    use super::interners::intern_tag;
    use super::ops_runtime::FlatReason;

    let mut flat = FlatHeap::new();
    let tag_a = intern_tag("A");
    let p1 = flat.construct_tagged(
        tag_a,
        1,
        &[FlatVal::try_from_float(1.0).expect("unboxed float")],
    );
    let p2 = flat.construct_tagged(
        tag_a,
        1,
        &[FlatVal::try_from_float(1.0).expect("unboxed float")],
    );
    let mut fuel = 100;
    let c1 = flat
        .cause(
            &[
                FlatReason::Fail(p1),
                FlatReason::Interrupt { fiber_id: Some(3) },
            ],
            &mut fuel,
        )
        .expect("c1");
    let c2 = flat
        .cause(
            &[
                FlatReason::Fail(p2),
                FlatReason::Interrupt { fiber_id: Some(3) },
            ],
            &mut fuel,
        )
        .expect("c2");
    let joined = flat.join_causes(&c1, &c2, &mut fuel).expect("join");
    assert_eq!(flat.cause_reasons(&joined).expect("reasons").len(), 2);
    let stripped = flat
        .strip_fail_and_add_interrupt(Some(&joined), Some(3), &mut fuel)
        .expect("strip");
    assert_eq!(flat.cause_reasons(&stripped).expect("stripped").len(), 1);
    flat.drop_values(vec![
        p1,
        p2,
        c1.into_val(),
        c2.into_val(),
        joined.into_val(),
        stripped.into_val(),
    ])
    .expect("drop");
    flat.finish().expect("finish");
}

#[test]
fn owner_roundtrips_without_truncation_past_14_bits() {
    use crate::heap::{Heap, OwnerHandle, Value};

    let mut flat = FlatHeap::new();
    let high_exec = 0x12_3456;
    let high_idx = 0x10_0005;
    let owned = flat.pack_owner(high_exec, high_idx);
    assert_eq!(flat.verify_owner(owned), Ok((high_exec, high_idx)));

    let other_heap = flat.identity() + 16383;
    let foreign = flat.pack_owner_for(other_heap, high_exec, 0);
    assert!(flat.verify_owner(foreign).is_err());

    let mut cold = Heap::new();
    while u64::try_from(cold.identity) == Ok(flat.identity()) {
        let _ = cold.finish();
        cold = Heap::new();
    }
    let mut out_st = MarshalOutState::default();
    let cold_owned = export_value(&flat, &mut cold, owned, &mut out_st).expect("export local");
    assert_eq!(
        cold_owned,
        Value::Owner(OwnerHandle::from_raw(cold.identity, high_exec, high_idx))
    );
    let cold_foreign =
        export_value(&flat, &mut cold, foreign, &mut out_st).expect("export foreign");
    assert_eq!(
        cold_foreign,
        Value::Owner(OwnerHandle::from_raw(
            usize::try_from(other_heap).unwrap_or(0),
            high_exec,
            0
        ))
    );
    let mut in_st = MarshalInState::default();
    let reimported_local =
        import_value(&cold, &mut flat, &cold_owned, &mut in_st).expect("reimport local");
    assert_eq!(
        flat.verify_owner(reimported_local),
        Ok((high_exec, high_idx))
    );

    let colliding_foreign = Value::Owner(OwnerHandle::from_raw(
        usize::try_from(flat.identity()).unwrap_or(0),
        high_exec,
        0,
    ));
    let imported_collision =
        import_value(&cold, &mut flat, &colliding_foreign, &mut in_st).expect("import collision");
    assert_eq!(
        flat.verify_owner(imported_collision),
        Err(crate::Error::ForeignOwner)
    );

    let reimported = import_value(&cold, &mut flat, &cold_foreign, &mut in_st).expect("reimport");
    assert!(flat.verify_owner(reimported).is_err());
    flat.finish().expect("flat finish");
    out_st.drain_owned(&mut cold).expect("drain");
    cold.finish().expect("cold finish");
}

#[test]
fn large_closure_high_execution_marshal_roundtrips() {
    use crate::heap::{Data, Heap};

    let mut flat = FlatHeap::new();
    let high_exec = 0x2_0001;
    let closure = flat.alloc_closure(high_exec, 42, &[FlatVal::from_int(7)]);
    let mut cold = Heap::new();
    let mut out_st = MarshalOutState::default();
    let exported = export_value(&flat, &mut cold, closure, &mut out_st).expect("export closure");
    let obj_id = exported.object_id().expect("closure object");
    match &cold.object(obj_id).expect("obj").data {
        Data::Closure {
            execution,
            code,
            captures,
        } => {
            assert_eq!(*execution, high_exec);
            assert_eq!(*code, 42);
            assert_eq!(captures.len(), 1);
        }
        other => panic!("expected Data::Closure, got {other:?}"),
    }
    let mut in_st = MarshalInState::default();
    let reimported = import_value(&cold, &mut flat, &exported, &mut in_st).expect("reimport");
    assert_eq!(flat.closure_meta(reimported), Ok((high_exec, 42)));
    flat.drop_values(vec![closure, reimported])
        .expect("drop flat");
    flat.finish().expect("flat finish");
    cold.drop_value(exported).expect("drop cold");
    out_st.drain_owned(&mut cold).expect("drain");
    cold.finish().expect("cold finish");
}

#[test]
fn the_largest_objects_do_not_run_into_the_next() {
    for count in 65_532..=65_535_i32 {
        let mut flat = FlatHeap::new();
        let items: Vec<_> = (0..count).map(FlatVal::from_int).collect();
        let list = flat.construct_tagged_boxed(TAG_LIST, items.len(), &items);
        let closure = flat.alloc_closure(0, 0, &items);
        let aggregate = flat.alloc_aggregate(TAG_LIST, items.len(), &items);
        let next = flat.construct_tagged_boxed(TAG_SOME, 1, &[FlatVal::from_int(7)]);

        for object in [list, aggregate] {
            let item = flat.project(object, items.len() - 1).expect("an item");
            assert_eq!(item.as_int(), Some(count - 1), "{count}");
        }
        assert_eq!(flat.project(next, 0).expect("a field").as_int(), Some(7));
        flat.drop_values(vec![list, closure, aggregate, next])
            .expect("drop");
        flat.finish().expect("no leaks");
    }
}

#[test]
fn lists_are_equal_by_their_items() {
    let mut flat = FlatHeap::new();
    let items = [1, 2, 3].map(FlatVal::from_int);
    let list = flat.alloc_list(&items);
    let same = flat.alloc_list(&items);
    let shorter = flat.alloc_list(&items[..2]);
    let backing = flat.alloc_list(&[0, 1, 2, 3].map(FlatVal::from_int));
    let slice = flat.alloc_list_slice(backing, 1, 3);
    let tuple = flat.construct_tagged(TAG_TUPLE, 3, &items);

    for (other, expected) in [
        (same, true),
        (slice, true),
        (shorter, false),
        (tuple, false),
    ] {
        for (left, right) in [(list, other), (other, list)] {
            assert_eq!(flat.structural_equal(left, right), Ok(expected));
        }
    }
    flat.drop_values(vec![list, same, shorter, slice, tuple])
        .expect("drop");
    flat.finish().expect("no leaks");
}

#[test]
fn a_long_list_gives_its_block_to_nothing_smaller() {
    let mut heap = FlatHeap::new();
    let items: Vec<_> = (0..100_000).map(|n| heap.from_int64(n)).collect();
    let list = heap.construct_tagged(TAG_LIST, items.len(), &items);
    heap.set_drop_budget(Some(1_000));
    assert!(heap.drop_reuse(list).expect("drop").is_reuse_null());
    // the items go in slices, the last ones too
    let mut freed = 0;
    loop {
        let now = heap.stats().frees;
        assert!(now - freed <= 1_000, "{} at once", now - freed);
        freed = now;
        if !heap.has_pending_drops() {
            break;
        }
        heap.drain_drops(1_000).expect("drain");
    }
    heap.finish().expect("no leaks");
}

#[test]
fn a_list_that_no_memory_is_left_for_is_an_error() {
    let mut heap = FlatHeap::new();
    let error = heap
        .reserve_growth_bytes(usize::MAX - 7)
        .expect_err("too much");
    assert!(matches!(error, Error::LimitExceeded(LimitKind::HeapMemory)));
    assert!(heap.reserve_growth_bytes(1 << 20).is_ok());
}
