#![cfg(feature = "record-shapes")]

use std::slice;

use flick_core::ir::Lit;
use flick_core::ir::memory::{Intrinsic, RecordIntrinsic};
use flick_vm::record_shapes::{RecordReadCache, RecordShapeConfig};
use flick_vm::reference::{Error, Heap, LimitKind, Value};
use flick_vm::stdlib::{FuelCounter, eval_primitive};

fn shared(cache_transitions: bool) -> RecordShapeConfig {
    RecordShapeConfig::Shared {
        read_cache: RecordReadCache::Off,
        cache_transitions,
    }
}

fn edit(
    heap: &mut Heap,
    key: &str,
    addition: Option<i32>,
    base: &Value,
    fuel: &mut u64,
) -> Result<Value, Error> {
    let mut args = vec![heap.literal(&Lit::String(key.into()))?];
    let op = if let Some(value) = addition {
        args.push(Value::Int(value));
        Intrinsic::RecordExtend
    } else {
        Intrinsic::RecordRemove
    };
    args.push(heap.dup(base)?);
    let result = eval_primitive(heap, op, &args, &mut FuelCounter(fuel));
    for arg in args {
        heap.drop_value(arg)?;
    }
    result
}

fn keys(heap: &mut Heap, record: &Value, len: usize) -> Result<Vec<String>, Error> {
    let list = eval_primitive(
        heap,
        Intrinsic::Record(RecordIntrinsic::Keys),
        slice::from_ref(record),
        &mut FuelCounter(&mut 1000),
    )?;
    let mut keys = Vec::with_capacity(len);
    for index in 0..len {
        keys.push(heap.string(heap.field(&list, index)?)?.to_owned());
    }
    heap.drop_value(list)?;
    Ok(keys)
}

#[test]
fn repeated_edits_preserve_values_key_order_and_fuel_in_every_mode() -> Result<(), Error> {
    for config in [RecordShapeConfig::Named, shared(false), shared(true)] {
        let mut heap = Heap::with_record_shapes(config);
        let base = heap.record(vec![
            ("\u{e000}".into(), Value::Int(4)),
            ("10".into(), Value::Int(10)),
            ("\u{10000}".into(), Value::Int(3)),
            ("2".into(), Value::Int(2)),
        ])?;
        let expected = ["2", "10", "\u{10000}", "\u{e000}"];
        for value in [7, 11] {
            let mut fuel = 30;
            let added = edit(&mut heap, "3", Some(value), &base, &mut fuel)?;
            assert_eq!(fuel, 24);
            assert_eq!(
                keys(&mut heap, &added, 5)?,
                ["2", "3", "10", "\u{10000}", "\u{e000}"]
            );
            assert_eq!(heap.named_field(&added, "3"), Ok(&Value::Int(value)));
            let trimmed = edit(&mut heap, "3", None, &added, &mut fuel)?;
            assert_eq!(fuel, 18);
            assert_eq!(keys(&mut heap, &trimmed, 4)?, expected);
            assert_eq!(heap.named_field(&trimmed, "10"), Ok(&Value::Int(10)));
            assert_eq!(
                heap.named_field(&trimmed, "3"),
                Err(Error::MissingNamedField("3".into()))
            );
            heap.drop_value(added)?;
            heap.drop_value(trimmed)?;
        }
        let stats = heap.record_shape_stats();
        if config.cache_transitions() {
            assert_eq!(
                (stats.transition_cache_hits, stats.transition_cache_misses),
                (2, 2)
            );
            assert_eq!(stats.transition_cache_entries, 2);
            assert!(stats.transition_cache_bytes > 0);
        } else {
            assert_eq!(stats.transition_cache_bytes, 0);
        }
        let missing = edit(&mut heap, "missing", None, &base, &mut 30)?;
        assert_eq!(keys(&mut heap, &missing, 4)?, expected);
        assert_eq!(
            keys(&mut heap, &base, 4)?,
            ["\u{e000}", "10", "\u{10000}", "2"]
        );
        assert_eq!(
            edit(&mut heap, "2", Some(0), &base, &mut 0),
            Err(Error::DuplicateField("2".into()))
        );
        assert_eq!(
            edit(&mut heap, "3", Some(0), &base, &mut 0),
            Err(Error::OutOfFuel)
        );
        heap.drop_value(missing)?;
        heap.drop_value(base)?;
        heap.finish()?;
    }
    Ok(())
}

#[test]
fn failed_cached_allocation_releases_owned_children() -> Result<(), Error> {
    let mut heap = Heap::with_record_shapes(shared(true));
    let child = heap.literal(&Lit::String("child".into()))?;
    let label = heap.literal(&Lit::String("a".into()))?;
    let field = heap.dup(&child)?;
    let base = heap.record(vec![("b".into(), field)])?;
    let args = [label, Value::Int(1), base];
    let success = eval_primitive(
        &mut heap,
        Intrinsic::RecordExtend,
        &args,
        &mut FuelCounter(&mut 20),
    )?;
    heap.drop_value(success)?;
    let live_bytes = heap.live_bytes();
    heap.set_byte_limit(Some(live_bytes));
    assert_eq!(
        eval_primitive(
            &mut heap,
            Intrinsic::RecordExtend,
            &args,
            &mut FuelCounter(&mut 20)
        ),
        Err(Error::LimitExceeded(LimitKind::HeapMemory))
    );
    assert_eq!(heap.record_shape_stats().transition_cache_hits, 1);
    assert_eq!(heap.live_bytes(), live_bytes);
    assert_eq!(heap.reference_count(&child), Ok(2));
    for value in args {
        heap.drop_value(value)?;
    }
    heap.drop_value(child)?;
    heap.finish()?;
    Ok(())
}

#[test]
fn transition_cache_evicts_old_edits_and_skips_large_descriptors() -> Result<(), Error> {
    let mut heap = Heap::with_record_shapes(shared(true));
    let base = heap.record(vec![("x".into(), Value::Int(1))])?;
    for index in 0..64 {
        let result = edit(
            &mut heap,
            &format!("extra{index}"),
            Some(index),
            &base,
            &mut 20,
        )?;
        heap.drop_value(result)?;
    }
    let stats = heap.record_shape_stats();
    assert_eq!(stats.transition_cache_entries, 32);
    assert_eq!(stats.transition_cache_hits, 0);
    let latest = edit(&mut heap, "extra63", Some(2), &base, &mut 20)?;
    let oldest = edit(&mut heap, "extra0", Some(3), &base, &mut 20)?;
    assert_eq!(heap.record_shape_stats().transition_cache_hits, 1);
    for value in [latest, oldest] {
        heap.drop_value(value)?;
    }
    let long_key = "y".repeat(9000);
    for _ in 0..2 {
        let result = edit(&mut heap, &long_key, Some(4), &base, &mut 20)?;
        assert_eq!(heap.named_field(&result, &long_key), Ok(&Value::Int(4)));
        heap.drop_value(result)?;
    }
    assert_eq!(heap.record_shape_stats().transition_cache_hits, 1);
    assert_eq!(heap.record_shape_stats().transition_cache_entries, 32);
    heap.drop_value(base)?;
    heap.finish()?;
    Ok(())
}
