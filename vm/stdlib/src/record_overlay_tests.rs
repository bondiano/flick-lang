use crate::{FuelCounter, eval_primitive};
use flick_core::ir::Lit;
use flick_core::ir::memory::Intrinsic;
#[cfg(feature = "record-shapes")]
use flick_vm_core::record_shapes::RecordReadCache;
use flick_vm_core::record_shapes::RecordShapeConfig;

use flick_vm_core::heap::record_update;
use flick_vm_core::{Data, Error, Heap, Value};

fn policies() -> Vec<RecordShapeConfig> {
    let policies = vec![RecordShapeConfig::Named];
    #[cfg(feature = "record-shapes")]
    let policies = {
        let mut policies = policies;
        for read_cache in [
            RecordReadCache::Off,
            RecordReadCache::Mono,
            RecordReadCache::Poly,
        ] {
            for cache_transitions in [false, true] {
                policies.push(RecordShapeConfig::Shared {
                    read_cache,
                    cache_transitions,
                });
            }
        }
        policies
    };
    policies
}

fn overlay(heap: &mut Heap, args: &[Value], fuel: &mut u64) -> Result<Value, Error> {
    eval_primitive(heap, Intrinsic::RecordOverlay, args, &mut FuelCounter(fuel))
}

#[test]
fn overlay_keeps_right_bias_canonical_order_and_owned_children_in_every_storage_mode() {
    for policy in policies() {
        let mut heap = Heap::with_record_shapes(policy);
        let retained = heap.record(vec![]).expect("retained child");
        let overwritten = heap.record(vec![]).expect("overwritten child");
        let child = heap.dup(&retained).expect("left child ownership");
        let old = heap.dup(&overwritten).expect("left overwritten ownership");
        let left = heap
            .record(vec![
                ("\u{e000}".into(), Value::Int(4)),
                ("x".into(), old),
                ("10".into(), Value::Int(10)),
                ("\u{10000}".into(), child),
            ])
            .expect("left record");
        let text = heap
            .literal(&Lit::String("right".into()))
            .expect("right string");
        let right = heap
            .record(vec![("x".into(), text), ("2".into(), Value::Bool(true))])
            .expect("right record");
        let args = [left, right];
        let result = overlay(&mut heap, &args, &mut 1000).expect("overlay");
        assert_ne!(result.object_id(), args[0].object_id());
        assert_ne!(result.object_id(), args[1].object_id());
        let Data::Record(fields) = &heap
            .object(result.object_id().expect("record token"))
            .expect("live record")
            .data
        else {
            panic!("record result");
        };
        let labels: Vec<_> = fields.iter().map(|(label, _)| label.as_str()).collect();
        assert_eq!(labels, ["2", "10", "x", "\u{10000}", "\u{e000}"]);
        assert_eq!(
            heap.string(heap.named_field(&result, "x").expect("winning field")),
            Ok("right")
        );
        assert_eq!(heap.reference_count(&retained), Ok(3));
        assert_eq!(heap.reference_count(&overwritten), Ok(2));
        assert_eq!(
            heap.named_field(&args[0], "x")
                .expect("original field")
                .object_id(),
            overwritten.object_id()
        );

        let alias = heap.dup(&result).expect("share overlay result");
        let mut operands = vec![result, Value::Bool(false)];
        let changed =
            record_update::update_labels(&mut heap, &mut operands, &["x".into()], &mut 1000)
                .expect("copy-on-write update");
        assert_ne!(changed.object_id(), alias.object_id());
        assert_eq!(heap.named_field(&changed, "x"), Ok(&Value::Bool(false)));
        assert_eq!(
            heap.string(heap.named_field(&alias, "x").expect("unchanged field")),
            Ok("right")
        );
        operands.extend([changed, alias, retained, overwritten]);
        operands.extend(args);
        heap.drop_values(operands)
            .expect("release every ownership token");
        assert_eq!(heap.record_shape_stats().descriptor_bytes, 0);
        heap.finish().expect("no leaked overlay or child");
    }
}

#[test]
fn overlay_failure_does_not_leak_children_in_every_storage_mode() {
    for policy in policies() {
        let mut heap = Heap::with_record_shapes(policy);
        let leaf = heap.record(vec![]).expect("child");
        let child = heap.dup(&leaf).expect("record child");
        let left = heap.record(vec![("child".into(), child)]).expect("left");
        let right = heap.record(vec![]).expect("right");
        let args = [left, right];
        assert_eq!(overlay(&mut heap, &args, &mut 0), Err(Error::OutOfFuel));
        heap.set_byte_limit(Some(heap.live_bytes()));
        assert!(overlay(&mut heap, &args, &mut 1000).is_err());
        assert_eq!(heap.reference_count(&leaf), Ok(2));
        heap.set_byte_limit(None);
        heap.drop_values(Vec::from(args)).expect("release inputs");
        heap.drop_value(leaf).expect("release child");
        assert_eq!(heap.record_shape_stats().descriptor_bytes, 0);
        heap.finish().expect("failure cleanup retains no child");
    }
}
