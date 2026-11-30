use super::*;

#[test]
fn overlay_is_right_biased_and_shallow_without_leaking() {
    let mut heap = Heap::new();
    let mut fuel = 1000;
    let leaf = heap.record(Vec::new()).expect("nested record");
    let shared = heap.dup(&leaf).expect("shared record");
    let left = heap
        .record(vec![("z".into(), shared), ("x".into(), Value::Int(1))])
        .expect("left");
    let text = heap.literal(&Lit::String("right".into())).expect("text");
    let right = heap
        .record(vec![("a".into(), Value::Bool(true)), ("x".into(), text)])
        .expect("right");
    let args = [left, right];
    let result = eval_prim(&mut heap, Intrinsic::RecordOverlay, &args, &mut fuel).expect("overlay");
    let x = heap.project_named(&result, "x").expect("winning field");
    assert_eq!(heap.string(&x).expect("string"), "right");
    assert_eq!(
        heap.named_field(&args[0], "x").expect("original"),
        &Value::Int(1)
    );
    assert_eq!(heap.reference_count(&leaf).expect("shared count"), 3);
    let labels = eval_prim(
        &mut heap,
        Intrinsic::RecordLabels,
        slice::from_ref(&result),
        &mut fuel,
    )
    .expect("labels");
    let names: Vec<_> = (0..3)
        .map(|index| {
            heap.string(heap.field(&labels, index).expect("label"))
                .expect("label string")
        })
        .collect();
    assert_eq!(names, ["a", "x", "z"]);
    drop_all(&mut heap, [x, result, leaf, labels]);
    drop_all(&mut heap, args);
    heap.finish().expect("no owned values leaked");
}

#[test]
fn overlay_rejects_scalars_and_exhausted_fuel_without_leaking() {
    let mut heap = Heap::new();
    let left = heap
        .record(vec![("x".into(), Value::Int(1))])
        .expect("left");
    let right = heap
        .record(vec![("y".into(), Value::Int(2))])
        .expect("right");
    let mut fuel = 0;
    let args = [left, right];
    assert_eq!(
        eval_prim(&mut heap, Intrinsic::RecordOverlay, &args, &mut fuel),
        Err(Error::OutOfFuel)
    );
    let mut fuel = 100;
    assert_eq!(
        eval_prim(
            &mut heap,
            Intrinsic::RecordOverlay,
            &[Value::Int(1), Value::Bool(false)],
            &mut fuel
        ),
        Err(Error::ExpectedRecord)
    );
    drop_all(&mut heap, args);
    heap.finish().expect("no owned values leaked");
}

#[test]
fn overlay_allocation_failure_releases_duplicated_fields() {
    let mut heap = Heap::new();
    let text = heap.literal(&Lit::String("shared".into())).expect("text");
    let shared = heap.dup(&text).expect("shared text");
    let left = heap.record(vec![("text".into(), shared)]).expect("left");
    let right = heap.record(Vec::new()).expect("right");
    let args = [left, right];
    heap.set_byte_limit(Some(heap.live_bytes()));
    let mut fuel = 100;
    assert!(eval_prim(&mut heap, Intrinsic::RecordOverlay, &args, &mut fuel).is_err());
    assert_eq!(heap.reference_count(&text).expect("shared count"), 2);
    heap.set_byte_limit(None);
    drop_all(&mut heap, args);
    heap.drop_value(text).expect("release text");
    heap.finish().expect("no owned values leaked");
}
