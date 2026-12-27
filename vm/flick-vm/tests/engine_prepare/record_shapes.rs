use flick_core::ir::memory::Intrinsic;
use flick_vm::engine::{EngineMetrics, PrepareOpts};
use flick_vm::record_shapes::{RecordReadCache, RecordShapeConfig};

use super::*;

fn shared(cache: RecordReadCache) -> RecordShapeConfig {
    RecordShapeConfig::Shared {
        read_cache: cache,
        cache_transitions: false,
    }
}

fn assert_counts(metrics: EngineMetrics, hits: u64, misses: u64, names: u64, entries: u64) {
    assert_eq!(metrics.record_cache_hits, hits);
    assert_eq!(metrics.record_cache_misses, misses);
    assert_eq!(metrics.record_name_reads, names);
    assert_eq!(metrics.record_cache_entries, entries);
    assert_eq!(metrics.record_cache_bytes > 0, entries > 0);
    assert_eq!(metrics.record_cache_allocations > 0, entries > 0);
}

#[test]
fn one_open_row_site_reads_the_right_slot_on_hits_and_misses() {
    let source = r"module App.Main exposing (main, open_x)

open_x : forall r. { x : Int | r } -> Int
let open_x row = row.x

main : Unit -> (Int, Int, Int, Int, Int, Int)
let main () =
  let a = { x = 7; z = 90 }
  let b = { a = 80; x = 11 }
  (open_x a, open_x a, open_x b, open_x b, open_x a, open_x b)
";
    let entry = Name::new("App.Main", "main");
    let (program, _) = lower_source(source, &entry);
    let image = engine::prepare(&program, &entry).expect("generic record projection");
    let disasm = image.disassemble("App.Main", engine::DisasmScope::All);
    assert_eq!(disasm.matches("field ").count(), 1, "{disasm}");
    for (mode, hits, misses, names, entries, comparisons) in [
        (RecordShapeConfig::Named, 0, 0, 6, 0, 9),
        (shared(RecordReadCache::Off), 0, 0, 6, 0, 9),
        (shared(RecordReadCache::Mono), 2, 4, 4, 1, 6),
        (shared(RecordReadCache::Poly), 4, 2, 2, 2, 3),
    ] {
        let mut heap = Heap::with_record_shapes(mode);
        // Reusing the prepared code starts a cold cache on each new execution.
        for _ in 0..2 {
            let (report, metrics) = engine::execute_prepared_main_outcome_measured(
                &mut heap,
                &image,
                10_000,
                HostMode::Deterministic,
            );
            let ProgramOutcome::Returned(tuple) = report.outcome else {
                panic!("unexpected outcome for {mode:?}: {:?}", report.outcome);
            };
            for (index, value) in [7, 7, 11, 11, 7, 11].into_iter().enumerate() {
                assert_eq!(heap.field(&tuple, index), Ok(&Value::Int(value)));
            }
            assert_counts(metrics, hits, misses, names, entries);
            assert_eq!(metrics.record_label_comparisons, comparisons);
            heap.drop_value(tuple).expect("release results");
            heap.finish()
                .expect("cache holds no record or field tokens");
        }
    }
}

fn prepare_spread_reads() -> engine::Prepared {
    let source = r"module App.Main exposing (main, open_x)

open_x : forall r. { x : Int | r } -> Int
let open_x row = row.x

main : ({ x : Int; z : Int }, { a : Int; x : Int }, { x : Int; zz : Int }) -> (Int, Int, Int, Int, Int, Int)
let main (base, first, second) =
  let r1 = { ...base; ...first }
  let r2 = { ...base; ...second }
  (open_x r1, open_x r1, open_x r2, open_x r2, open_x r1, base.x)
";
    let entry = Name::new("App.Main", "main");
    let (program, _) = lower_source(source, &entry);
    let overlays = program
        .functions
        .values()
        .flat_map(|function| &function.body.instructions)
        .filter(|instruction| {
            matches!(
                instruction,
                Instruction::Let {
                    value: Operation::Intrinsic {
                        kind: Intrinsic::RecordOverlay,
                        ..
                    },
                    ..
                }
            )
        })
        .count();
    assert_eq!(
        overlays, 2,
        "both spreads must reach dynamic overlay lowering"
    );
    let image = engine::prepare(&program, &entry).expect("dynamic record spreads");
    let named_fields = |name: &str| {
        let global = program
            .globals
            .iter()
            .find(|global| global.name == Name::new("App.Main", name))
            .expect("source function global");
        let code = program.functions[&global.initializer]
            .body
            .instructions
            .iter()
            .find_map(|instruction| match instruction {
                Instruction::Let {
                    value: Operation::Closure { code, .. },
                    ..
                } => Some(code),
                _ => None,
            })
            .expect("source function closure");
        program.functions[code]
            .body
            .instructions
            .iter()
            .filter(|instruction| {
                matches!(
                    instruction,
                    Instruction::Let {
                        value: Operation::Field { .. },
                        ..
                    }
                )
            })
            .count()
    };
    assert_eq!(
        named_fields("open_x"),
        1,
        "the five open reads share one cache site"
    );
    assert_eq!(named_fields("main"), 1, "base.x has a separate cache site");

    image
}

#[test]
fn cached_open_reads_follow_shape_changing_record_spreads() {
    let image = prepare_spread_reads();
    for cache_transitions in [false, true] {
        for (read_cache, hits, misses, names, entries) in [
            (RecordReadCache::Off, 0, 0, 6, 0),
            (RecordReadCache::Mono, 2, 4, 4, 2),
            (RecordReadCache::Poly, 3, 3, 3, 3),
        ] {
            let mode = RecordShapeConfig::Shared {
                read_cache,
                cache_transitions,
            };
            let mut heap = Heap::with_record_shapes(mode);
            let base = heap
                .record(vec![
                    ("x".into(), Value::Int(7)),
                    ("z".into(), Value::Int(90)),
                ])
                .expect("base record");
            let original = heap
                .dup(&base)
                .expect("retain original across both spreads");
            let first = heap
                .record(vec![
                    ("a".into(), Value::Int(80)),
                    ("x".into(), Value::Int(11)),
                ])
                .expect("first patch moves x to slot one");
            let second = heap
                .record(vec![
                    ("x".into(), Value::Int(17)),
                    ("zz".into(), Value::Int(91)),
                ])
                .expect("second patch keeps x in slot zero");
            let input = heap
                .construct("$tuple", vec![base, first, second])
                .expect("dynamic inputs");
            let (report, metrics) = engine::execute_prepared_outcome_measured(
                &mut heap,
                &image,
                vec![input],
                10_000,
                HostMode::Deterministic,
            );
            let ProgramOutcome::Returned(tuple) = report.outcome else {
                panic!("spread reads failed for {mode:?}: {:?}", report.outcome);
            };
            for (index, value) in [11, 11, 17, 17, 11, 7].into_iter().enumerate() {
                assert_eq!(
                    heap.field(&tuple, index),
                    Ok(&Value::Int(value)),
                    "{mode:?}"
                );
            }
            assert_counts(metrics, hits, misses, names, entries);
            assert_eq!(heap.named_field(&original, "x"), Ok(&Value::Int(7)));
            assert!(matches!(
                heap.named_field(&original, "a"),
                Err(Error::MissingNamedField(_))
            ));
            heap.drop_value(tuple).expect("release spread read results");
            heap.drop_value(original)
                .expect("release unchanged base alias");
            heap.finish()
                .expect("overlays and caches retain no heap tokens");
        }
    }
}

// Apply one named projection to each field of a host-supplied tuple.
fn read_tuple_fields(count: u32, field: &str, slot: Option<usize>) -> engine::Prepared {
    let entry = main_name();
    let mut instructions = Vec::new();
    let mut results = Vec::new();
    for index in 0..count {
        let record = 2 * index + 2;
        instructions.push(let_op(
            record,
            Operation::Project {
                object: 1,
                field: index as usize,
                rep: ValueRep::Cell,
            },
        ));
        let dst = record + 1;
        instructions.push(let_op(
            dst,
            Operation::Call {
                code: 2,
                args: vec![record],
            },
        ));
        results.push(dst);
    }
    let ret = 2 * count + 2;
    instructions.push(let_op(
        ret,
        Operation::Construct {
            tag: "$tuple".into(),
            fields: results,
            rep: ValueRep::Cell,
            layout: None,
        },
    ));
    let raw = [
        Function {
            params: vec![],
            body: Block {
                instructions: vec![let_op(
                    0,
                    Operation::Closure {
                        code: 1,
                        captures: vec![],
                    },
                )],
                exit: Exit::Return(0),
            },
        },
        Function {
            params: vec![0, 1],
            body: Block {
                instructions,
                exit: Exit::Return(ret),
            },
        },
        Function {
            params: vec![0],
            body: Block {
                instructions: vec![let_op(
                    1,
                    match slot {
                        None => Operation::Field {
                            object: 0,
                            field: field.into(),
                        },
                        Some(slot) => Operation::FieldSlot {
                            object: 0,
                            field: field.into(),
                            slot,
                        },
                    },
                )],
                exit: Exit::Return(1),
            },
        },
    ];
    let program = Program {
        functions: (0..)
            .zip(
                raw.iter()
                    .map(|f| perceus::insert(f).expect("valid ownership")),
            )
            .collect(),
        globals: vec![Global {
            name: entry.clone(),
            initializer: 0,
        }],
        op_spans: BTreeMap::new(),
        ..Default::default()
    };
    // one read site for all the calls, not a copy of it in each
    let opts = PrepareOpts {
        nameless_helpers: false,
        ..PrepareOpts::all()
    };
    engine::prepare_with_opts(&program, &entry, None, opts).expect("prepare tuple projection")
}

#[test]
fn layouts_evicted_from_a_full_site_miss_and_reordered_instances_reuse_a_slot() {
    let image = read_tuple_fields(13, "x", None);
    let mut heap = Heap::with_record_shapes(shared(RecordReadCache::Poly));
    let mut records = Vec::new();
    for index in 0..13 {
        let shape = if index == 12 { 5 } else { index % 6 };
        let owned = heap
            .literal(&Lit::String(format!("value-{index}")))
            .expect("owned field");
        let mut fields = vec![(format!("a{shape}"), Value::Unit), ("x".into(), owned)];
        if index % 2 == 0 {
            fields.reverse();
        }
        records.push(heap.record(fields).expect("row"));
    }
    let arg = heap.construct("$tuple", records).expect("input tuple");
    let (report, metrics) = engine::execute_prepared_outcome_measured(
        &mut heap,
        &image,
        vec![arg],
        10_000,
        HostMode::Deterministic,
    );
    let ProgramOutcome::Returned(result) = report.outcome else {
        panic!("shape churn failed: {:?}", report.outcome);
    };
    assert_counts(metrics, 1, 12, 12, 4);
    assert_eq!(metrics.record_label_comparisons, 24);
    for index in 0..13 {
        let val = heap.field(&result, index).expect("project tuple");
        assert_eq!(heap.string(val), Ok(format!("value-{index}").as_str()));
        assert_eq!(heap.reference_count(val), Ok(1), "result owns its field");
    }
    heap.drop_value(result).expect("release owned results");
    heap.finish().expect("evicted entries hold no tokens");
}

#[test]
fn cached_record_reads_preserve_missing_field_and_nominal_tag_behavior() {
    for mode in [RecordReadCache::Mono, RecordReadCache::Poly] {
        let image = read_tuple_fields(2, "x", None);
        let mut heap = Heap::with_record_shapes(shared(mode));
        let present = heap.record(vec![("x".into(), Value::Int(7))]).expect("row");
        let missing = heap
            .record(vec![("z".into(), Value::Int(90))])
            .expect("row");
        let arg = heap
            .construct("$tuple", vec![present, missing])
            .expect("input tuple");
        let (report, metrics) = engine::execute_prepared_outcome_measured(
            &mut heap,
            &image,
            vec![arg],
            10_000,
            HostMode::Deterministic,
        );
        assert!(
            matches!(report.outcome, ProgramOutcome::Fault(Error::MissingNamedField(ref f)) if f == "x")
        );
        assert_counts(metrics, 0, 2, 2, 1);
        assert_eq!(metrics.record_label_comparisons, 2);
        report.outcome.release(&mut heap).expect("release fault");
        heap.finish().expect("fault releases its receiver");

        let tag_image = read_tuple_fields(3, "_tag", None);
        let row_tag = heap
            .literal(&Lit::String("record".into()))
            .expect("row tag");
        let row = heap.record(vec![("_tag".into(), row_tag)]).expect("row");
        let row_again = heap.dup(&row).expect("row argument");
        let nominal = heap
            .construct("Test.Constructor", vec![])
            .expect("constructor");
        let arg = heap
            .construct("$tuple", vec![row, nominal, row_again])
            .expect("input tuple");
        let (report, metrics) = engine::execute_prepared_outcome_measured(
            &mut heap,
            &tag_image,
            vec![arg],
            10_000,
            HostMode::Deterministic,
        );
        let ProgramOutcome::Returned(tuple) = report.outcome else {
            panic!("tag lookup failed: {:?}", report.outcome);
        };
        for (index, name) in ["record", "Test.Constructor", "record"]
            .into_iter()
            .enumerate()
        {
            assert_eq!(
                heap.string(heap.field(&tuple, index).expect("tuple field")),
                Ok(name)
            );
        }
        assert_counts(metrics, 1, 1, 2, 1);
        heap.drop_value(tuple).expect("release all tags");
        heap.finish().expect("zero leaked tags");
    }
}

#[test]
fn different_open_reads_of_one_shape_keep_distinct_cache_entries() {
    let entry = main_name();
    let ops = vec![
        let_op(0, Operation::Literal(Lit::Int(7))),
        let_op(1, Operation::Literal(Lit::Int(80))),
        let_op(
            2,
            Operation::Record {
                fields: vec![("x".into(), 0), ("a".into(), 1)],
                rep: ValueRep::Cell,
            },
        ),
        let_op(
            3,
            Operation::Field {
                object: 2,
                field: "x".into(),
            },
        ),
        let_op(
            4,
            Operation::Field {
                object: 2,
                field: "a".into(),
            },
        ),
        let_op(
            5,
            Operation::Construct {
                tag: "$tuple".into(),
                fields: vec![3, 4],
                rep: ValueRep::Cell,
                layout: None,
            },
        ),
    ];
    let image = engine::prepare(&single_op_program(ops, 5), &entry).expect("two named reads");
    let mut heap = Heap::with_record_shapes(shared(RecordReadCache::Mono));
    let (report, metrics) = engine::execute_prepared_outcome_measured(
        &mut heap,
        &image,
        vec![],
        100,
        HostMode::Deterministic,
    );
    let ProgramOutcome::Returned(tuple) = report.outcome else {
        panic!("different fields: {:?}", report.outcome);
    };
    assert_eq!(heap.field(&tuple, 0), Ok(&Value::Int(7)));
    assert_eq!(heap.field(&tuple, 1), Ok(&Value::Int(80)));
    assert_counts(metrics, 0, 2, 2, 2);
    assert_eq!(metrics.record_label_comparisons, 3);
    heap.drop_value(tuple).expect("release both fields");
    heap.finish().expect("zero leaked values");
}

#[test]
fn guarded_slot_fallback_handles_reordered_fields_and_nominal_tags_without_caching() {
    let image = read_tuple_fields(3, "_tag", Some(0));
    for reads in [RecordReadCache::Off, RecordReadCache::Poly] {
        let mut heap = Heap::with_record_shapes(shared(reads));
        let reordered = heap
            .record(vec![
                ("a".into(), Value::Unit),
                ("_tag".into(), Value::Int(7)),
            ])
            .expect("reordered record");
        let nominal = heap
            .construct("Test.Constructor", vec![])
            .expect("constructor");
        let canonical = heap
            .record(vec![
                ("_tag".into(), Value::Int(11)),
                ("a".into(), Value::Unit),
            ])
            .expect("canonical record");
        let arg = heap
            .construct("$tuple", vec![reordered, nominal, canonical])
            .expect("input tuple");
        let (report, metrics) = engine::execute_prepared_outcome_measured(
            &mut heap,
            &image,
            vec![arg],
            10_000,
            HostMode::Deterministic,
        );
        let ProgramOutcome::Returned(tuple) = report.outcome else {
            panic!("guard fallback: {:?}", report.outcome);
        };
        assert_eq!(heap.field(&tuple, 0), Ok(&Value::Int(7)));
        assert_eq!(
            heap.string(heap.field(&tuple, 1).expect("nominal tag")),
            Ok("Test.Constructor")
        );
        assert_eq!(heap.field(&tuple, 2), Ok(&Value::Int(11)));
        assert_eq!(metrics.record_slot_reads, 3);
        assert_eq!(metrics.record_slot_fallbacks, 2);
        assert_counts(metrics, 0, 0, 2, 0);
        assert_eq!(metrics.record_label_comparisons, 3);
        heap.drop_value(tuple).expect("release fields");
        heap.finish().expect("zero leaked tags");
    }
}
