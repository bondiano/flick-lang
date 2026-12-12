//! One prepared Field opcode called with sixteen live records in rotation.

use std::{collections::BTreeMap, time::Instant};

use flick_core::ir::memory::{
    Block, Exit, Function, Global, HostPrimitive, Instruction, Intrinsic, Local, Name, Operation,
    Program, ValueRep,
};
use flick_core::ir::{BinOp, Lit};
use flick_core::numeric::{Arith, Num};
use flick_core::opt::perceus;
use flick_vm::engine::{self, DisasmScope, EngineMetrics};
use flick_vm::reference::{HostMode, ProgramOutcome, Value};
use serde_json::{Value as Json, json};

use super::{Mode, Result, heap_stats, inputs, metrics};

const BATCH: usize = 16;
const WARM_READS: usize = 1024;
const SCAN: u32 = 2;
const READ_X: u32 = 3;

fn bind(binding: Local, value: Operation) -> Instruction {
    Instruction::Let { binding, value }
}

fn binary(op: BinOp, left: Local, right: Local) -> Operation {
    Operation::Binary { op, left, right }
}

fn call(code: u32, args: Vec<Local>) -> Operation {
    Operation::Call { code, args }
}

fn function(params: Vec<Local>, instructions: Vec<Instruction>, exit: Exit) -> Result<Function> {
    Ok(perceus::insert(&Function {
        params,
        body: Block { instructions, exit },
    })?)
}

// packet, remaining batches, checksum. All sixteen calls in the nonempty
// branch reach the same read_x function and therefore the same bytecode PC.
fn scan() -> Result<Function> {
    let mut batch = Vec::new();
    let mut sum = 2;
    let mut next = 5;
    for field in 0..BATCH {
        batch.push(bind(
            next,
            Operation::Project {
                object: 0,
                field,
                rep: ValueRep::Cell,
            },
        ));
        batch.push(bind(next + 1, call(READ_X, vec![next])));
        batch.push(bind(
            next + 2,
            binary(BinOp::Arith(Arith::Add, Num::Int), sum, next + 1),
        ));
        sum = next + 2;
        next += 3;
    }
    batch.push(bind(next, Operation::Literal(Lit::Int(1))));
    batch.push(bind(
        next + 1,
        binary(BinOp::Arith(Arith::Sub, Num::Int), 1, next),
    ));
    batch.push(bind(next + 2, call(SCAN, vec![0, next + 1, sum])));
    let condition = vec![
        bind(3, Operation::Literal(Lit::Int(0))),
        bind(4, binary(BinOp::Eq, 1, 3)),
    ];
    function(
        vec![0, 1, 2],
        condition,
        Exit::Branch {
            condition: 4,
            then_: Box::new(Block {
                instructions: vec![],
                exit: Exit::Return(2),
            }),
            else_: Box::new(Block {
                instructions: batch,
                exit: Exit::Return(next + 2),
            }),
        },
    )
}

fn clock(unit: Local) -> Operation {
    Operation::Intrinsic {
        kind: Intrinsic::Host(HostPrimitive::MonotonicTimeNanos),
        args: vec![unit],
    }
}

fn micro_program(entry: &Name, width: usize, reads: usize, static_slots: bool) -> Result<Program> {
    let init = function(
        vec![],
        vec![bind(
            0,
            Operation::Closure {
                code: 1,
                captures: vec![],
            },
        )],
        Exit::Return(0),
    )?;
    let body = function(
        vec![0, 1],
        vec![
            bind(2, Operation::Literal(Lit::Int(0))),
            bind(
                3,
                Operation::Literal(Lit::Int(i32::try_from(WARM_READS / BATCH)?)),
            ),
            bind(
                4,
                Operation::Literal(Lit::Int(i32::try_from(reads / BATCH)?)),
            ),
            bind(5, Operation::Literal(Lit::Unit)),
            bind(6, call(SCAN, vec![1, 3, 2])),
            bind(7, clock(5)),
            bind(8, call(SCAN, vec![1, 4, 2])),
            bind(9, clock(5)),
            bind(
                10,
                Operation::Construct {
                    tag: "Timing".to_owned(),
                    fields: vec![6, 8, 7, 9],
                    rep: ValueRep::Cell,
                    layout: None,
                },
            ),
        ],
        Exit::Return(10),
    )?;
    let read = if static_slots {
        Operation::FieldSlot {
            object: 0,
            field: "x".to_owned(),
            slot: inputs::slot(width, 0),
        }
    } else {
        Operation::Field {
            object: 0,
            field: "x".to_owned(),
        }
    };
    let read_x = function(vec![0], vec![bind(1, read)], Exit::Return(1))?;
    Ok(Program {
        functions: BTreeMap::from([(0, init), (1, body), (SCAN, scan()?), (READ_X, read_x)]),
        globals: vec![Global {
            name: entry.clone(),
            initializer: 0,
        }],
        ..Program::default()
    })
}

fn validate_counts(
    mode: Mode,
    width: usize,
    shapes: usize,
    reads: usize,
    m: EngineMetrics,
) -> Result<()> {
    let count = u64::try_from(reads + WARM_READS)?;
    let probes_per_cycle: usize = (0..shapes).map(|id| inputs::slot(width, id) + 1).sum();
    let probes_per_cycle = u64::try_from(probes_per_cycle)?;
    let layouts = u64::try_from(shapes)?;
    assert_eq!(m.record_slot_fallbacks, 0);
    assert_eq!(
        m.record_slot_reads + m.record_name_reads + m.record_cache_hits,
        count
    );
    if mode.static_slots() {
        assert_eq!(m.record_slot_reads, count);
        assert_eq!(m.record_label_comparisons, count);
    } else if matches!(mode, Mode::Mono | Mode::Poly) {
        assert_eq!(m.record_cache_hits + m.record_cache_misses, count);
        assert_eq!(m.record_cache_misses, m.record_name_reads);
        if shapes == 1 || (matches!(mode, Mode::Poly) && shapes <= 4) {
            assert_eq!(m.record_cache_misses, layouts);
            assert_eq!(m.record_label_comparisons, probes_per_cycle);
        } else {
            assert_eq!(m.record_cache_hits, 0);
            assert_eq!(
                m.record_label_comparisons,
                (count / layouts) * probes_per_cycle
            );
        }
    } else {
        assert_eq!(m.record_name_reads, count);
        assert_eq!(
            m.record_label_comparisons,
            (count / layouts) * probes_per_cycle
        );
    }
    Ok(())
}

pub(super) fn sample(
    mode: Mode,
    width: usize,
    shapes: usize,
    reads: usize,
    counted: bool,
) -> Result<Json> {
    if reads == 0 || !reads.is_multiple_of(BATCH) || reads > 20_000_000 {
        return Err("read count must be a positive multiple of 16 up to twenty million".into());
    }
    if mode.static_slots() && shapes != 1 {
        return Err("a single static slot requires one statically known layout".into());
    }
    let entry = Name::new("Bench", "main");
    let program = micro_program(&entry, width, reads, mode.static_slots())?;
    let start = Instant::now();
    let prepared = engine::prepare(&program, &entry)?;
    let prepare_ns = start.elapsed().as_nanos();
    let text = prepared.disassemble("Bench", DisasmScope::All);
    let opcode = if mode.static_slots() {
        "field_slot "
    } else {
        "field "
    };
    assert_eq!(
        text.matches(opcode).count(),
        1,
        "expected exactly one field opcode:\n{text}"
    );

    let mut heap = mode.heap();
    let (rows, create_ns) = inputs::records(&mut heap, width, shapes, BATCH)?;
    let bases_live = heap_stats(&heap);
    let batch = heap.construct("Batch", rows)?;
    let start = Instant::now();
    let (report, counters) = if counted {
        let (report, m) = engine::execute_prepared_outcome_measured(
            &mut heap,
            &prepared,
            vec![batch],
            u64::MAX,
            HostMode::LiveOs,
        );
        (report, Some(m))
    } else {
        (
            engine::execute_prepared_outcome(
                &mut heap,
                &prepared,
                vec![batch],
                u64::MAX,
                HostMode::LiveOs,
            ),
            None,
        )
    };
    let execute_ns = start.elapsed().as_nanos();
    let ProgramOutcome::Returned(ref value) = report.outcome else {
        return Err(format!("read workload failed: {:?}", report.outcome).into());
    };
    if let Some(m) = counters {
        validate_counts(mode, width, shapes, reads, m)?;
    }
    let checksum_per_batch: i32 = (0..BATCH).map(inputs::expected).sum();
    let checksum = checksum_per_batch * i32::try_from(reads / BATCH)?;
    assert_eq!(
        heap.field(value, 0)?,
        &Value::Int(checksum_per_batch * i32::try_from(WARM_READS / BATCH)?)
    );
    assert_eq!(heap.field(value, 1)?, &Value::Int(checksum));
    let before: u128 = heap.bigint(heap.field(value, 2)?)?.parse()?;
    let after: u128 = heap.bigint(heap.field(value, 3)?)?.parse()?;
    let loop_ns = after
        .checked_sub(before)
        .filter(|ns| *ns > 0)
        .ok_or("no monotonic time elapsed")?;
    report.outcome.release(&mut heap)?;
    heap.finish()?;
    Ok(json!({
        "checksum": checksum, "reads": reads, "warmReads": WARM_READS, "sites": 1, "prepareNs": prepare_ns,
        "createNs": create_ns, "loopNs": loop_ns, "executeNs": execute_ns,
        "basesLive": bases_live, "afterRelease": heap_stats(&heap), "counters": counters.map(metrics),
    }))
}
