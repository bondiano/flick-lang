//! Application timing over the existing release-compiled projection workload.

use std::{fs, mem, path::Path, time::Instant};

use flick_core::ir::memory::{Block, Exit, Instruction, Operation};
use flick_vm::engine;
use flick_vm::image::VmImage;
use flick_vm::reference::{HostMode, ProgramOutcome, Value};
use serde_json::{Value as Json, json};

use super::{Mode, Result, heap_stats, metrics};

fn field_sites(block: &mut Block, keep_slots: bool) -> usize {
    let mut total = 0;
    for instruction in &mut block.instructions {
        if let Instruction::Let { value, .. } = instruction
            && let Operation::FieldSlot { object, field, .. } = value
        {
            total += 1;
            if !keep_slots {
                *value = Operation::Field {
                    object: *object,
                    field: mem::take(field),
                };
            }
        }
    }
    if let Exit::Branch { then_, else_, .. } = &mut block.exit {
        total += field_sites(then_, keep_slots) + field_sites(else_, keep_slots);
    }
    total
}

pub(super) fn sample(mode: Mode, path: &Path, counted: bool) -> Result<Json> {
    let image = VmImage::decode(&fs::read(path)?)?;
    let entry = image.entry().ok_or("projection image has no entry")?;
    let mut program = image.program().clone();
    let sites: usize = program
        .functions
        .values_mut()
        .map(|f| field_sites(&mut f.body, mode.static_slots()))
        .sum();
    if sites == 0 {
        return Err("the release projection workload must contain static slots".into());
    }
    let start = Instant::now();
    let prepared = match image.root_layer() {
        Some(root) => engine::prepare_rooted(&program, entry, root)?,
        None => engine::prepare(&program, entry)?,
    };
    let prepare_ns = start.elapsed().as_nanos();
    let mut heap = mode.heap();
    let start = Instant::now();
    let (report, counters) = if counted {
        let (report, m) = engine::execute_prepared_main_outcome_measured(
            &mut heap,
            &prepared,
            u64::MAX,
            HostMode::Deterministic,
        );
        (report, Some(m))
    } else {
        (
            engine::execute_prepared_main_outcome_with_host(
                &mut heap,
                &prepared,
                u64::MAX,
                HostMode::Deterministic,
            ),
            None,
        )
    };
    let execute_ns = start.elapsed().as_nanos();
    if !matches!(report.outcome, ProgramOutcome::Returned(Value::Unit)) {
        return Err(format!("projection failed: {:?}", report.outcome).into());
    }
    let checksum: u32 = report.stdout.trim().parse()?;
    report.outcome.release(&mut heap)?;
    heap.finish()?;
    Ok(json!({
        "checksum": checksum, "sites": sites, "prepareNs": prepare_ns, "executeNs": execute_ns,
        "afterRelease": heap_stats(&heap), "counters": counters.map(metrics),
    }))
}
