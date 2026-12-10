//! Times the named-layout heap operations used by the Engine, outside bytecode dispatch.
//! The candidate selects a bounded borrow by construction. The shared workload
//! retains an escaping result and runs the same owned path in both modes.
//! Run `ownership_projection_bench <baseline|candidate> <local|shared> <iterations>`.
use std::env;
use std::error::Error;
use std::hint::black_box;
use std::time::Instant;

use flick_vm::reference::{Error as VmError, Heap, Stats, Value};
use serde_json::json;

const TAGS: [&str; 2] = ["ABC", "ABCDEFG"];
const REPLACEMENT: &str = "replacement";
const FIELD: &str = "item";

fn row(heap: &mut Heap, tag: &str) -> Result<Value, VmError> {
    let child = heap.construct(tag, vec![])?;
    heap.record(vec![(FIELD.to_owned(), child)])
}

// The uninstrumented Engine named-layout path returns a counted token.
fn project_owned(heap: &mut Heap, row: &Value) -> Result<usize, VmError> {
    let child = heap.project_named(row, FIELD)?;
    let len = heap.tag(&child)?.len();
    heap.drop_value(child)?;
    Ok(len)
}

// The lexical borrow ends before the next heap mutation.
fn project_borrowed(heap: &mut Heap, row: &Value) -> Result<usize, VmError> {
    Ok(heap.tag(heap.named_field(row, FIELD)?)?.len())
}

fn local(
    heap: &mut Heap,
    rows: &[Value; 2],
    iterations: usize,
    project: impl Fn(&mut Heap, &Value) -> Result<usize, VmError>,
) -> Result<u64, VmError> {
    let mut checksum = 0;
    for i in 0..iterations {
        checksum += project(heap, black_box(&rows[i % 2]))? as u64;
    }
    Ok(checksum)
}

// The result escapes the receiver. Both modes must keep its token alive.
// A second owner of the record must also see the original field after reuse.
fn escaping_shared(heap: &mut Heap, iterations: usize) -> Result<u64, VmError> {
    let mut checksum = 0;
    for i in 0..iterations {
        let tag = TAGS[i % 2];
        let original = row(heap, tag)?;
        let snapshot = heap.dup(&original)?;
        let escaped = heap.project_named(&original, FIELD)?;
        let replacement = heap.construct(REPLACEMENT, vec![])?;
        let updated = heap.reuse_record(original, vec![(FIELD.to_owned(), replacement)])?;
        assert_eq!(heap.tag(heap.named_field(&snapshot, FIELD)?)?, tag);
        assert_eq!(heap.tag(heap.named_field(&updated, FIELD)?)?, REPLACEMENT);
        heap.drop_value(snapshot)?;
        heap.drop_value(updated)?;
        assert_eq!(heap.tag(&escaped)?, tag);
        checksum += heap.tag(&escaped)?.len() as u64;
        heap.drop_value(escaped)?;
    }
    Ok(checksum)
}

fn main() -> Result<(), Box<dyn Error>> {
    let [mode, scope, count]: [String; 3] = env::args().skip(1).collect::<Vec<_>>().try_into()
        .map_err(|_| "usage: ownership_projection_bench <baseline|candidate> <local|shared> <iterations>")?;
    let iterations: usize = count.parse()?;
    if !(1..=100_000_000).contains(&iterations) {
        return Err("iterations must be between 1 and 100000000".into());
    }
    let mut heap = Heap::new();
    let rows = [row(&mut heap, TAGS[0])?, row(&mut heap, TAGS[1])?];
    let start_stats = heap.stats();
    let start = Instant::now();
    let checksum = match (mode.as_str(), scope.as_str()) {
        ("baseline", "local") => local(&mut heap, &rows, iterations, project_owned)?,
        ("candidate", "local") => local(&mut heap, &rows, iterations, project_borrowed)?,
        ("baseline" | "candidate", "shared") => escaping_shared(&mut heap, iterations)?,
        _ => return Err("expected baseline|candidate and local|shared".into()),
    };
    let elapsed = start.elapsed();
    let Stats {
        allocations,
        dups,
        drops,
        reuse_fallbacks,
        ..
    } = heap.stats();
    let expected_sum = (iterations as u64 / 2) * 10 + (iterations as u64 % 2) * 3;
    assert_eq!(
        checksum, expected_sum,
        "result must match tag lengths 3 and 7"
    );
    let (expected_dups, expected_fallbacks) = match (mode.as_str(), scope.as_str()) {
        (_, "shared") => (2 * iterations, iterations),
        ("baseline", _) => (iterations, 0),
        _ => (0, 0),
    };
    assert_eq!(
        dups - start_stats.dups,
        expected_dups,
        "counted field ownership"
    );
    assert_eq!(
        reuse_fallbacks - start_stats.reuse_fallbacks,
        expected_fallbacks,
        "a live snapshot forces copy"
    );
    if scope == "local" {
        assert_eq!(
            drops - start_stats.drops,
            expected_dups,
            "balance each read"
        );
        assert_eq!(
            allocations, start_stats.allocations,
            "reads allocate no cells"
        );
    }
    for record in rows {
        heap.drop_value(record)?;
    }
    assert_eq!(heap.finish()?.live_objects, 0, "release all counted tokens");
    println!(
        "{}",
        json!({
            "target": "vm", "kernel": "named-boxed-projection", "mode": mode, "scope": scope,
            "iterations": iterations, "elapsedNs": elapsed.as_nanos(), "checksum": checksum,
            "dups": dups - start_stats.dups, "drops": drops - start_stats.drops,
            "allocations": allocations - start_stats.allocations,
            "reuseFallbacks": reuse_fallbacks - start_stats.reuse_fallbacks, "liveAtExit": 0
        })
    );
    Ok(())
}
