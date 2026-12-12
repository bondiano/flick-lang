//! Compiled inside the pinned VM by reuse_build.py. Only the closed fixture
//! that creates and carries one fresh record can call the specialized path.
use std::env;
use std::error::Error as StdError;
use std::hint::black_box;
use std::time::Instant;

use super::{Error, Heap, Value, bench_exclusive_update, update_labels};
use serde_json::{Value as Json, json};

fn read_int(heap: &Heap, record: &Value, label: &str) -> Result<i32, Error> {
    let Value::Int(value) = heap.named_field(record, label)? else {
        panic!("expected an Int field {label}");
    };
    Ok(*value)
}

fn measure<const EXCLUSIVE: bool, const SNAPSHOT: bool>(
    iterations: i32,
) -> Result<Json, Box<dyn StdError>> {
    let mut heap = Heap::new();
    let mut record = heap.record(vec![
        ("a".into(), Value::Int(42)),
        ("b".into(), Value::Int(-8)),
        ("x".into(), Value::Int(0)),
    ])?;
    let fields = [String::from("x")];
    let mut fuel = u64::MAX;
    let mut snapshot_sum = 0_i64;
    let before = heap.stats();
    let start = Instant::now();
    for new_x in 1..=iterations {
        let snapshot = if SNAPSHOT {
            Some(heap.dup(&record)?)
        } else {
            None
        };
        let mut operands = vec![black_box(record), Value::Int(new_x)];
        record = if EXCLUSIVE {
            bench_exclusive_update(&mut heap, &mut operands, &fields, String::as_str, &mut fuel)?
        } else {
            update_labels(&mut heap, &mut operands, &fields, &mut fuel)?
        };
        // Same release operation as the Engine's finish_primitive/release_operands.
        heap.drop_values(operands)?;
        if let Some(old) = snapshot {
            let previous = read_int(&heap, &old, "x")?;
            assert_eq!(previous, new_x - 1, "old record retained its field");
            snapshot_sum += i64::from(previous);
            heap.drop_value(old)?;
        }
    }
    let elapsed = start.elapsed();
    let after = heap.stats();
    let n = usize::try_from(iterations)?;
    let reuses = after.reuses - before.reuses;
    let fallbacks = after.reuse_fallbacks - before.reuse_fallbacks;
    let allocations = after.allocations - before.allocations;
    assert_eq!(read_int(&heap, &record, "a")?, 42);
    assert_eq!(read_int(&heap, &record, "b")?, -8);
    assert_eq!(read_int(&heap, &record, "x")?, iterations);
    let count = i64::from(iterations);
    assert_eq!(
        snapshot_sum,
        if SNAPSHOT { count * (count - 1) / 2 } else { 0 }
    );
    assert_eq!(
        (reuses, fallbacks, allocations),
        if SNAPSHOT { (0, n, n) } else { (n, 0, 0) }
    );
    let fuel_spent = u64::MAX - fuel;
    // Three 1-byte labels, the updated field last: 9 lookup + 15 plan + 4 commit.
    assert_eq!(fuel_spent, 28 * u64::try_from(iterations)?);
    heap.drop_value(record)?;
    assert_eq!(heap.finish()?.live_objects, 0);
    Ok(json!({
        "target": "vm", "kernel": "record-update-rc-guard", "iterations": iterations,
        "elapsedNs": elapsed.as_nanos(), "checksum": snapshot_sum + count + 34,
        "reuses": reuses, "reuseFallbacks": fallbacks, "allocations": allocations,
        "dups": after.dups - before.dups, "drops": after.drops - before.drops,
        "fuelSpent": fuel_spent, "liveAtExit": 0
    }))
}

/// Runs a closed experimental workload without exposing the specialized heap operation.
pub fn run_ownership_reuse() -> Result<(), Box<dyn StdError>> {
    let [mode, scope, count]: [String; 3] =
        env::args().skip(1).collect::<Vec<_>>().try_into().map_err(
            |_| "usage: ownership-reuse-probe <baseline|candidate> <local|shared> <iterations>",
        )?;
    let iterations: i32 = count.parse()?;
    if !(1..=100_000_000).contains(&iterations) {
        return Err("iterations must be between 1 and 100000000".into());
    }
    let mut result = match (mode.as_str(), scope.as_str()) {
        ("baseline", "local") => measure::<false, false>(iterations)?,
        ("candidate", "local") => measure::<true, false>(iterations)?,
        ("baseline" | "candidate", "shared") => measure::<false, true>(iterations)?,
        _ => return Err("expected baseline|candidate and local|shared".into()),
    };
    result["mode"] = mode.into();
    result["scope"] = scope.into();
    println!("{result}");
    Ok(())
}
