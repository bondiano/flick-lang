//! Unit and integration tests for `#1020` (`:time`, `:alloc`, `:profile`).

use std::fs;
use std::slice;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::time::Duration;

use flick_core::ir::memory::Name as MemoryName;
use flick_core::repl::{PrintOptions, Session};
use flick_test_backend::session::LiteralSession;

use super::backend_switch::SwitchingReplEngine;
use super::engine::{EngineResponse, ReplEngine};
use super::measure::{
    format_seconds, median_and_iqr, parse_alloc_args, parse_profile_args, parse_time_args,
};
use super::recovery_tests::{eval_plain, open_killable_literal};
#[cfg(feature = "vm")]
use super::vm_engine::VmReplEngine;

#[test]
fn measure_arg_parsers_and_median_iqr_handle_flags_and_edge_cases() {
    let t = parse_time_args("--runs 10 1 + 2").expect("parse :time");
    assert_eq!(t.runs, 10);
    assert_eq!(t.expr, "1 + 2");
    assert_eq!(parse_time_args("--runs=5 fib 10").expect("runs=").runs, 5);
    assert!(parse_time_args("--runs 0 1").is_err());
    assert!(parse_time_args("--bogus 1").is_err());
    assert!(parse_time_args("").is_err());

    let a = parse_alloc_args("--check-leaks [1, 2]").expect("parse :alloc");
    assert!(a.check_leaks);
    assert_eq!(a.expr, "[1, 2]");
    assert!(parse_alloc_args("--bad 1").is_err());

    let p = parse_profile_args("--interval 32 --folded out.folded fib 12").expect("parse :profile");
    assert_eq!(p.interval, Some(32));
    assert_eq!(
        p.folded.as_deref().and_then(|f| f.to_str()),
        Some("out.folded")
    );
    assert_eq!(p.expr, "fib 12");
    assert!(parse_profile_args("--interval 0 fib 12").is_err());

    let (med, iqr) = median_and_iqr(&[10.0, 2.0, 8.0, 4.0, 6.0]);
    assert!((med - 6.0).abs() < 1e-9);
    assert!((iqr - 4.0).abs() < 1e-9);
    assert!(format_seconds(0.000_000_5).contains("ns"));
    assert!(format_seconds(0.000_5).contains("µs"));
    assert!(format_seconds(0.012).contains("ms"));
    assert!(format_seconds(1.5).contains('s'));
}

#[cfg(feature = "vm")]
#[test]
fn alloc_list_map_range_1000_matches_standalone_reference_exact_counts() {
    use flick_vm::reference::{Heap, execute_program};

    use crate::vm::lower;

    let expr = "List.map (+ 1) (List.range 0 1000)";

    // Standalone Reference execution of the exact same lowered expression.
    // `List` is a module of `std`: a session without packages imports it.
    let mut ref_session = Session::with_target("vm");
    ref_session.enter("import List").expect("import List");
    let accepted = ref_session.enter(expr).expect("enter reference expr");
    let entry = MemoryName::new(&accepted.phrase.module, "it");
    let lowered = lower::lower(&accepted.compilation, slice::from_ref(&entry), false)
        .expect("lower reference expr");
    let mut ref_heap = Heap::new();
    let executed = execute_program(
        &mut ref_heap,
        &lowered.program,
        &entry,
        Vec::new(),
        u64::MAX,
    )
    .expect("reference execute");
    ref_heap.drop_value(executed.value).expect("drop value");
    let expected = ref_heap.finish().expect("zero leaks on reference heap");

    // REPL `:alloc --check-leaks` must report the exact same Reference counts.
    let mut engine = VmReplEngine::with_print_options(PrintOptions::plain());
    let _ = engine.eval("import List", Arc::new(AtomicBool::new(false)));
    let resp = engine.measure_alloc(
        &format!("--check-leaks {expr}"),
        Arc::new(AtomicBool::new(false)),
    );
    match resp {
        EngineResponse::Output {
            stdout,
            result: Some(text),
        } => {
            assert!(stdout.is_empty(), "unexpected stdout: {stdout:?}");
            let expected_line = format!(
                "allocations: {} | frees: {} | reuse (FBIP): {} | RC inc: {} | RC dec: {} | peak live: {} | leaks: 0 (ok)",
                expected.allocations,
                expected.frees,
                expected.reuses,
                expected.dups,
                expected.drops,
                expected.peak_live_objects
            );
            assert!(
                text.contains(&expected_line),
                "expected exact Reference counts:\n  {expected_line}\ngot:\n{text}"
            );
        }
        other => panic!("expected Output from :alloc, got {other:?}"),
    }
    engine.shutdown().expect("shutdown");
}

#[cfg(feature = "vm")]
#[test]
fn profile_recursive_function_lists_it_first_with_source_line_is_deterministic_and_writes_folded() {
    let mut engine = VmReplEngine::with_print_options(PrintOptions::plain());
    let def =
        "fib : Int -> Int\nlet rec fib n =\n  if n <= 1 then n else fib (n - 1) + fib (n - 2)";
    let def_resp = eval_plain(&mut engine, def);
    assert!(
        matches!(def_resp, EngineResponse::Output { .. }),
        "expected fib definition to succeed, got: {def_resp:?}"
    );

    let tmp_dir = super::backend_session::TempSessionDir::create("profile-folded").expect("tmp");
    let folded_path = tmp_dir.path().join("fib.folded");
    let args = format!("--interval 16 --folded {} fib 14", folded_path.display());

    let run1 = engine.measure_profile(&args, Arc::new(AtomicBool::new(false)));
    let run2 = engine.measure_profile(&args, Arc::new(AtomicBool::new(false)));
    assert_eq!(
        run1, run2,
        "deterministic fixed-interval profile must match"
    );

    let text = match run1 {
        EngineResponse::Output {
            result: Some(text), ..
        } => text,
        other => panic!("expected Output from :profile, got {other:?}"),
    };
    assert!(
        text.contains("377 : Int"),
        "expected fib 14 result in output:\n{text}"
    );
    let first_row = text
        .lines()
        .skip_while(|l| !l.contains("function (source)"))
        .nth(1)
        .expect("at least one profiled row");
    assert!(
        first_row.contains("Repl.P1.fib (<repl:1>:"),
        "expected recursive function `Repl.P1.fib` with `<repl:1>:line` listed first, got row:\n  {first_row}\nfull output:\n{text}"
    );

    let folded = fs::read_to_string(&folded_path).expect("read folded file");
    assert!(
        folded.lines().any(|l| l.contains("Repl.P1.fib (<repl:1>:")),
        "expected folded flamegraph stacks naming Repl.P1.fib, got:\n{folded}"
    );
    engine.shutdown().expect("shutdown");
}

#[cfg(feature = "vm")]
#[test]
fn time_reports_vm_counts_replay_build_run_split_and_non_vm_unavailable_notices() {
    let mut vm = VmReplEngine::with_print_options(PrintOptions::plain());
    assert!(matches!(
        eval_plain(
            &mut vm,
            "let rec sum n acc = if n <= 0 then acc else sum (n - 1) (acc + n)"
        ),
        EngineResponse::Output { .. }
    ));
    match vm.measure_time("--runs 5 sum 50 0", Arc::new(AtomicBool::new(false))) {
        EngineResponse::Output {
            result: Some(text), ..
        } => {
            assert!(
                text.contains("1275 : Int")
                    && text.contains("runs: 5 | median:")
                    && text.contains("IQR:")
                    && text.contains("dispatches:")
                    && text.contains("frames:")
                    && text.contains("native regions: 0"),
                "unexpected VM :time --runs 5 output:\n{text}"
            );
        }
        other => panic!("expected Output from VM :time, got {other:?}"),
    }
    vm.shutdown().expect("shutdown");

    // On a replay backend, `:time` shows build vs run split, while `:alloc` and `:profile`
    // report `not available on <backend>` instead of zeros.
    let (replay_engine, _) = open_killable_literal(
        "literal-replay",
        LiteralSession::replay(),
        false,
        Duration::from_millis(200),
    )
    .expect("open literal replay");
    let mut host = SwitchingReplEngine::new_backend(
        Box::new(replay_engine),
        PrintOptions::plain(),
        Box::new(|name, _| Err(format!("unexpected `{name}`"))),
    );

    match host.measure_time("1 + 2", Arc::new(AtomicBool::new(false))) {
        EngineResponse::Output {
            result: Some(text), ..
        } => {
            assert!(
                text.contains("3 : Int")
                    && text.contains("wall:")
                    && text.contains("build:")
                    && text.contains("run:"),
                "expected replay build/run split in :time output:\n{text}"
            );
        }
        other => panic!("expected Output from replay :time, got {other:?}"),
    }
    match host.measure_time("--runs 5 1 + 2", Arc::new(AtomicBool::new(false))) {
        EngineResponse::Output {
            result: Some(text), ..
        } => {
            assert!(
                text.contains("runs: 5 | median:")
                    && text.contains("IQR:")
                    && text.contains("build median:")
                    && text.contains("run median:"),
                "expected median + IQR + replay split in :time --runs 5:\n{text}"
            );
        }
        other => panic!("expected Output from replay :time --runs 5, got {other:?}"),
    }
    match host.measure_alloc("1 + 2", Arc::new(AtomicBool::new(false))) {
        EngineResponse::Error { message, .. } => {
            assert_eq!(message, "not available on literal-replay");
        }
        other => panic!("expected unavailable message for :alloc, got {other:?}"),
    }
    match host.measure_profile("1 + 2", Arc::new(AtomicBool::new(false))) {
        EngineResponse::Error { message, .. } => {
            assert_eq!(message, "not available on literal-replay");
        }
        other => panic!("expected unavailable message for :profile, got {other:?}"),
    }
    host.shutdown().expect("shutdown");
}
