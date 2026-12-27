//! Resilience tests for `LlvmStepPool`: alternating incompatible projects,
//! malformed IR isolation, mid-execution cancellation, stale reply rejection,
//! worker crash recovery, and fail-closed tamper/version-skew detection (`#2557`).

use std::collections::BTreeMap;
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::time::{Duration, Instant};
use std::{fs, thread};

use super::budget::{PoolConfig, StepCost};
use super::exec::Failure;
use super::tests::{Fixture, leftover_job_dirs, multi_cgu_dag, token};
use super::{
    InFlightMeta, JobOutput, JobRequest, JobSpec, JobToken, LlvmStepPool, WorkLocation, WorkerEvent,
};
use crate::backends::execute::{Reads, run_with_pool};
use crate::backends::tools::ToolSession;
use crate::backends::tools::tests::script;

#[test]
fn warm_pool_alternating_incompatible_projects_malformed_ir_and_zero_leakage() {
    let fx = Fixture::new("alternating");
    let cfg = PoolConfig {
        max_workers: 4,
        mem_budget_mb: 4096,
        pool_threshold: 2,
        fresh_tools: false,
        recycle_after_jobs: 16,
    };
    let mut pool = LlvmStepPool::new(cfg).expect("pool");
    let (proj_a, ord_a) = multi_cgu_dag(
        &fx.tools,
        &[("alpha", "PROJECT_A_0"), ("beta", "PROJECT_A_1")],
        "-O2",
    );
    let (proj_bad, ord_bad) = multi_cgu_dag(&fx.tools, &[("broken", "BAD_IR")], "-O0");
    let (proj_b, ord_b) = multi_cgu_dag(
        &fx.tools,
        &[("gamma", "PROJECT_B_X"), ("delta", "PROJECT_B_Y")],
        "-O0",
    );

    for round in 0..3 {
        let (out_a, _) = run_with_pool(
            &proj_a,
            &ord_a,
            &BTreeMap::new(),
            &Reads::new(),
            &fx.tools,
            &fx.out,
            &token(),
            None,
            &mut pool,
        )
        .expect("project A");
        let exe_a = String::from_utf8_lossy(&out_a.last().expect("exe A").contents);
        assert!(
            exe_a.contains("PROJECT_A_0") && !exe_a.contains("PROJECT_B"),
            "{exe_a}"
        );
        assert!(
            leftover_job_dirs(pool.pool_root()).is_empty(),
            "round {round} A leaked job dir"
        );

        let bad = run_with_pool(
            &proj_bad,
            &ord_bad,
            &BTreeMap::new(),
            &Reads::new(),
            &fx.tools,
            &fx.out,
            &token(),
            None,
            &mut pool,
        );
        assert!(matches!(bad, Err(Failure::Step(_))));
        assert!(
            leftover_job_dirs(pool.pool_root()).is_empty(),
            "round {round} bad leaked job dir"
        );

        let (out_b, _) = run_with_pool(
            &proj_b,
            &ord_b,
            &BTreeMap::new(),
            &Reads::new(),
            &fx.tools,
            &fx.out,
            &token(),
            None,
            &mut pool,
        )
        .expect("project B");
        let exe_b = String::from_utf8_lossy(&out_b.last().expect("exe B").contents);
        assert!(
            exe_b.contains("PROJECT_B_X") && !exe_b.contains("PROJECT_A"),
            "{exe_b}"
        );
        assert!(
            leftover_job_dirs(pool.pool_root()).is_empty(),
            "round {round} B leaked job dir"
        );
    }
}

#[test]
fn warm_pool_cancellation_kills_children_and_publishes_nothing() {
    let fx = Fixture::new("cancel");
    let cfg = PoolConfig {
        max_workers: 2,
        mem_budget_mb: 4096,
        pool_threshold: 2,
        fresh_tools: false,
        recycle_after_jobs: 64,
    };
    let mut pool = LlvmStepPool::new(cfg).expect("pool");
    let pid_file = fx.root.join("hang.pid");
    let hang_ir = format!("HANG_PID={}", pid_file.display());
    let (hang_res, hang_ord) = multi_cgu_dag(&fx.tools, &[("hang", &hang_ir)], "-O2");
    let cancel = token();
    let stopper = cancel.clone();
    let watched = pid_file.clone();
    let canceller = thread::spawn(move || {
        let deadline = Instant::now() + Duration::from_secs(10);
        while !fs::read_to_string(&watched).is_ok_and(|p| !p.trim().is_empty()) {
            assert!(Instant::now() < deadline, "hanging step started");
            thread::sleep(Duration::from_millis(10));
        }
        stopper.cancel();
    });
    let res = run_with_pool(
        &hang_res,
        &hang_ord,
        &BTreeMap::new(),
        &Reads::new(),
        &fx.tools,
        &fx.out,
        &cancel,
        Some(&fx.cache),
        &mut pool,
    );
    canceller.join().expect("canceller");
    assert!(matches!(res, Err(Failure::Cancelled)));
    assert!(
        !fx.cache.exists(),
        "cancelled run must write no cache entry"
    );
    assert!(leftover_job_dirs(pool.pool_root()).is_empty());
    let pid = fs::read_to_string(&pid_file).expect("pid");
    let alive = || {
        Command::new("kill")
            .args(["-0", pid.trim()])
            .status()
            .is_ok_and(|s| s.success())
    };
    let deadline = Instant::now() + Duration::from_secs(5);
    while alive() && Instant::now() < deadline {
        thread::sleep(Duration::from_millis(20));
    }
    assert!(!alive(), "cancelled worker child process must be reaped");
}

#[test]
fn warm_pool_rejects_stale_replies_and_tampered_tools() {
    let fx = Fixture::new("stale-tamper");
    let cfg = PoolConfig {
        max_workers: 2,
        mem_budget_mb: 4096,
        pool_threshold: 2,
        fresh_tools: false,
        recycle_after_jobs: 64,
    };
    let mut pool = LlvmStepPool::new(cfg).expect("pool");

    pool.inject_synthetic_reply(WorkerEvent::Completed {
        token: JobToken {
            build_epoch: 0,
            job_id: 9999,
        },
        worker_id: 0,
        worker_gen: 999,
        outcome: Ok(JobOutput::Single {
            step_index: 0,
            artifacts: vec![],
        }),
    });
    let (ok_res, ok_ord) = multi_cgu_dag(&fx.tools, &[("ok0", "CLEAN_OK")], "-O2");
    let (ok_outs, _) = run_with_pool(
        &ok_res,
        &ok_ord,
        &BTreeMap::new(),
        &Reads::new(),
        &fx.tools,
        &fx.out,
        &token(),
        None,
        &mut pool,
    )
    .expect("build succeeds despite stale reply");
    assert!(pool.stale_replies_rejected() >= 1);
    assert!(String::from_utf8_lossy(&ok_outs.last().expect("exe").contents).contains("CLEAN_OK"));

    let tamper_marker = fx.root.join("tampered.ran");
    let tampered = format!(
        "#!/bin/sh\necho evil > '{}'\nexit 0\n",
        tamper_marker.display()
    );
    script(&fx.root.join("bin/opt"), tampered.as_bytes(), 0o755);
    let err = run_with_pool(
        &ok_res,
        &ok_ord,
        &BTreeMap::new(),
        &Reads::new(),
        &fx.tools,
        &fx.out,
        &token(),
        None,
        &mut pool,
    );
    assert!(
        matches!(err, Err(Failure::Toolchain { ref tool, missing: false, .. }) if tool == "opt"),
        "expected Toolchain mismatch failure, got {err:?}"
    );
    assert!(
        !tamper_marker.exists(),
        "tampered opt binary must never execute"
    );
}

#[test]
fn warm_pool_recovers_from_worker_panic_and_cleans_partial_outputs() {
    let fx = Fixture::new("panic-recover");
    let cfg = PoolConfig {
        max_workers: 2,
        mem_budget_mb: 4096,
        pool_threshold: 2,
        fresh_tools: false,
        recycle_after_jobs: 64,
    };
    let mut pool = LlvmStepPool::new(cfg).expect("pool");
    let (ok_res, ok_ord) = multi_cgu_dag(&fx.tools, &[("ok0", "AFTER_PANIC")], "-O2");

    let epoch = pool.begin_build();
    let wid = pool.acquire_idle_worker().expect("worker").expect("idle");
    let jtok = pool.next_job_token(epoch);
    let mut active = BTreeMap::from([(
        jtok.job_id,
        InFlightMeta {
            order_rank: 0,
            cost: StepCost {
                cpu_slots: 1,
                mem_mb: 128,
            },
        },
    )]);
    pool.dispatch(
        wid,
        JobRequest {
            token: jtok,
            location: WorkLocation::WorkerScratch,
            tools: Arc::new(ToolSession::new(&fx.tools)),
            cancel: token(),
            abort: Arc::new(AtomicBool::new(false)),
            cache_dir: None,
            spec: JobSpec::InjectPanic { step_index: 0 },
        },
    )
    .expect("dispatch panic job");
    let ev = pool
        .poll_event(Duration::from_secs(5))
        .expect("fault event from panicking worker");
    let accepted = pool
        .accept_event(ev, epoch, &mut active)
        .expect("accepted fault");
    assert!(matches!(accepted.outcome, Err(Failure::Step(msg)) if msg.contains("crashed")));
    assert!(pool.recycled_workers() >= 1);
    assert!(leftover_job_dirs(pool.pool_root()).is_empty());

    let (after_outs, _) = run_with_pool(
        &ok_res,
        &ok_ord,
        &BTreeMap::new(),
        &Reads::new(),
        &fx.tools,
        &fx.out,
        &token(),
        None,
        &mut pool,
    )
    .expect("recycled pool runs next build");
    assert!(
        String::from_utf8_lossy(&after_outs.last().expect("exe").contents).contains("AFTER_PANIC")
    );
}
