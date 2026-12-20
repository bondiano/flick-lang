//! Integration tests for `flick_vm::embed` cooperative non-blocking scheduler,
//! suspending host tasks, typed host errors, and sandbox limits (#993).

mod embed_rust_support;

use std::sync::{Arc, Mutex};

use embed_rust_support::compile_library_image;
use flick_vm::embed::{
    CallOutcome, EmbedError, EmbedStepOutcome, EmbedValue, EmbeddedVm, HostCallOutcome, HostTaskId,
};
use flick_vm::reference::HostMode;
use flick_vm::sandbox::{
    Capability, LimitKind, MockWallClock, ResourceLimits, SandboxConfig, WallClock,
};

const SCHED_SRC: &str = r#"
module Sched exposing (work, fetch_twice, fetch_or_default)

fetch_num : Int ->{} Int
foreign pure fetch_num from "host:async" "fetch_num"

sum_loop : Int -> Int -> Int
let rec sum_loop n acc =
    if n <= 0 then acc else sum_loop (n - 1) (acc + n)

work : Int -> Int
let work n =
    sum_loop n 0

fetch_twice : Int ->{} Int
let fetch_twice seed =
    let a = fetch_num seed
    let b = fetch_num (a + 1)
    a + b

fetch_or_default : Int ->{} Int
let fetch_or_default seed =
    fetch_num seed
"#;

const LIMITS_SRC: &str = r#"
module Limits exposing (spin, alloc_list, recurse, call_err)

may_fail : Int ->{} Int
foreign pure may_fail from "host" "may_fail"

spin : Int -> Int
let rec spin n =
    if n <= 0 then 0 else spin (n - 1) + 1

alloc_list : Int -> List Int -> List Int
let rec alloc_list n acc =
    if n <= 0 then acc else alloc_list (n - 1) ([n] ++ acc)

recurse : Int -> Int
let rec recurse n =
    if n <= 0 then 0 else 1 + recurse (n - 1)

call_err : Int ->{} Int
let call_err x =
    may_fail x
"#;

const NATIVE_FFI_SRC: &str = r#"
module NativeFfi exposing (read_abs)

native_c : Int ->{} Int
foreign pure native_c from "libc" "abs"

read_abs : Int ->{} Int
let read_abs x =
    native_c x
"#;

#[test]
fn non_blocking_step_interleaving_and_suspending_host_tasks() {
    let img = compile_library_image(&[("/Sched.fl", SCHED_SRC)]);
    let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());

    let recorded_tasks = Arc::new(Mutex::new(Vec::<(HostTaskId, i32)>::new()));
    let tasks_clone = Arc::clone(&recorded_tasks);
    vm.register_host_fn("host:async", "fetch_num", "Int -> Int", move |ctx, args| {
        let n = args[0].as_int().expect("int arg");
        let id = ctx.next_task_id();
        tasks_clone.lock().expect("lock").push((id, n));
        Ok(HostCallOutcome::Suspend(id))
    })
    .expect("register fetch_num");
    vm.load_image(&img).expect("load image");

    // 1. Frame-interleaving step(small_fuel) yields multiple times and completes.
    let work = vm.lookup_export("Sched", "work").expect("lookup work");
    let _handle = vm
        .start_call(&work, &[EmbedValue::Int(40)])
        .expect("start work");
    let mut yields = 0usize;
    let outcome = loop {
        match vm.step(25).expect("step work") {
            EmbedStepOutcome::Yielded { fuel_used } => {
                assert!(fuel_used > 0);
                yields += 1;
            }
            EmbedStepOutcome::Idle { .. } => panic!("pure loop should not idle"),
            EmbedStepOutcome::Completed(outcome) => break outcome,
        }
    };
    assert!(yields >= 2, "expected multiple yields, got {yields}");
    assert_eq!(outcome, CallOutcome::Returned(EmbedValue::Int(820)));

    // 2. Suspending host tasks: run_until_idle parks without blocking, wake resumes.
    let fetch_twice = vm
        .lookup_export("Sched", "fetch_twice")
        .expect("lookup fetch_twice");
    let _ = vm
        .start_call(&fetch_twice, &[EmbedValue::Int(10)])
        .expect("start fetch_twice");

    let EmbedStepOutcome::Idle {
        pending_host_tasks, ..
    } = vm.run_until_idle().expect("idle 1")
    else {
        panic!("expected Idle on first fetch_num");
    };
    assert_eq!(pending_host_tasks.len(), 1);
    let task1 = pending_host_tasks[0];
    assert_eq!(vm.pending_host_tasks(), vec![task1]);

    // Unknown task ID and wrong wake type fail without losing the parked task.
    assert_eq!(
        vm.wake_host_task(HostTaskId::new(999_999), &EmbedValue::Int(1)),
        Err(EmbedError::UnknownHostTask(HostTaskId::new(999_999)))
    );
    assert!(matches!(
        vm.wake_host_task(task1, &EmbedValue::String("bad".into())),
        Err(EmbedError::TypeMismatch { .. })
    ));
    assert_eq!(vm.pending_host_tasks(), vec![task1]);

    // Wake first task with 20 -> triggers second fetch_num(21).
    vm.wake_host_task(task1, &EmbedValue::Int(20))
        .expect("wake task1");
    let EmbedStepOutcome::Idle {
        pending_host_tasks: pending2,
        ..
    } = vm.run_until_idle().expect("idle 2")
    else {
        panic!("expected Idle on second fetch_num");
    };
    assert_eq!(pending2.len(), 1);
    let task2 = pending2[0];
    vm.wake_host_task(task2, &EmbedValue::Int(30))
        .expect("wake task2");

    let EmbedStepOutcome::Completed(final_outcome) = vm.run_until_idle().expect("complete") else {
        panic!("expected Completed after second wake");
    };
    assert_eq!(final_outcome, CallOutcome::Returned(EmbedValue::Int(50)));
    assert_eq!(
        recorded_tasks.lock().expect("lock").as_slice(),
        &[(task1, 10), (task2, 21)]
    );
    vm.shutdown().expect("zero leaks on shutdown");
}

#[test]
fn host_task_failure_and_abandon_cleanup() {
    let img = compile_library_image(&[("/Sched.fl", SCHED_SRC)]);
    let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());
    vm.register_host_fn("host:async", "fetch_num", "Int -> Int", |ctx, _| {
        Ok(HostCallOutcome::Suspend(ctx.next_task_id()))
    })
    .expect("register fetch_num");
    vm.load_image(&img).expect("load image");

    let fetch_err = vm
        .lookup_export("Sched", "fetch_or_default")
        .expect("lookup fetch_or_default");
    let _ = vm
        .start_call(&fetch_err, &[EmbedValue::Int(1)])
        .expect("start fetch_err");
    let EmbedStepOutcome::Idle {
        pending_host_tasks: err_tasks,
        ..
    } = vm.run_until_idle().expect("idle err")
    else {
        panic!("expected Idle");
    };
    vm.fail_host_task(err_tasks[0], &EmbedValue::String("network down".into()))
        .expect("fail host task");
    let EmbedStepOutcome::Completed(CallOutcome::TypedError(err_val)) =
        vm.run_until_idle().expect("complete err")
    else {
        panic!("expected TypedError outcome");
    };
    assert_eq!(err_val, EmbedValue::String("network down".into()));

    // abandon_call while parked on a host task releases everything with zero leaks.
    let _ = vm
        .start_call(&fetch_err, &[EmbedValue::Int(2)])
        .expect("start abandon");
    assert!(matches!(
        vm.run_until_idle().expect("idle abandon"),
        EmbedStepOutcome::Idle { .. }
    ));
    vm.abandon_call().expect("abandon parked call");
    assert!(!vm.has_active_call());
    vm.shutdown().expect("zero leaks on shutdown");
}

#[test]
fn sandbox_fuel_heap_stack_and_wall_time_limits() {
    let img = compile_library_image(&[("/Limits.fl", LIMITS_SRC)]);

    let mut vm_fuel = EmbeddedVm::new(SandboxConfig::untrusted().with_fuel(200));
    vm_fuel.load_image(&img).expect("load");
    let spin = vm_fuel.lookup_export("Limits", "spin").expect("spin");
    assert_eq!(
        vm_fuel
            .call(&spin, &[EmbedValue::Int(10_000)])
            .expect("fuel"),
        CallOutcome::LimitExceeded(LimitKind::Fuel)
    );
    vm_fuel.shutdown().expect("zero leaks after fuel");

    let mut vm_heap = EmbeddedVm::new(SandboxConfig::untrusted().with_heap_bytes(64 * 1024));
    vm_heap.load_image(&img).expect("load");
    let alloc_list = vm_heap
        .lookup_export("Limits", "alloc_list")
        .expect("alloc_list");
    assert_eq!(
        vm_heap
            .call(
                &alloc_list,
                // Peak live bytes during `[n] ++ acc` are ~32 * n bytes, so 2500
                // (~80 KiB) exceeds the 64 KiB cap without relying on ambient globals.
                &[EmbedValue::Int(2500), EmbedValue::List(vec![])]
            )
            .expect("heap"),
        CallOutcome::LimitExceeded(LimitKind::HeapMemory)
    );
    vm_heap.shutdown().expect("zero leaks after heap");

    let mut vm_stack = EmbeddedVm::new(SandboxConfig::untrusted().with_max_stack_depth(16));
    vm_stack.load_image(&img).expect("load");
    let recurse = vm_stack
        .lookup_export("Limits", "recurse")
        .expect("recurse");
    assert_eq!(
        vm_stack
            .call(&recurse, &[EmbedValue::Int(100)])
            .expect("stack"),
        CallOutcome::LimitExceeded(LimitKind::StackDepth)
    );
    vm_stack.shutdown().expect("zero leaks after stack");

    let clock = Arc::new(MockWallClock::new(0));
    let wall_clock: Arc<dyn WallClock> = Arc::clone(&clock) as Arc<dyn WallClock>;
    let mut cfg = SandboxConfig::untrusted().with_clock(Arc::clone(&wall_clock));
    cfg.limits = ResourceLimits::unlimited()
        .with_wall_time_ms(5)
        .with_clock(wall_clock);
    let mut vm_wall = EmbeddedVm::with_host_mode(HostMode::Deterministic, cfg);
    vm_wall.load_image(&img).expect("load");
    let spin_w = vm_wall.lookup_export("Limits", "spin").expect("spin");
    let _ = vm_wall
        .start_call(&spin_w, &[EmbedValue::Int(10_000)])
        .expect("start wall");
    assert!(matches!(
        vm_wall.step(10).expect("first slice"),
        EmbedStepOutcome::Yielded { .. }
    ));
    clock.advance(10);
    assert_eq!(
        vm_wall.step(10_000).expect("expired slice"),
        EmbedStepOutcome::Completed(CallOutcome::LimitExceeded(LimitKind::WallTime))
    );
    vm_wall.shutdown().expect("zero leaks after wall time");
}

#[test]
fn sync_host_errors_and_native_ffi_capability_denial() {
    let img = compile_library_image(&[("/Limits.fl", LIMITS_SRC)]);
    let mut vm_err = EmbeddedVm::new(SandboxConfig::untrusted());
    vm_err
        .register_host_fn("host", "may_fail", "Int -> Int", |_, args| {
            match args[0].as_int() {
                Some(0) => Ok(HostCallOutcome::TypedError(EmbedValue::String(
                    "zero rejected".into(),
                ))),
                Some(1) => Ok(HostCallOutcome::Ready(EmbedValue::String(
                    "wrong type".into(),
                ))),
                _ => Err("host boom".into()),
            }
        })
        .expect("register may_fail");
    vm_err.load_image(&img).expect("load");

    let call_err = vm_err
        .lookup_export("Limits", "call_err")
        .expect("call_err");
    assert_eq!(
        vm_err
            .call(&call_err, &[EmbedValue::Int(0)])
            .expect("typed err"),
        CallOutcome::TypedError(EmbedValue::String("zero rejected".into()))
    );
    assert!(matches!(
        vm_err
            .call(&call_err, &[EmbedValue::Int(1)])
            .expect("wrong type"),
        CallOutcome::Fault(_)
    ));
    assert!(matches!(
        vm_err
            .call(&call_err, &[EmbedValue::Int(2)])
            .expect("host boom"),
        CallOutcome::Fault(_)
    ));

    vm_err.shutdown().expect("zero leaks");

    // Native C FFI is denied at load time in a pure sandbox, and also denied at
    // call time if Ffi capability is revoked after loading.
    let ffi_img = compile_library_image(&[("/NativeFfi.fl", NATIVE_FFI_SRC)]);
    let mut vm_denied = EmbeddedVm::new(SandboxConfig::untrusted());
    assert!(matches!(
        vm_denied.load_image(&ffi_img),
        Err(EmbedError::CapabilityDenied {
            capability: Capability::Ffi,
            ..
        })
    ));
    vm_denied.shutdown().expect("zero leaks");

    let mut vm_revoked = EmbeddedVm::new(SandboxConfig::untrusted().allow(Capability::Ffi));
    vm_revoked.load_image(&ffi_img).expect("load with ffi");
    let read_abs = vm_revoked
        .lookup_export("NativeFfi", "read_abs")
        .expect("read_abs");
    vm_revoked.set_sandbox(SandboxConfig::untrusted());
    assert!(matches!(
        vm_revoked.call(&read_abs, &[EmbedValue::Int(-5)]),
        Err(EmbedError::CapabilityDenied {
            capability: Capability::Ffi,
            ..
        })
    ));
    vm_revoked.shutdown().expect("zero leaks");
}
