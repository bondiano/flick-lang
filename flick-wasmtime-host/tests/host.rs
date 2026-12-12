#![cfg(not(target_arch = "wasm32"))]

use std::mem::size_of;
#[cfg(not(feature = "cache"))]
use std::path::PathBuf;
use std::thread;
use std::time::Duration;

use flick_wasmtime_host::wasmtime::{Error, Instance, Module, Store};
use flick_wasmtime_host::{
    Cancellation, EngineSpec, MemoryLimits, OptLevel, build_engine, describe_trap, memory_limits,
    prepare_epoch, prepare_fuel, sha256_hex, verify_sha256_pin, version_in_range,
};

#[test]
fn engine_spec_supports_opt_levels_nan_canonicalization_and_stack_bounds() {
    for opt_level in [
        None,
        Some(OptLevel::None),
        Some(OptLevel::Speed),
        Some(OptLevel::SpeedAndSize),
    ] {
        let engine = build_engine(&EngineSpec {
            opt_level,
            nan_canonicalization: true,
            max_wasm_stack: Some(1 << 20),
            async_stack_size: Some(2 << 20),
            ..EngineSpec::default()
        })
        .expect("valid engine configuration");
        let bytes =
            wat::parse_str(r#"(module (func (export "id") (param i32) (result i32) local.get 0))"#)
                .expect("valid wat");
        let module = Module::new(&engine, bytes).expect("compile core module");
        let mut store = Store::new(&engine, ());
        let instance = Instance::new(&mut store, &module, &[]).expect("instantiate");
        let id = instance
            .get_typed_func::<i32, i32>(&mut store, "id")
            .expect("typed export");
        assert_eq!(id.call(&mut store, 42).expect("call"), 42);
    }

    let invalid = build_engine(&EngineSpec {
        max_wasm_stack: Some(4 << 20),
        async_stack_size: Some(1 << 20),
        ..EngineSpec::default()
    });
    assert!(
        invalid.is_err(),
        "max_wasm_stack larger than async_stack_size must fail"
    );
}

#[test]
fn engine_spec_controls_multi_value_and_tail_call() {
    let multi_value_wasm = wat::parse_str(
        r#"(module (func (export "pair") (result i32 i32) i32.const 3 i32.const 4))"#,
    )
    .expect("multi-value wat");

    let disabled = build_engine(&EngineSpec {
        multi_value: Some(false),
        ..EngineSpec::default()
    })
    .expect("engine");
    assert!(Module::new(&disabled, &multi_value_wasm).is_err());

    let enabled = build_engine(&EngineSpec {
        multi_value: Some(true),
        ..EngineSpec::default()
    })
    .expect("engine");
    let module = Module::new(&enabled, &multi_value_wasm).expect("multi-value enabled");
    let mut store = Store::new(&enabled, ());
    let instance = Instance::new(&mut store, &module, &[]).expect("instantiate");
    let pair = instance
        .get_typed_func::<(), (i32, i32)>(&mut store, "pair")
        .expect("pair");
    assert_eq!(pair.call(&mut store, ()).expect("call"), (3, 4));

    let tail_call_wasm = wat::parse_str(
        r#"(module
          (func $target (param i32) (result i32) local.get 0)
          (func (export "go") (param i32) (result i32) local.get 0 return_call $target))"#,
    )
    .expect("tail-call wat");

    let no_tail = build_engine(&EngineSpec {
        tail_call: Some(false),
        ..EngineSpec::default()
    })
    .expect("engine");
    assert!(Module::new(&no_tail, &tail_call_wasm).is_err());

    let with_tail = build_engine(&EngineSpec {
        tail_call: Some(true),
        ..EngineSpec::default()
    })
    .expect("engine");
    let module = Module::new(&with_tail, &tail_call_wasm).expect("tail-call enabled");
    let mut store = Store::new(&with_tail, ());
    let instance = Instance::new(&mut store, &module, &[]).expect("instantiate");
    let go = instance
        .get_typed_func::<i32, i32>(&mut store, "go")
        .expect("go");
    assert_eq!(go.call(&mut store, 99).expect("call"), 99);
}

#[test]
fn fuel_exhaustion_is_described_clearly() {
    let engine = build_engine(&EngineSpec {
        consume_fuel: true,
        ..EngineSpec::default()
    })
    .expect("engine");
    let bytes =
        wat::parse_str(r#"(module (func (export "spin") (loop $l br $l)))"#).expect("spin wat");
    let module = Module::new(&engine, bytes).expect("module");
    let mut store = Store::new(&engine, ());
    prepare_fuel(&mut store, 1_000).expect("fuel");
    let instance = Instance::new(&mut store, &module, &[]).expect("instance");
    let spin = instance
        .get_typed_func::<(), ()>(&mut store, "spin")
        .expect("spin");
    let err = spin.call(&mut store, ()).expect_err("must exhaust fuel");
    assert_eq!(describe_trap(&err), "ran out of its fuel");
}

#[test]
fn memory_and_table_growth_share_one_store_budget() {
    let engine = build_engine(&EngineSpec::default()).expect("engine");

    // Growing linear memory past 64 KiB traps with memory exhaustion.
    let mem_grow = wat::parse_str(
        r#"(module
          (memory 0)
          (func (export "grow") (result i32) i32.const 1 memory.grow))"#,
    )
    .expect("mem grow wat");
    let module = Module::new(&engine, mem_grow).expect("module");
    let mut store = Store::new(&engine, memory_limits(64 << 10));
    store.limiter(|limits| limits);
    let instance = Instance::new(&mut store, &module, &[]).expect("instance");
    let grow = instance
        .get_typed_func::<(), i32>(&mut store, "grow")
        .expect("grow");
    assert_eq!(grow.call(&mut store, ()).expect("first page fits"), 0);
    assert_eq!(store.data().remaining(), 0);
    let err = grow
        .call(&mut store, ())
        .expect_err("second page exceeds budget");
    assert_eq!(describe_trap(&err), "ran out of its memory");

    // Growing a table past the remaining byte budget traps as well.
    let half_entries = (32 << 10) / size_of::<usize>();
    let table_grow = wat::parse_str(format!(
        r#"(module
          (table 0 funcref)
          (func (export "grow") (result i32) ref.null func i32.const {half_entries} table.grow))"#
    ))
    .expect("table grow wat");
    let module = Module::new(&engine, table_grow).expect("module");
    let mut store = Store::new(&engine, MemoryLimits::new(48 << 10));
    store.limiter(|limits| limits);
    let instance = Instance::new(&mut store, &module, &[]).expect("instance");
    let grow = instance
        .get_typed_func::<(), i32>(&mut store, "grow")
        .expect("grow");
    assert_eq!(grow.call(&mut store, ()).expect("first 32 KiB fits"), 0);
    let err = grow
        .call(&mut store, ())
        .expect_err("second 32 KiB exceeds 48 KiB budget");
    assert_eq!(describe_trap(&err), "ran out of its memory");

    // One 64 KiB memory + one non-empty table cannot pass a 64 KiB shared budget.
    let combined = wat::parse_str(
        "(module
          (memory 1)
          (table 1 funcref))",
    )
    .expect("combined wat");
    let module = Module::new(&engine, combined).expect("module");
    let mut store = Store::new(&engine, memory_limits(64 << 10));
    store.limiter(|limits| limits);
    let err = Instance::new(&mut store, &module, &[])
        .expect_err("memory + table exceed combined 64 KiB budget");
    assert_eq!(describe_trap(&err), "ran out of its memory");
}

#[test]
fn cancellation_stops_an_active_loop_without_affecting_other_stores() {
    let engine = build_engine(&EngineSpec {
        epoch_interruption: true,
        ..EngineSpec::default()
    })
    .expect("engine");
    let other_engine = build_engine(&EngineSpec {
        epoch_interruption: true,
        ..EngineSpec::default()
    })
    .expect("other engine");

    let cancel = Cancellation::new(&engine);
    let mut wrong_store = Store::new(&other_engine, ());
    assert_eq!(
        cancel
            .enter(&mut wrong_store)
            .expect_err("mismatched engine"),
        "cancellation token belongs to another engine"
    );

    let spin_wasm =
        wat::parse_str(r#"(module (func (export "spin") (loop $l br $l)))"#).expect("spin wat");
    let module = Module::new(&engine, spin_wasm).expect("module");
    let worker_engine = engine.clone();
    let worker_cancel = cancel.clone();
    let worker = thread::spawn(move || {
        let mut store = Store::new(&worker_engine, ());
        prepare_epoch(&mut store);
        let _active = worker_cancel.enter(&mut store).expect("enter");
        let instance = Instance::new(&mut store, &module, &[]).expect("instance");
        let spin = instance
            .get_typed_func::<(), ()>(&mut store, "spin")
            .expect("spin");
        spin.call(&mut store, ())
    });

    thread::sleep(Duration::from_millis(10));
    cancel.cancel();
    assert!(cancel.is_cancelled());
    assert_eq!(
        cancel.check().expect_err("cancelled"),
        "component call cancelled"
    );

    let err = worker
        .join()
        .expect("worker thread")
        .expect_err("loop must be cancelled");
    assert_eq!(describe_trap(&err), "component call cancelled");

    // Another store using an uncancelled token on the same engine still runs.
    let ok_wasm =
        wat::parse_str(r#"(module (func (export "ok") (result i32) i32.const 7))"#).expect("wat");
    let ok_module = Module::new(&engine, ok_wasm).expect("module");
    let fresh_cancel = Cancellation::new(&engine);
    let mut store = Store::new(&engine, ());
    prepare_epoch(&mut store);
    let _active = fresh_cancel.enter(&mut store).expect("enter");
    let instance = Instance::new(&mut store, &ok_module, &[]).expect("instance");
    let ok = instance
        .get_typed_func::<(), i32>(&mut store, "ok")
        .expect("ok");
    assert_eq!(ok.call(&mut store, ()).expect("call"), 7);
}

#[test]
fn describe_trap_covers_stack_overflow_unreachable_and_budget_messages() {
    let engine = build_engine(&EngineSpec::default()).expect("engine");

    let recurse = wat::parse_str(r#"(module (func $f (export "f") call $f))"#).expect("wat");
    let module = Module::new(&engine, recurse).expect("module");
    let mut store = Store::new(&engine, ());
    let instance = Instance::new(&mut store, &module, &[]).expect("instance");
    let f = instance
        .get_typed_func::<(), ()>(&mut store, "f")
        .expect("f");
    let err = f.call(&mut store, ()).expect_err("stack overflow");
    assert_eq!(describe_trap(&err), "ran out of its stack");

    let trap = wat::parse_str(r#"(module (func (export "boom") unreachable))"#).expect("wat");
    let module = Module::new(&engine, trap).expect("module");
    let mut store = Store::new(&engine, ());
    let instance = Instance::new(&mut store, &module, &[]).expect("instance");
    let boom = instance
        .get_typed_func::<(), ()>(&mut store, "boom")
        .expect("boom");
    let err = boom.call(&mut store, ()).expect_err("unreachable");
    assert!(describe_trap(&err).starts_with("trapped: "));

    assert_eq!(
        describe_trap(&Error::msg("component memory budget exceeded")),
        "ran out of its memory"
    );
    assert_eq!(
        describe_trap(&Error::msg("component table size overflow")),
        "ran out of its memory"
    );
    assert_eq!(
        describe_trap(&Error::msg("component call cancelled")),
        "component call cancelled"
    );
    assert_eq!(
        describe_trap(&Error::msg(
            "fuel allocated for hostcalls has been exhausted"
        )),
        "exceeded its output limit"
    );
}

#[test]
fn pin_helpers_are_usable_from_crate_root() {
    let digest = sha256_hex(b"hello");
    assert_eq!(verify_sha256_pin(b"hello", &digest), Ok(digest));
    assert!(verify_sha256_pin(b"world", &"0".repeat(64)).is_err());
    assert!(version_in_range("0.1.0", "0.2.0", "0.1.5"));
    assert!(!version_in_range("0.1.0", "0.2.0", "0.2.0"));
}

#[cfg(not(feature = "component-model"))]
#[test]
fn component_model_spec_fails_without_feature() {
    let err = build_engine(&EngineSpec {
        component_model: true,
        ..EngineSpec::default()
    })
    .expect_err("component-model feature disabled");
    assert!(err.contains("component-model"));
}

#[cfg(feature = "component-model")]
#[test]
fn component_model_prepare_enforces_output_transfer_limit() {
    use flick_wasmtime_host::prepare;
    use flick_wasmtime_host::wasmtime::component::{Component, Linker};

    let engine = build_engine(&EngineSpec {
        consume_fuel: true,
        epoch_interruption: true,
        component_model: true,
        ..EngineSpec::default()
    })
    .expect("component engine");

    let mut entries = String::new();
    for _ in 0..32 {
        entries.push_str("\\00\\10\\00\\00\\00\\10\\00\\00");
    }
    let bytes = wat::parse_str(format!(
        r#"(component
      (core module $m
        (memory (export "memory") 1)
        (data (i32.const 0) "\10\00\00\00\20\00\00\00")
        (data (i32.const 16) "{entries}")
        (func (export "reply") (result i32) i32.const 0))
      (core instance $i (instantiate $m))
      (type $bytes (list u8))
      (type $reply (list $bytes))
      (func (export "reply") (result $reply)
        (canon lift (core func $i "reply") (memory $i "memory"))))"#
    ))
    .expect("component wat");
    let component = Component::new(&engine, bytes).expect("component");

    let mut store = Store::new(&engine, memory_limits(64 << 10));
    store.limiter(|limits| limits);
    prepare(&mut store, 100_000, 8 << 10).expect("prepare");
    let instance = Linker::new(&engine)
        .instantiate(&mut store, &component)
        .expect("instantiate");
    let reply = instance
        .get_typed_func::<(), (Vec<Vec<u8>>,)>(&mut store, "reply")
        .expect("reply");
    let err = reply
        .call(&mut store, ())
        .expect_err("128 KiB exceeds 8 KiB output budget");
    assert_eq!(describe_trap(&err), "exceeded its output limit");
}

#[cfg(not(feature = "cache"))]
#[test]
fn cache_dir_spec_fails_without_feature() {
    let err = build_engine(&EngineSpec {
        cache_dir: Some(PathBuf::from("/tmp/flick-wasmtime-host-test-cache")),
        ..EngineSpec::default()
    })
    .expect_err("cache feature disabled");
    assert!(err.contains("cache"));
}

#[cfg(feature = "cache")]
#[test]
fn cache_dir_spec_builds_engine_with_feature() {
    use std::{env, fs, process};

    let dir = env::temp_dir().join(format!("flick-wasmtime-host-cache-{}", process::id()));
    let _ = fs::create_dir_all(&dir);
    let engine = build_engine(&EngineSpec {
        cache_dir: Some(dir.clone()),
        ..EngineSpec::default()
    })
    .expect("cached engine");
    let bytes =
        wat::parse_str(r#"(module (func (export "n") (result i32) i32.const 1))"#).expect("wat");
    let _ = Module::new(&engine, bytes).expect("module");
    let _ = fs::remove_dir_all(&dir);
}
