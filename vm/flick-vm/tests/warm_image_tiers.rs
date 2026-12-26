//! Regression tests for executing warm `.fvm` images (pre-initialized globals,
//! mutated `Ref` cells, migrated records, migrated pure globals, and heap
//! closures) across Reference, the Engine, and native code with zero heap leaks.

#[path = "warm_image_support/mod.rs"]
mod support;

use std::process::ExitCode;

use flick_core::ir::memory::{Name, Operation};
use flick_vm::image::{
    VmImage, execute_image_main_engine_with_sink, execute_image_main_native_with_sink,
    execute_image_main_with_sink, execute_sandboxed_image_main_engine_with_sink,
    execute_sandboxed_image_main_native_with_sink,
};
use flick_vm::quickbin::VmExecTier;
use flick_vm::reference::{Error, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::runner::run_standalone_image;
use flick_vm::sandbox::{
    Capability, CapabilitySet, LimitKind, ResourceLimits, SandboxConfig, verify_image,
};
use flick_vm::session::{
    EvalOutcome, MigrationBatchRequest, StateCellSpec, StateMigration, SwapBinding,
    SwapDefinitionsRequest, VmSession,
};
use flick_vm::stdlib::ConsoleSink;

use support::{
    build_program, closure_capture_program, endless_program, env_cap_program, fn_body, int_ty,
    let_, migrate_config_program, migrate_state_record_program, migrated_record_base_program,
    pure_fun, record_ty, ref_counter_program, swapped_migrated_main_program,
};

#[derive(Debug, Default)]
struct CaptureSink {
    stdout: String,
    stderr: String,
}

impl ConsoleSink for CaptureSink {
    fn write_stdout(&mut self, text: &str) {
        self.stdout.push_str(text);
    }

    fn write_stderr(&mut self, text: &str) {
        self.stderr.push_str(text);
    }
}

fn assert_all_tiers_int(image: &VmImage, entry: &Name, expected: i32) {
    for tier in ["reference", "engine", "native code"] {
        let mut heap = Heap::new();
        let mut sink = CaptureSink::default();
        let report = match tier {
            "reference" => execute_image_main_with_sink(
                &mut heap,
                image,
                entry,
                u64::MAX,
                HostMode::Deterministic,
                Vec::new(),
                &mut sink,
            ),
            "engine" => execute_image_main_engine_with_sink(
                &mut heap,
                image,
                entry,
                u64::MAX,
                HostMode::Deterministic,
                Vec::new(),
                &mut sink,
            ),
            "native code" => execute_image_main_native_with_sink(
                &mut heap,
                image,
                entry,
                u64::MAX,
                HostMode::Deterministic,
                Vec::new(),
                &mut sink,
            ),
            _ => unreachable!(),
        }
        .unwrap_or_else(|err| panic!("{tier} image execution failed: {err}"));

        match report.outcome {
            ProgramOutcome::Returned(val) => {
                assert_eq!(val, Value::Int(expected), "{tier} value mismatch");
                heap.drop_value(val).expect("drop return value");
            }
            other => panic!("{tier} expected Returned({expected}), got {other:?}"),
        }
        heap.finish()
            .unwrap_or_else(|leak| panic!("{tier} leaked heap objects: {leak}"));
    }
}

#[test]
fn warm_image_preserves_mutated_ref_and_drops_unused_globals_across_all_tiers() {
    let mut session = VmSession::new();
    let prog = ref_counter_program();
    session.load_program(&prog);

    for expected in 1..=3 {
        let bump_name = format!("bump_{expected}");
        let bump = build_program(
            vec![(0, prog.functions[&3].clone())],
            vec![("Repl", bump_name.as_str(), 0)],
        );
        let entry = Name::new("Repl", &bump_name);
        let out = session.eval_phrase(&bump, &entry, None, false, None);
        assert!(
            matches!(out, EvalOutcome::Value { ref rendered, .. } if rendered == &expected.to_string()),
            "expected bump {expected}, got {out:?}"
        );
    }

    // Initialize an unreachable heap string so teardown must drop unused warm globals.
    let touch = build_program(
        vec![(
            0,
            fn_body(
                vec![],
                vec![let_(0, Operation::Global(Name::new("App", "unused_box")))],
                0,
            ),
        )],
        vec![("Repl", "touch_unused", 0)],
    );
    let _ = session.eval_phrase(
        &touch,
        &Name::new("Repl", "touch_unused"),
        None,
        false,
        None,
    );

    let main_entry = Name::new("App", "main");
    let image = session
        .save_image(Some(main_entry.clone()))
        .expect("save warm image");
    assert!(image.has_initialized_globals());
    let decoded = VmImage::decode(&image.encode().expect("encode")).expect("decode");
    verify_image(&decoded).expect("verify warm image");

    // Warm `counter` (3) + lazily initialized `bonus` (10) = 13 on all three tiers.
    assert_all_tiers_int(&decoded, &main_entry, 13);

    let sandbox = SandboxConfig::unrestricted();
    for tier in [
        VmExecTier::Reference,
        VmExecTier::Engine,
        VmExecTier::EngineNative,
    ] {
        assert_eq!(
            run_standalone_image(&decoded, None, tier, &sandbox, Vec::new()),
            ExitCode::SUCCESS,
            "run_standalone_image failed on {tier:?}"
        );
    }

    session.shutdown().expect("clean session shutdown");
}

#[test]
fn warm_image_preserves_migrated_record_and_pure_global_across_all_tiers() {
    let mut session = VmSession::new();
    let main_entry = Name::new("App", "main");
    let out = session.eval_phrase(
        &migrated_record_base_program(),
        &main_entry,
        None,
        false,
        None,
    );
    assert!(
        matches!(out, EvalOutcome::Value { ref rendered, .. } if rendered == "8"),
        "expected initial 7 + 1 = 8, got {out:?}"
    );

    let old_state_ty = record_ty(&[("visits", int_ty())]);
    let new_state_ty = record_ty(&[("visits", int_ty()), ("bonus", int_ty())]);
    session
        .declare_state_cell(StateCellSpec {
            name: Name::new("App", "state"),
            ty: old_state_ty.clone(),
            is_ref: true,
        })
        .expect("declare state");
    session
        .declare_state_cell(StateCellSpec {
            name: Name::new("App", "config"),
            ty: int_ty(),
            is_ref: false,
        })
        .expect("declare config");

    let batch = MigrationBatchRequest::with_fuel(
        vec![
            StateMigration {
                cell: Name::new("App", "state"),
                old_ty: old_state_ty.clone(),
                new_ty: new_state_ty.clone(),
                migrate_scheme: Some(pure_fun(old_state_ty, new_state_ty)),
                migrate_entry: Name::new("Mig", "state_v2"),
                migrate_program: migrate_state_record_program(),
            },
            StateMigration {
                cell: Name::new("App", "config"),
                old_ty: int_ty(),
                new_ty: int_ty(),
                migrate_scheme: Some(pure_fun(int_ty(), int_ty())),
                migrate_entry: Name::new("Mig", "config_v2"),
                migrate_program: migrate_config_program(),
            },
        ],
        100_000,
    );
    let swap_req = SwapDefinitionsRequest::new(
        swapped_migrated_main_program(),
        vec![SwapBinding {
            name: main_entry.clone(),
            new_scheme: None,
        }],
    )
    .deferred();
    session
        .swap_with_migration(Some(swap_req), Some(&batch))
        .expect("swap + migrate");

    let image = session
        .save_image(Some(main_entry.clone()))
        .expect("save migrated warm image");
    let decoded = VmImage::decode(&image.encode().expect("encode")).expect("decode");
    verify_image(&decoded).expect("verify");

    // 7 (visits) + 100 (migrated bonus) + 42 (migrated pure global, NOT folded 1) = 149.
    assert_all_tiers_int(&decoded, &main_entry, 149);
    session.shutdown().expect("clean session shutdown");
}

#[test]
fn warm_image_restores_heap_closure_with_captures_across_all_tiers() {
    let mut session = VmSession::new();
    let _ = session.eval_phrase(
        &closure_capture_program(),
        &Name::new("App", "adder"),
        None,
        false,
        None,
    );

    let main_entry = Name::new("App", "main");
    let image = session
        .save_image(Some(main_entry.clone()))
        .expect("save closure warm image");
    let decoded = VmImage::decode(&image.encode().expect("encode")).expect("decode");
    verify_image(&decoded).expect("verify");

    assert_all_tiers_int(&decoded, &main_entry, 42);
    session.shutdown().expect("clean session shutdown");
}

#[test]
fn warm_image_sandbox_enforces_limits_without_leaks_on_the_engine() {
    let mut session = VmSession::new();
    let prog = ref_counter_program();
    let entry = Name::new("App", "main");
    let _ = session.eval_phrase(&prog, &Name::new("App", "unused_box"), None, false, None);
    let image = session.save_image(Some(entry.clone())).expect("save");
    let decoded = VmImage::decode(&image.encode().expect("encode")).expect("decode");

    let mut heap_limits = ResourceLimits::default();
    heap_limits.heap_bytes = Some(1);
    let tiny_heap = SandboxConfig {
        capabilities: CapabilitySet::all(),
        limits: heap_limits,
    };
    let mut fuel_limits = ResourceLimits::default();
    fuel_limits.fuel = Some(1000);
    let little_fuel = SandboxConfig {
        capabilities: CapabilitySet::all(),
        limits: fuel_limits,
    };

    let mut endless = VmSession::new();
    endless.load_program(&endless_program());
    let image = endless.save_image(Some(entry.clone())).expect("save");
    let endless_image = VmImage::decode(&image.encode().expect("encode")).expect("decode");

    for tier in ["engine", "native code"] {
        let mut heap = Heap::new();
        let mut sink = CaptureSink::default();
        let res = if tier == "engine" {
            execute_sandboxed_image_main_engine_with_sink(
                &mut heap,
                &decoded,
                &entry,
                HostMode::Deterministic,
                Vec::new(),
                &mut sink,
                &tiny_heap,
            )
        } else {
            execute_sandboxed_image_main_native_with_sink(
                &mut heap,
                &decoded,
                &entry,
                HostMode::Deterministic,
                Vec::new(),
                &mut sink,
                &tiny_heap,
            )
        };
        assert!(res.is_err(), "{tier} must reject warm heap over limit");
        heap.finish().expect("zero leaks on heap limit");

        let mut heap2 = Heap::new();
        let mut sink2 = CaptureSink::default();
        let rep = if tier == "engine" {
            execute_sandboxed_image_main_engine_with_sink(
                &mut heap2,
                &endless_image,
                &entry,
                HostMode::Deterministic,
                Vec::new(),
                &mut sink2,
                &little_fuel,
            )
        } else {
            execute_sandboxed_image_main_native_with_sink(
                &mut heap2,
                &endless_image,
                &entry,
                HostMode::Deterministic,
                Vec::new(),
                &mut sink2,
                &little_fuel,
            )
        }
        .expect("fuel limit report");
        assert!(
            matches!(
                rep.outcome,
                ProgramOutcome::Fault(Error::LimitExceeded(LimitKind::Fuel))
            ),
            "{tier} expected fuel limit fault, got {:?}",
            rep.outcome
        );
        heap2.finish().expect("zero leaks on fuel exhaustion");
    }

    endless.shutdown().expect("clean session");
    session.shutdown().expect("clean session");
}

#[test]
fn warm_image_sandbox_denies_capabilities_without_leaks_on_the_engine() {
    let cap_entry = Name::new("Cap", "main");
    let mut cap_session = VmSession::new();
    cap_session.load_program(&env_cap_program());
    let cap_img = cap_session
        .save_image(Some(cap_entry.clone()))
        .expect("save");
    let pure = SandboxConfig {
        capabilities: CapabilitySet::pure(),
        limits: ResourceLimits::default(),
    };
    for tier in ["engine", "native code"] {
        let mut heap = Heap::new();
        let mut sink = CaptureSink::default();
        let rep = if tier == "engine" {
            execute_sandboxed_image_main_engine_with_sink(
                &mut heap,
                &cap_img,
                &cap_entry,
                HostMode::Deterministic,
                Vec::new(),
                &mut sink,
                &pure,
            )
        } else {
            execute_sandboxed_image_main_native_with_sink(
                &mut heap,
                &cap_img,
                &cap_entry,
                HostMode::Deterministic,
                Vec::new(),
                &mut sink,
                &pure,
            )
        }
        .expect("capability denied report");
        assert!(
            matches!(
                rep.outcome,
                ProgramOutcome::Fault(Error::CapabilityDenied {
                    capability: Capability::Env,
                    ..
                })
            ),
            "{tier} expected CapabilityDenied(Env), got {:?}",
            rep.outcome
        );
        heap.finish().expect("zero leaks on denied capability");
    }

    cap_session.shutdown().expect("clean cap session");
}
