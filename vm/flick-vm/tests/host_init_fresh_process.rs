//! Fresh-process regression tests verifying that every public `flick_vm` facade
//! entrypoint installs process-wide native host hooks (`flick_vm_host::install`)
//! automatically when called as the very first VM operation in a new OS process.

#![cfg(all(feature = "native-host", not(target_arch = "wasm32")))]

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::path::Path;
use std::process::Command;
use std::slice;

use flick_core::ir::Lit;
use flick_core::ir::memory::{
    Block, Exit, Function, Global, HostPrimitive, HostServiceIntrinsic, Instruction, Intrinsic,
    Name, Operation, Program, ValueRep,
};
use flick_vm::engine::{self, native};
use flick_vm::image::{
    build_static_image, execute_image_main_engine_with_sink, execute_image_main_native_with_sink,
    execute_image_main_with_sink, execute_sandboxed_image_main_engine_with_sink_measured,
};
use flick_vm::reference::{
    self, Heap, HostMode, ProgramOutcome, SessionPersistentState, Value, allocate_execution_id,
};
use flick_vm::sandbox::SandboxConfig;
use flick_vm::stdlib::{self, ConsoleSink, HostContext, HostServices};

const CASE_ENV: &str = "FLICK_VM_FRESH_HOST_CASE";
const PROBE_ENV_KEY: &str = "FLICK_VM_FRESH_PROBE_KEY";
const PROBE_ENV_VAL: &str = "fresh-host-ok";

const FRESH_CASES: &[&str] = &[
    "image_native_cold",
    "image_engine_cold",
    "image_reference_cold",
    "image_engine_measured_cold",
    "engine_execute_main",
    "engine_native_execute_main",
    "engine_session_persistent",
    "reference_execute_main",
    "stdlib_host_services_before_eval",
    #[cfg(feature = "http")]
    "image_native_cold_http",
    #[cfg(feature = "http")]
    "engine_execute_http",
];

#[derive(Debug, Default)]
struct NullSink;

impl ConsoleSink for NullSink {
    fn write_stdout(&mut self, _text: &str) {}
    fn write_stderr(&mut self, _text: &str) {}
}

fn let_(binding: u32, value: Operation) -> Instruction {
    Instruction::Let { binding, value }
}

/// Builds a minimal memory-IR program whose `App.Main.main` reads `env_key`
/// via `HostPrimitive::Env` and checks `path` via `HostServiceIntrinsic::FsExists`,
/// returning `(Option String, Result Bool _)`.
fn fs_and_env_program(env_key: &str, path: &str) -> Program {
    let main_fn = Function {
        params: vec![],
        body: Block {
            instructions: vec![
                let_(0, Operation::Literal(Lit::String(env_key.to_owned()))),
                let_(
                    1,
                    Operation::Intrinsic {
                        kind: Intrinsic::Host(HostPrimitive::Env),
                        args: vec![0],
                    },
                ),
                let_(2, Operation::Literal(Lit::String(path.to_owned()))),
                let_(
                    3,
                    Operation::Intrinsic {
                        kind: Intrinsic::HostService(HostServiceIntrinsic::FsExists),
                        args: vec![2],
                    },
                ),
                let_(
                    4,
                    Operation::Construct {
                        tag: "$tuple".into(),
                        fields: vec![1, 3],
                        rep: ValueRep::Cell,
                        layout: None,
                    },
                ),
            ],
            exit: Exit::Return(4),
        },
    };
    Program {
        functions: BTreeMap::from([(0, main_fn)]),
        globals: vec![Global {
            name: Name::new("App.Main", "main"),
            initializer: 0,
        }],
        ..Program::default()
    }
}

/// Builds a minimal memory-IR program that binds an ephemeral loopback HTTP
/// listener via `HttpBind` and immediately closes it via `HttpClose`.
#[cfg(feature = "http")]
fn http_bind_close_program() -> Program {
    let main_fn = Function {
        params: vec![],
        body: Block {
            instructions: vec![
                let_(0, Operation::Literal(Lit::String("127.0.0.1".to_owned()))),
                let_(1, Operation::Literal(Lit::Float(0.0))),
                let_(
                    2,
                    Operation::Construct {
                        tag: "Prelude.Option.None".into(),
                        fields: vec![],
                        rep: ValueRep::Cell,
                        layout: None,
                    },
                ),
                let_(
                    3,
                    Operation::Record {
                        fields: vec![
                            ("gracefulShutdownTimeout".to_owned(), 2),
                            ("host".to_owned(), 0),
                            ("port".to_owned(), 1),
                        ],
                        rep: ValueRep::Cell,
                    },
                ),
                let_(4, Operation::Literal(Lit::Unit)),
                let_(5, Operation::Literal(Lit::Unit)),
                let_(
                    6,
                    Operation::Intrinsic {
                        kind: Intrinsic::HostService(HostServiceIntrinsic::HttpBind),
                        args: vec![3, 4, 5],
                    },
                ),
                let_(
                    7,
                    Operation::Project {
                        object: 6,
                        field: 0,
                        rep: ValueRep::Cell,
                    },
                ),
                Instruction::Drop(6),
                let_(
                    8,
                    Operation::Project {
                        object: 7,
                        field: 0,
                        rep: ValueRep::Cell,
                    },
                ),
                Instruction::Drop(7),
                let_(
                    9,
                    Operation::Intrinsic {
                        kind: Intrinsic::HostService(HostServiceIntrinsic::HttpClose),
                        args: vec![8],
                    },
                ),
            ],
            exit: Exit::Return(9),
        },
    };
    Program {
        functions: BTreeMap::from([(0, main_fn)]),
        globals: vec![Global {
            name: Name::new("App.Main", "main"),
            initializer: 0,
        }],
        ..Program::default()
    }
}

fn assert_fs_and_env_outcome(heap: &mut Heap, outcome: ProgramOutcome, case: &str) {
    let value = match outcome {
        ProgramOutcome::Returned(val) => val,
        other => panic!("{case}: expected Returned, got {other:?}"),
    };
    let env_opt = heap.project(&value, 0).expect("tuple[0]");
    let env_val = heap.project(&env_opt, 0).expect("Some(env)");
    assert_eq!(
        heap.string(&env_val).expect("env string"),
        PROBE_ENV_VAL,
        "{case}: live OS env lookup should observe child process env"
    );
    let fs_res = heap.project(&value, 1).expect("tuple[1]");
    let exists = heap.project(&fs_res, 0).expect("Ok(bool)");
    assert_eq!(
        exists,
        Value::Bool(true),
        "{case}: live OS FsExists should return Ok(true) for CARGO_MANIFEST_DIR"
    );
    heap.drop_values(vec![value, env_opt, env_val, fs_res, exists])
        .expect("drop returned values");
    heap.finish().expect("zero leaks");
}

#[cfg(feature = "http")]
fn assert_http_closed_outcome(heap: &mut Heap, outcome: ProgramOutcome, case: &str) {
    let value = match outcome {
        ProgramOutcome::Returned(val) => val,
        other => panic!("{case}: expected Returned(Bool(true)), got {other:?}"),
    };
    assert_eq!(
        value,
        Value::Bool(true),
        "{case}: HttpBind + HttpClose should complete cleanly"
    );
    heap.finish().expect("zero leaks");
}

fn probe_dir() -> String {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .to_string_lossy()
        .into_owned()
}

fn run_image_case(case: &str, program: Program, entry: &Name) {
    let mut heap = Heap::new();
    let mut sink = NullSink;
    let image =
        build_static_image(program, vec![], Some(entry.clone()), None).expect("build cold image");
    let report = match case {
        "image_native_cold" => execute_image_main_native_with_sink(
            &mut heap,
            &image,
            entry,
            u64::MAX,
            HostMode::LiveOs,
            vec![],
            &mut sink,
        )
        .expect("execute cold native image"),
        "image_engine_cold" => execute_image_main_engine_with_sink(
            &mut heap,
            &image,
            entry,
            u64::MAX,
            HostMode::LiveOs,
            vec![],
            &mut sink,
        )
        .expect("execute cold engine image"),
        "image_reference_cold" => execute_image_main_with_sink(
            &mut heap,
            &image,
            entry,
            u64::MAX,
            HostMode::LiveOs,
            vec![],
            &mut sink,
        )
        .expect("execute cold reference image"),
        "image_engine_measured_cold" => {
            let sandbox = SandboxConfig::unrestricted();
            execute_sandboxed_image_main_engine_with_sink_measured(
                &mut heap,
                &image,
                entry,
                HostMode::LiveOs,
                vec![],
                &mut sink,
                &sandbox,
            )
            .expect("execute measured cold engine image")
            .0
        }
        other => panic!("unexpected image case: {other}"),
    };
    assert_fs_and_env_outcome(&mut heap, report.outcome, case);
}

fn run_tier_case(case: &str, program: &Program, entry: &Name) {
    let mut heap = Heap::new();
    let report = match case {
        "engine_execute_main" => engine::execute_main_program_outcome_with_host(
            &mut heap,
            program,
            entry,
            u64::MAX,
            HostMode::LiveOs,
        )
        .expect("execute engine main"),
        "engine_native_execute_main" => native::execute_main_program_outcome_with_args(
            &mut heap,
            program,
            entry,
            u64::MAX,
            HostMode::LiveOs,
            vec![],
        )
        .expect("execute native main"),
        "engine_session_persistent" => {
            let prepared = engine::session::prepare_session(program, entry, None, &BTreeSet::new())
                .expect("prepare session");
            let mut persistent = SessionPersistentState::default();
            engine::session::execute_prepared_main_with_persistent(
                &mut heap,
                &prepared,
                None,
                allocate_execution_id(),
                &mut persistent,
                false,
                u64::MAX,
                HostMode::LiveOs,
                vec![],
                None,
                None,
            )
        }
        "reference_execute_main" => reference::execute_main_program_outcome_with_host(
            &mut heap,
            program,
            entry,
            u64::MAX,
            HostMode::LiveOs,
        ),
        other => panic!("unexpected tier case: {other}"),
    };
    assert_fs_and_env_outcome(&mut heap, report.outcome, case);
}

fn run_stdlib_case(dir: String) {
    let mut heap = Heap::new();
    let mut services = HostServices::new();
    let mut fuel = 10_000;
    let mut stdout = String::new();
    let key = heap
        .literal(&Lit::String(PROBE_ENV_KEY.to_owned()))
        .expect("key");
    let path = heap.literal(&Lit::String(dir)).expect("path");
    let (env_opt, fs_res) = {
        let mut ctx = HostContext::new(&mut fuel, HostMode::LiveOs, &mut stdout)
            .with_host_services(&mut services);
        let env_opt = stdlib::host::run_with_hooks(&mut heap, HostPrimitive::Env, &key, &mut ctx)
            .expect("host::run_with_hooks Env");
        let fs_res = stdlib::host::run_service_with_hooks(
            &mut heap,
            HostServiceIntrinsic::FsExists,
            slice::from_ref(&path),
            &mut ctx,
        )
        .expect("host::run_service_with_hooks FsExists");
        (env_opt, fs_res)
    };
    let env_val = heap.project(&env_opt, 0).expect("Some(env)");
    assert_eq!(heap.string(&env_val).expect("env"), PROBE_ENV_VAL);
    let exists = heap.project(&fs_res, 0).expect("Ok(bool)");
    assert_eq!(exists, Value::Bool(true));
    heap.drop_values(vec![key, path, env_opt, env_val, fs_res, exists])
        .expect("drop values");
    heap.finish().expect("zero leaks");
}

#[cfg(feature = "http")]
fn run_http_case(case: &str, entry: &Name) {
    let mut heap = Heap::new();
    let mut sink = NullSink;
    let http_prog = http_bind_close_program();
    let report = match case {
        "image_native_cold_http" => {
            let image = build_static_image(http_prog, vec![], Some(entry.clone()), None)
                .expect("build cold http image");
            execute_image_main_native_with_sink(
                &mut heap,
                &image,
                entry,
                u64::MAX,
                HostMode::LiveOs,
                vec![],
                &mut sink,
            )
            .expect("execute cold http image")
        }
        "engine_execute_http" => engine::execute_main_program_outcome_with_host(
            &mut heap,
            &http_prog,
            entry,
            u64::MAX,
            HostMode::LiveOs,
        )
        .expect("execute engine http"),
        other => panic!("unexpected http case: {other}"),
    };
    assert_http_closed_outcome(&mut heap, report.outcome, case);
}

fn run_case(case: &str) {
    let entry = Name::new("App.Main", "main");
    let dir = probe_dir();
    match case {
        "image_native_cold"
        | "image_engine_cold"
        | "image_reference_cold"
        | "image_engine_measured_cold" => {
            run_image_case(case, fs_and_env_program(PROBE_ENV_KEY, &dir), &entry);
        }
        "engine_execute_main"
        | "engine_native_execute_main"
        | "engine_session_persistent"
        | "reference_execute_main" => {
            run_tier_case(case, &fs_and_env_program(PROBE_ENV_KEY, &dir), &entry);
        }
        "stdlib_host_services_before_eval" => run_stdlib_case(dir),
        #[cfg(feature = "http")]
        "image_native_cold_http" | "engine_execute_http" => run_http_case(case, &entry),
        other => panic!("unknown fresh-process test case: {other}"),
    }
}

#[test]
fn fresh_process_child_dispatcher() {
    if let Ok(case) = env::var(CASE_ENV) {
        run_case(&case);
    }
}

#[test]
fn every_facade_entrypoint_initializes_native_host_in_a_fresh_process() {
    if env::var_os(CASE_ENV).is_some() {
        return;
    }
    let exe = env::current_exe().expect("current test executable");

    for &case in FRESH_CASES {
        let output = Command::new(&exe)
            .args(["--exact", "fresh_process_child_dispatcher", "--nocapture"])
            .env(CASE_ENV, case)
            .env(PROBE_ENV_KEY, PROBE_ENV_VAL)
            .output()
            .unwrap_or_else(|err| panic!("spawn fresh-process test `{case}`: {err}"));
        assert!(
            output.status.success(),
            "fresh-process host initialization failed for `{case}` (status {}):\nstdout:\n{}\nstderr:\n{}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
    }
}
