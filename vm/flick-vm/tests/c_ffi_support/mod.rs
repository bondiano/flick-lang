//! Shared fixture builders (the C99 fixture on Unix, the Rust sample library
//! everywhere) and the multi-tier compilation/execution harness of the C FFI tests.
#![cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
#![allow(dead_code)]

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
#[cfg(unix)]
use std::process;
use std::process::Command;
use std::slice;
use std::sync::{Mutex, MutexGuard, OnceLock, PoisonError};

use flick_core::diagnostics::{Diagnostic, Severity};
use flick_core::ir::memory::{Name, Program};
use flick_core::project::{self, Host, TargetOverride};
use flick_core::repl::lower_compilation;
use flick_core::source::SourceMap;
use flick_vm::engine::{self, native};
use flick_vm::reference::{self, ExecutionReport, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::runner::StdioConsoleSink;
use flick_vm::sandbox::SandboxConfig;

static FIXTURE_LIB: OnceLock<PathBuf> = OnceLock::new();
static SAMPLE_DIR: OnceLock<PathBuf> = OnceLock::new();
static C_STATE_MUTEX: Mutex<()> = Mutex::new(());

pub fn lock_c_state() -> MutexGuard<'static, ()> {
    C_STATE_MUTEX.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Compiles `tests/fixtures/c_abi_fixture.c` once into a shared library and returns its path.
#[cfg(unix)]
pub fn fixture_dylib_path() -> &'static Path {
    FIXTURE_LIB
        .get_or_init(|| {
            let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
            let c_src = manifest_dir.join("tests/fixtures/c_abi_fixture.c");
            let out_dir = env::temp_dir().join(format!("flick_vm_c_abi_test_{}", process::id()));
            fs::create_dir_all(&out_dir).expect("create temp dir for C fixture");
            let lib_name = format!("libc_abi_fixture.{}", env::consts::DLL_EXTENSION);
            let out_lib = out_dir.join(lib_name);

            let cc = env::var("CC").unwrap_or_else(|_| "cc".to_owned());
            let mut cmd = Command::new(&cc);
            cmd.arg("-std=c99")
                .arg("-O2")
                .arg("-Wall")
                .arg("-Wextra")
                .arg("-Werror")
                .arg("-fPIC")
                .arg("-pthread");
            if cfg!(target_os = "macos") {
                cmd.arg("-dynamiclib");
            } else {
                cmd.arg("-shared");
            }
            let output = cmd
                .arg(&c_src)
                .arg("-o")
                .arg(&out_lib)
                .output()
                .unwrap_or_else(|e| panic!("failed to invoke C compiler `{cc}`: {e}"));
            assert!(
                output.status.success(),
                "compiling {} failed:\nstdout: {}\nstderr: {}",
                c_src.display(),
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            out_lib
        })
        .as_path()
}

struct MemHost {
    files: BTreeMap<PathBuf, Vec<u8>>,
}

impl Host for MemHost {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if let Some(bytes) = self.files.get(path) {
            return Ok(bytes.clone());
        }
        fs::read(path)
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
}

pub struct LoweredVm {
    pub program: Program,
    pub entry: Name,
    pub root: Option<Name>,
    pub sources: SourceMap,
}

/// Builds `vm/tests/ffi-sample`, the C-ABI library written in Rust, once with
/// cargo and returns the directory that holds it. Its own target directory
/// keeps the build off the lock of the `cargo test` that runs this.
pub fn sample_dylib_dir() -> &'static Path {
    SAMPLE_DIR
        .get_or_init(|| {
            let target_dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("ffi-sample");
            let output = Command::new(env!("CARGO"))
                .args(["build", "-p", "flick-test-ffi-sample"])
                .env("CARGO_TARGET_DIR", &target_dir)
                .output()
                .expect("invoke cargo build -p flick-test-ffi-sample");
            assert!(
                output.status.success(),
                "cargo build -p flick-test-ffi-sample failed:\n{}",
                String::from_utf8_lossy(&output.stderr)
            );
            let dir = target_dir.join("debug");
            let lib = dir.join(format!(
                "{}flick_test_ffi_sample.{}",
                env::consts::DLL_PREFIX,
                env::consts::DLL_EXTENSION
            ));
            assert!(lib.is_file(), "expected {}", lib.display());
            dir
        })
        .as_path()
}

/// Compiles `source` as `App.Main` from `Main.fl` in the sample library's
/// directory, where `./flick_test_ffi_sample` names the library.
pub fn compile_sample_source(source: &str) -> LoweredVm {
    compile_sample_source_result(source)
        .unwrap_or_else(|diags| panic!("expected clean VM compile, got: {diags:#?}"))
}

pub fn compile_sample_source_result(source: &str) -> Result<LoweredVm, Vec<Diagnostic>> {
    compile_vm_source_in(sample_dylib_dir(), source)
}

#[cfg(unix)]
pub fn compile_vm_source_result(source: &str) -> Result<LoweredVm, Vec<Diagnostic>> {
    compile_vm_source_in(fixture_dylib_path().parent().expect("fixture dir"), source)
}

fn compile_vm_source_in(dir: &Path, source: &str) -> Result<LoweredVm, Vec<Diagnostic>> {
    let main_path = dir.join("Main.fl");
    let mut files = BTreeMap::new();
    files.insert(main_path.clone(), source.as_bytes().to_vec());
    let host = MemHost { files };
    let mut sources = SourceMap::default();
    let target_override = TargetOverride {
        target: Some("vm".to_owned()),
        environment: None,
        target_overridden: true,
        backend: None,
        options: BTreeMap::new(),
        rt: Some(false),
        ui: None,
        effect_adapter: None,
        for_tests: false,
        test_paths: Vec::new(),
        skip_backend_check_target: true,
        disable_native_overrides: false,
        repl_private_access: BTreeMap::new(),
        external_interfaces: BTreeMap::new(),
        external_privates: BTreeMap::new(),
    };
    let (diagnostics, compilation, _) = project::compile_for(
        &host,
        &mut sources,
        None,
        slice::from_ref(&main_path),
        None,
        Some(&target_override),
        None,
    );
    let errors: Vec<Diagnostic> = diagnostics
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    if !errors.is_empty() {
        return Err(errors);
    }
    let entry = Name::new("App.Main", "main");
    let lowered = lower_compilation(&compilation, slice::from_ref(&entry), false)
        .expect("lower_compilation for flick/vm");
    Ok(LoweredVm {
        program: lowered.program,
        entry,
        root: lowered.root,
        sources,
    })
}

#[cfg(unix)]
pub fn compile_vm_source(source: &str) -> LoweredVm {
    let lib_str = fixture_dylib_path().to_str().expect("utf8 path");
    let expanded = source.replace("__FIXTURE_LIB__", lib_str);
    compile_vm_source_result(&expanded)
        .unwrap_or_else(|diags| panic!("expected clean VM compile, got: {diags:#?}"))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExecTier {
    Reference,
    Engine,
    EngineNative,
}

pub const ALL_TIERS: [ExecTier; 3] = [
    ExecTier::Reference,
    ExecTier::Engine,
    ExecTier::EngineNative,
];

pub fn run_on_tier(lowered: &LoweredVm, tier: ExecTier) -> (Heap, ExecutionReport) {
    let mut heap = Heap::new();
    let report = match (tier, lowered.root.as_ref()) {
        (ExecTier::Reference, Some(root)) => {
            reference::execute_rooted_main_program_outcome_with_host(
                &mut heap,
                &lowered.program,
                &lowered.entry,
                root,
                u64::MAX,
                HostMode::LiveOs,
            )
        }
        (ExecTier::Reference, None) => reference::execute_main_program_outcome_with_host(
            &mut heap,
            &lowered.program,
            &lowered.entry,
            u64::MAX,
            HostMode::LiveOs,
        ),
        (ExecTier::Engine, Some(root)) => engine::execute_rooted_main_program_outcome_with_args(
            &mut heap,
            &lowered.program,
            &lowered.entry,
            root,
            u64::MAX,
            HostMode::LiveOs,
            Vec::new(),
        )
        .expect("engine prepare"),
        (ExecTier::Engine, None) => engine::execute_main_program_outcome_with_host(
            &mut heap,
            &lowered.program,
            &lowered.entry,
            u64::MAX,
            HostMode::LiveOs,
        )
        .expect("engine prepare"),
        (ExecTier::EngineNative, Some(root)) => {
            native::execute_rooted_main_program_outcome_with_args(
                &mut heap,
                &lowered.program,
                &lowered.entry,
                root,
                u64::MAX,
                HostMode::LiveOs,
                Vec::new(),
            )
            .expect("native prepare")
        }
        (ExecTier::EngineNative, None) => native::execute_main_program_outcome_with_args(
            &mut heap,
            &lowered.program,
            &lowered.entry,
            u64::MAX,
            HostMode::LiveOs,
            Vec::new(),
        )
        .expect("native prepare"),
    };
    (heap, report)
}

pub fn run_sandboxed_on_tier(
    lowered: &LoweredVm,
    tier: ExecTier,
    sandbox: &SandboxConfig,
) -> (Heap, ExecutionReport) {
    let mut heap = Heap::new();
    let mut sink = StdioConsoleSink;
    let report = match tier {
        ExecTier::Reference => reference::execute_sandboxed_main_program_outcome(
            &mut heap,
            &lowered.program,
            &lowered.entry,
            HostMode::LiveOs,
            sandbox,
        ),
        ExecTier::Engine => engine::execute_sandboxed_main_program_outcome_with_sink(
            &mut heap,
            &lowered.program,
            &lowered.entry,
            lowered.root.as_ref(),
            HostMode::LiveOs,
            Vec::new(),
            &mut sink,
            sandbox,
        )
        .expect("engine sandboxed prepare"),
        ExecTier::EngineNative => native::execute_sandboxed_main_program_outcome_with_sink(
            &mut heap,
            &lowered.program,
            &lowered.entry,
            lowered.root.as_ref(),
            HostMode::LiveOs,
            Vec::new(),
            &mut sink,
            sandbox,
        )
        .expect("native sandboxed prepare"),
    };
    (heap, report)
}

pub fn assert_int_on_all_tiers(lowered: &LoweredVm, expected: i32) {
    for tier in ALL_TIERS {
        let (heap, report) = run_on_tier(lowered, tier);
        match report.outcome {
            ProgramOutcome::Returned(Value::Int(actual)) => {
                assert_eq!(actual, expected, "mismatch on {tier:?}");
            }
            other => panic!("expected Value::Int({expected}) on {tier:?}, got {other:?}"),
        }
        heap.finish()
            .unwrap_or_else(|e| panic!("heap leak on {tier:?}: {e}"));
    }
}
