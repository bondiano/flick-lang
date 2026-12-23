//! Live `wgpu` offscreen tests of `examples/vm-triangle/src/App/Scene.fl`:
//! - Calls `App.Scene.draw_triangle` with `TextureViewTarget` on Reference,
//!   interpreted Engine (`native = false`), and native-enabled Engine (`native = true`).
//! - Verifies exact triangle interior and background pixels.
//! - Exercises negative cases: denied graphics access, missing adapter
//!   (`Unavailable`), and invalid WGSL shader (`Invalid`).
//! - Asserts zero leaked VM heap objects, zero open native GPU handles, and
//!   zero pending host tasks after every case.

use std::any::Any;
use std::cell::Cell;
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, PoisonError};
use std::time::{Duration, Instant};
use std::{env, thread};

use flick_core::ir::memory::HostServiceIntrinsic;
use flick_vm::embed::{CallOutcome, EmbedStepOutcome, EmbedValue, EmbeddedVm};
use flick_vm::image::{
    VmImage, build_static_image, execute_sandboxed_image_main_engine_with_sink,
    execute_sandboxed_image_main_native_with_sink, execute_sandboxed_image_main_with_sink,
};
use flick_vm_core::sandbox::{Capability, CapabilitySet, SandboxConfig};
use flick_vm_core::{ClosureParts, Error, Heap, ProgramOutcome, Value};
use flick_vm_stdlib::host::error_format::app_error_message;
use flick_vm_stdlib::{ConsoleSink, HostMode, HostWaitAction, HostWakeHub, NativeHostState};

use super::frame_target::{TRIANGLE_SCENE, lower_triangle_full};
use super::{USE_NATIVE, install, main_name};

thread_local! {
    static LAST_NATIVE_HANDLES: Cell<usize> = const { Cell::new(0) };
}

pub(crate) fn live_gpu_lock() -> MutexGuard<'static, ()> {
    static LOCK: OnceLock<Mutex<()>> = OnceLock::new();
    LOCK.get_or_init(|| Mutex::new(()))
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
}

#[derive(Debug)]
struct CountedNativeState(Box<dyn NativeHostState>);

impl Drop for CountedNativeState {
    fn drop(&mut self) {
        LAST_NATIVE_HANDLES.set(self.0.live_handle_count());
    }
}

impl NativeHostState for CountedNativeState {
    fn live_handle_count(&self) -> usize {
        self.0.live_handle_count()
    }

    fn active_resource_summaries(&self) -> Vec<(String, String, String)> {
        self.0.active_resource_summaries()
    }

    fn relink_http_handlers(
        &mut self,
        heap: &mut Heap,
        relinks: &[(ClosureParts, Value)],
    ) -> Result<(), Error> {
        self.0.relink_http_handlers(heap, relinks)
    }

    fn take_http_handlers(&mut self, roots: &mut Vec<Value>) {
        self.0.take_http_handlers(roots);
    }

    fn as_any(&self) -> &dyn Any {
        self.0.as_any()
    }

    fn as_any_mut(&mut self) -> &mut dyn Any {
        self.0.as_any_mut()
    }

    fn enable_gpu_timestamps(&mut self) {
        self.0.enable_gpu_timestamps();
    }

    fn gpu_stats(&self) -> Option<flick_vm_core::GpuRunStats> {
        self.0.gpu_stats()
    }

    fn set_wake_hub(&mut self, hub: Arc<HostWakeHub>) {
        self.0.set_wake_hub(hub);
    }

    fn prepare_host_wait(
        &mut self,
        op: HostServiceIntrinsic,
        heap: &Heap,
        handle: &Value,
        hub: &Arc<HostWakeHub>,
        now_ns: u64,
    ) -> Option<HostWaitAction> {
        self.0.prepare_host_wait(op, heap, handle, hub, now_ns)
    }
}

pub(crate) fn wrap_native_state(inner: Box<dyn NativeHostState>) -> Box<dyn NativeHostState> {
    Box::new(CountedNativeState(inner))
}

struct NativeGuard;
impl NativeGuard {
    fn enter() -> Self {
        USE_NATIVE.set(true);
        LAST_NATIVE_HANDLES.set(usize::MAX);
        Self
    }
}
impl Drop for NativeGuard {
    fn drop(&mut self) {
        USE_NATIVE.set(false);
    }
}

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

#[derive(Copy, Clone, Debug)]
enum ExecMode {
    Reference,
    EngineInterpreted,
    EngineNative,
}

const MODES: [ExecMode; 3] = [
    ExecMode::Reference,
    ExecMode::EngineInterpreted,
    ExecMode::EngineNative,
];

#[derive(Debug)]
enum RunResult {
    Returned,
    Raised(String),
    Fault(Error),
    Failed,
}

fn run_mode(
    mode: ExecMode,
    image: &VmImage,
    host_mode: HostMode,
    sandbox: &SandboxConfig,
) -> (RunResult, String, usize) {
    LAST_NATIVE_HANDLES.set(0);
    let mut heap = Heap::new();
    let mut sink = CaptureSink::default();
    let entry = main_name();
    let report = match mode {
        ExecMode::Reference => execute_sandboxed_image_main_with_sink(
            &mut heap,
            image,
            &entry,
            host_mode,
            vec![],
            &mut sink,
            sandbox,
        )
        .expect("reference image run"),
        ExecMode::EngineInterpreted => execute_sandboxed_image_main_engine_with_sink(
            &mut heap,
            image,
            &entry,
            host_mode,
            vec![],
            &mut sink,
            sandbox,
        )
        .expect("interpreted engine image run"),
        ExecMode::EngineNative => execute_sandboxed_image_main_native_with_sink(
            &mut heap,
            image,
            &entry,
            host_mode,
            vec![],
            &mut sink,
            sandbox,
        )
        .expect("native engine image run"),
    };
    let leaked_handles = LAST_NATIVE_HANDLES.get();
    let result = match report.outcome {
        ProgramOutcome::Returned(val) => {
            heap.drop_value(val).expect("drop return");
            RunResult::Returned
        }
        ProgramOutcome::Raised(err) => {
            let msg = app_error_message(&heap, &err).unwrap_or_default();
            heap.drop_value(err).expect("drop error");
            RunResult::Raised(msg)
        }
        ProgramOutcome::Failed(cause) => {
            ProgramOutcome::Failed(cause)
                .release(&mut heap)
                .expect("release failed");
            RunResult::Failed
        }
        ProgramOutcome::Fault(err) => RunResult::Fault(err),
    };
    heap.finish().expect("zero leaked VM heap objects");
    (result, sink.stdout, leaked_handles)
}

fn run_embedded(
    image: &VmImage,
    host_mode: HostMode,
    sandbox: SandboxConfig,
) -> (CallOutcome, String, usize) {
    LAST_NATIVE_HANDLES.set(0);
    let mut vm = EmbeddedVm::with_host_mode(host_mode, sandbox);
    vm.load_image(image).expect("load image into EmbeddedVm");
    let main_fn = vm.lookup_export("App.Main", "main").expect("main export");
    let _ = vm
        .start_call(&main_fn, &[EmbedValue::Unit])
        .expect("start_call");
    let deadline = Instant::now() + Duration::from_secs(30);
    let outcome = loop {
        match vm.run_until_idle().expect("run_until_idle") {
            EmbedStepOutcome::Completed(outcome) => break outcome,
            EmbedStepOutcome::Idle {
                pending_host_tasks,
                next_timer_ns,
            } => {
                assert!(
                    pending_host_tasks.is_empty(),
                    "unexpected pending host tasks: {pending_host_tasks:?}"
                );
                assert!(Instant::now() < deadline, "EmbeddedVm timer wait timed out");
                let sleep_ms = next_timer_ns.map_or(1, |ns| (ns / 1_000_000).clamp(1, 4));
                thread::sleep(Duration::from_millis(sleep_ms));
            }
            EmbedStepOutcome::Yielded { .. } => unreachable!("run_until_idle"),
        }
    };
    assert!(
        vm.pending_host_tasks().is_empty(),
        "pending host tasks remained after completion"
    );
    let stdout = vm.last_stdout().to_owned();
    drop(vm);
    (outcome, stdout, LAST_NATIVE_HANDLES.get())
}

const OFFSCREEN_DRIVER: &str = r"module App.Main exposing (main)
import App.Scene as Scene
import Host
import Platform

main : Unit ->{Host.Console, IO, Async; AppError} Unit
let main () = Platform.stdout_line (Scene.render_offscreen ())
";

#[test]
fn live_triangle_scene_renders_verified_pixels_across_all_three_modes() {
    install();
    let _lock = live_gpu_lock();
    let require_gpu = env::var_os("FLICK_TEST_GPU").is_some();
    let (program, root, ifaces) = lower_triangle_full(TRIANGLE_SCENE, OFFSCREEN_DRIVER);
    let image = build_static_image(program, ifaces, Some(main_name()), Some(root)).expect("image");
    let sandbox = SandboxConfig::unrestricted();
    let _guard = NativeGuard::enter();

    for mode in MODES {
        let (result, stdout, leaked) = run_mode(mode, &image, HostMode::LiveOs, &sandbox);
        assert_eq!(leaked, 0, "{mode:?}: open native handles remained");
        match result {
            RunResult::Returned => {
                assert!(
                    stdout.starts_with("offscreen ok: interior="),
                    "{mode:?}: unexpected stdout: {stdout}"
                );
            }
            RunResult::Raised(msg) if !require_gpu && msg.starts_with("Unavailable:") => return,
            other => panic!("{mode:?} failed: {other:?} (stdout={stdout})"),
        }
    }

    let (outcome, stdout, leaked) = run_embedded(&image, HostMode::LiveOs, sandbox);
    assert_eq!(leaked, 0, "EmbeddedVm leaked native handles");
    assert!(
        matches!(outcome, CallOutcome::Returned(_)),
        "EmbeddedVm failed: {outcome:?}"
    );
    assert!(
        stdout.starts_with("offscreen ok: interior="),
        "unexpected EmbeddedVm stdout: {stdout}"
    );
}

#[test]
fn live_triangle_negative_cases_leave_zero_handles_and_zero_pending_tasks() {
    install();
    let _lock = live_gpu_lock();
    let require_gpu = env::var_os("FLICK_TEST_GPU").is_some();
    let (tri_prog, tri_root, tri_ifaces) = lower_triangle_full(TRIANGLE_SCENE, OFFSCREEN_DRIVER);
    let tri_image =
        build_static_image(tri_prog, tri_ifaces, Some(main_name()), Some(tri_root)).expect("image");
    let _guard = NativeGuard::enter();

    // 1. Denied graphics access fails cleanly across all 3 execution modes.
    let denied_sandbox = SandboxConfig {
        capabilities: CapabilitySet::all().deny(Capability::Graphics),
        ..SandboxConfig::unrestricted()
    };
    for mode in MODES {
        let (result, _, leaked) = run_mode(mode, &tri_image, HostMode::LiveOs, &denied_sandbox);
        assert_eq!(leaked, 0, "{mode:?} denied graphics leaked handles");
        assert!(
            matches!(
                result,
                RunResult::Fault(Error::CapabilityDenied {
                    capability: Capability::Graphics,
                    ..
                })
            ),
            "{mode:?} expected CapabilityDenied(Graphics), got {result:?}"
        );
    }

    // 2. Missing adapter (`Unavailable` via deterministic host) leaves zero handles & tasks.
    let unrestricted = SandboxConfig::unrestricted();
    for mode in MODES {
        let (result, _, leaked) =
            run_mode(mode, &tri_image, HostMode::Deterministic, &unrestricted);
        assert_eq!(leaked, 0, "{mode:?} unavailable leaked handles");
        assert!(
            matches!(&result, RunResult::Raised(msg) if msg.starts_with("Unavailable:")),
            "{mode:?} expected Unavailable, got {result:?}"
        );
    }
    let (outcome, _, leaked) =
        run_embedded(&tri_image, HostMode::Deterministic, unrestricted.clone());
    assert_eq!(leaked, 0, "EmbeddedVm unavailable leaked handles");
    assert!(matches!(outcome, CallOutcome::TypedError(_)), "{outcome:?}");

    // 3. Invalid WGSL shader fails with `Invalid` preserving label, leaving zero handles & tasks.
    let bad_main = r#"module App.Main exposing (main)
import App
import String
import Vm.Graphics as Graphics exposing (GraphicsError(..))

main : Unit ->{IO, Async; AppError} Unit
let main () =
  try
    scope {
      let device = Graphics.open_device Graphics.defaults
      let _ = Graphics.create_shader_module device {
        label = "broken_tri.wgsl"
        source = "@vertex fn vs() -> @builtin(position) vec4<f32> { bad_token }"
      }
      App.fail "expected invalid WGSL failure"
    }
  with
  | GraphicsError failure ->
    match failure.reason with
    | Graphics.Unavailable -> App.fail ("Unavailable: " ++ failure.message)
    | Graphics.Invalid ->
      if String.contains "broken_tri.wgsl" failure.message then
        ()
      else
        App.fail ("missing shader label: " ++ failure.message)
    | _ -> App.fail ("unexpected reason: " ++ show failure.reason)
"#;
    let (bad_prog, bad_root, bad_ifaces) = lower_triangle_full(TRIANGLE_SCENE, bad_main);
    let bad_image = build_static_image(bad_prog, bad_ifaces, Some(main_name()), Some(bad_root))
        .expect("bad image");
    for mode in MODES {
        let (result, _, leaked) = run_mode(mode, &bad_image, HostMode::LiveOs, &unrestricted);
        assert_eq!(leaked, 0, "{mode:?} invalid wgsl leaked handles");
        match result {
            RunResult::Returned => {}
            RunResult::Raised(msg) if !require_gpu && msg.starts_with("Unavailable:") => return,
            other => panic!("{mode:?} invalid wgsl unexpected: {other:?}"),
        }
    }
    let (outcome, _, leaked) = run_embedded(&bad_image, HostMode::LiveOs, unrestricted);
    assert_eq!(leaked, 0, "EmbeddedVm invalid wgsl leaked handles");
    assert!(matches!(outcome, CallOutcome::Returned(_)), "{outcome:?}");
}
