//! End-to-end integration tests for cooperative `HostWait` / `HostWaitReady`
//! parking on [`HostWakeHub`] across both Reference and Engine VM tiers:
//! - Zero-poll waiting (exact 2 polls across 5 ms and 60 ms waits under tight fuel).
//! - Prompt event-driven wakeup from a background host thread.
//! - Clean interruption of a parked waiter with `HostWakeHub` cancellation.
//! - Zero heap leaks on both tiers.

#![cfg(not(target_arch = "wasm32"))]

use std::any::Any;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, Once, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{HostPrimitive, HostServiceIntrinsic as H, Name, Program};
use flick_core::source::SourceMap;
use flick_core::{project, repl};
use flick_vm_core::{ClosureParts, Error, Heap, ProgramOutcome, Value};
use flick_vm_engine as engine;
use flick_vm_reference as reference;
use flick_vm_stdlib::foreign_bridge::register_default_host_runtime;
use flick_vm_stdlib::host::run_primitive_pure;
use flick_vm_stdlib::{
    HostMode, HostRuntime, HostWaitAction, HostWakeHub, HostWakeKey, NativeHostOps,
    NativeHostState, VmHooks,
};

struct App<'a>(&'a str);
impl project::Host for App<'_> {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if path == Path::new("App/Main.fl") {
            Ok(self.0.as_bytes().to_vec())
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }
    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(&["std", "vm-host"])
    }
}

fn lower(source: &str) -> (Program, Name) {
    let (diagnostics, compilation) = project::compile(
        &App(source),
        &mut SourceMap::default(),
        None,
        &[PathBuf::from("App/Main.fl")],
    );
    assert!(
        diagnostics.iter().all(|d| d.severity != Severity::Error),
        "{diagnostics:?}"
    );
    let lowered = repl::lower_compilation(&compilation, &[Name::new("App.Main", "main")], false)
        .expect("lower");
    (lowered.program, lowered.root.expect("Host.live"))
}

static POLL_COUNT: AtomicUsize = AtomicUsize::new(0);
static WAIT_COUNT: AtomicUsize = AtomicUsize::new(0);
static READY: AtomicBool = AtomicBool::new(false);
static WAKE_DELAY_MS: AtomicU64 = AtomicU64::new(0);
static INDEFINITE_WAIT: AtomicBool = AtomicBool::new(false);
static LAST_TASK_ID: AtomicU64 = AtomicU64::new(0);
static TEST_LOCK: Mutex<()> = Mutex::new(());

#[derive(Debug)]
struct FakeWaitHost {
    wake_hub: Option<Arc<HostWakeHub>>,
}

impl NativeHostState for FakeWaitHost {
    fn live_handle_count(&self) -> usize {
        0
    }
    fn active_resource_summaries(&self) -> Vec<(String, String, String)> {
        vec![]
    }
    fn relink_http_handlers(
        &mut self,
        _: &mut Heap,
        _: &[(ClosureParts, Value)],
    ) -> Result<(), Error> {
        Ok(())
    }
    fn take_http_handlers(&mut self, _: &mut Vec<Value>) {}
    fn as_any(&self) -> &dyn Any {
        self
    }
    fn as_any_mut(&mut self) -> &mut dyn Any {
        self
    }
    fn set_wake_hub(&mut self, hub: Arc<HostWakeHub>) {
        self.wake_hub = Some(hub);
    }
    fn prepare_host_wait(
        &mut self,
        op: H,
        _: &Heap,
        _: &Value,
        hub: &Arc<HostWakeHub>,
        _: u64,
    ) -> Option<HostWaitAction> {
        if op != H::HostWait {
            return None;
        }
        WAIT_COUNT.fetch_add(1, Ordering::AcqRel);
        if INDEFINITE_WAIT.load(Ordering::Acquire) {
            let id = hub.register_indefinite();
            LAST_TASK_ID.store(id, Ordering::Release);
            return Some(HostWaitAction::Park(id));
        }
        let key = HostWakeKey::External(1);
        let seen = hub.version(key);
        if READY.load(Ordering::Acquire) {
            return Some(HostWaitAction::Ready);
        }
        let delay = WAKE_DELAY_MS.load(Ordering::Acquire);
        let wake = Arc::clone(hub);
        let action = hub.register_if_unchanged(key, seen, None);
        if let HostWaitAction::Park(id) = action {
            LAST_TASK_ID.store(id, Ordering::Release);
            thread::spawn(move || {
                thread::sleep(Duration::from_millis(delay));
                READY.store(true, Ordering::Release);
                wake.notify(key);
            });
        }
        Some(action)
    }
}

#[derive(Debug)]
struct FakeWaitOps;

impl NativeHostOps for FakeWaitOps {
    fn new_state(&self) -> Box<dyn NativeHostState> {
        Box::new(FakeWaitHost { wake_hub: None })
    }
    fn run_host_primitive(
        &self,
        heap: &mut Heap,
        op: HostPrimitive,
        value: &Value,
        hooks: &mut dyn VmHooks,
    ) -> Result<Value, Error> {
        run_primitive_pure(heap, op, value, hooks)
    }
    fn run_host_service(
        &self,
        heap: &mut Heap,
        op: H,
        _: &[Value],
        _: &mut dyn VmHooks,
    ) -> Result<Value, Error> {
        let value = match op {
            H::GraphicsOpen => heap.construct("$vm_gpu_device", vec![Value::Int64(1)])?,
            H::GraphicsReady | H::WindowReady => Value::Bool(true),
            H::GraphicsClose | H::WindowClose | H::HostWait | H::HostWaitReady => {
                return Ok(Value::Unit);
            }
            H::WindowOpen => heap.construct("$vm_window", vec![Value::Int64(1)])?,
            H::InputPoll => {
                POLL_COUNT.fetch_add(1, Ordering::AcqRel);
                if READY.load(Ordering::Acquire) {
                    let ev = heap.construct("Vm.Input.Event.CloseRequested", vec![])?;
                    heap.construct("Prelude.Option.Some", vec![ev])?
                } else {
                    heap.construct("Prelude.Option.None", vec![])?
                }
            }
            _ => return Err(Error::UnsupportedOperation("unexpected host service op")),
        };
        heap.construct("Prelude.Result.Ok", vec![value])
    }
}

fn install() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        assert!(register_default_host_runtime(HostRuntime {
            host_ops: Some(&FakeWaitOps),
            ..HostRuntime::pure()
        }));
    });
}

#[derive(Clone, Copy, Debug)]
enum Tier {
    Reference,
    Engine,
}

fn run_tier(tier: Tier, program: &Program, root: &Name, fuel_limit: u64) -> ProgramOutcome {
    let entry = Name::new("App.Main", "main");
    let mut heap = Heap::new();
    let report = match tier {
        Tier::Reference => reference::execute_rooted_main_program_outcome_with_args(
            &mut heap,
            program,
            &entry,
            root,
            fuel_limit,
            HostMode::LiveOs,
            vec![],
        ),
        Tier::Engine => engine::execute_rooted_main_program_outcome_with_args(
            &mut heap,
            program,
            &entry,
            root,
            fuel_limit,
            HostMode::LiveOs,
            vec![],
        )
        .expect("prepare engine"),
    };
    let returned_int = match &report.outcome {
        ProgramOutcome::Returned(Value::Int(n)) => Some(*n),
        _ => None,
    };
    let outcome_dbg = format!("{:?}", report.outcome);
    report.outcome.release(&mut heap).expect("release outcome");
    heap.finish().expect("no leaked heap objects");
    match returned_int {
        Some(n) => ProgramOutcome::Returned(Value::Int(n)),
        None => panic!("{tier:?}: expected Int return, got {outcome_dbg}"),
    }
}

const WAIT_INPUT_SRC: &str = r"module App.Main exposing (main)
import Vm.Graphics as Graphics
import Vm.Input as Input
import Vm.Window as Window

main : Unit ->{IO, Async; Graphics.GraphicsError} Int
let main () = scope {
  let dev = Graphics.open_device Graphics.defaults
  let win = Window.open_window dev Window.defaults
  match Input.next win with
  | Input.CloseRequested -> 42
  | _ -> 0
}
";

const INTERRUPT_PARKED_SRC: &str = r"module App.Main exposing (main)
import Effect
import Vm.Graphics as Graphics
import Vm.Input as Input
import Vm.Window as Window

main : Unit ->{IO, Async; Graphics.GraphicsError} Int
let main () = scope s {
  let child = Fiber.spawn s (fun _ -> ()) (task {
    scope {
      let dev = Graphics.open_device Graphics.defaults
      let win = Window.open_window dev Window.defaults
      let _ = Input.next win
      ()
    }
  })
  Effect.yield_now ()
  Effect.yield_now ()
  Effect.yield_now ()
  Effect.yield_now ()
  Fiber.interrupt child
  7
}
";

#[test]
fn host_wait_parks_with_zero_polling_across_wait_durations_on_both_tiers() {
    let _guard = TEST_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    install();
    let (program, root) = lower(WAIT_INPUT_SRC);

    for tier in [Tier::Reference, Tier::Engine] {
        for delay_ms in [5_u64, 60_u64] {
            POLL_COUNT.store(0, Ordering::Release);
            WAIT_COUNT.store(0, Ordering::Release);
            READY.store(false, Ordering::Release);
            INDEFINITE_WAIT.store(false, Ordering::Release);
            WAKE_DELAY_MS.store(delay_ms, Ordering::Release);

            let start = Instant::now();
            let outcome = run_tier(tier, &program, &root, 200_000);
            let elapsed = start.elapsed();

            assert!(
                matches!(outcome, ProgramOutcome::Returned(Value::Int(42))),
                "{tier:?} ({delay_ms} ms): unexpected outcome {outcome:?}"
            );
            assert_eq!(
                POLL_COUNT.load(Ordering::Acquire),
                2,
                "{tier:?} ({delay_ms} ms): must poll once before park and once after wakeup"
            );
            assert_eq!(
                WAIT_COUNT.load(Ordering::Acquire),
                1,
                "{tier:?} ({delay_ms} ms): must park exactly once"
            );
            assert!(
                elapsed < Duration::from_millis(500),
                "{tier:?} ({delay_ms} ms): wakeup took too long ({elapsed:?})"
            );
            assert!(
                HostWakeHub::is_native_id(LAST_TASK_ID.load(Ordering::Acquire)),
                "{tier:?}: hub-allocated wait ID must lie in native range"
            );
        }
    }
}

#[test]
fn interrupting_parked_host_wait_completes_cleanly_on_both_tiers() {
    let _guard = TEST_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    install();
    let (program, root) = lower(INTERRUPT_PARKED_SRC);

    for tier in [Tier::Reference, Tier::Engine] {
        POLL_COUNT.store(0, Ordering::Release);
        WAIT_COUNT.store(0, Ordering::Release);
        READY.store(false, Ordering::Release);
        INDEFINITE_WAIT.store(true, Ordering::Release);

        let start = Instant::now();
        let outcome = run_tier(tier, &program, &root, 200_000);
        let elapsed = start.elapsed();

        assert!(
            matches!(outcome, ProgramOutcome::Returned(Value::Int(7))),
            "{tier:?}: unexpected outcome {outcome:?}"
        );
        assert!(
            elapsed < Duration::from_millis(500),
            "{tier:?}: interrupt took too long ({elapsed:?})"
        );
        assert!(
            WAIT_COUNT.load(Ordering::Acquire) >= 1,
            "{tier:?}: child fiber must have entered HostWait before interrupt"
        );
    }
}
