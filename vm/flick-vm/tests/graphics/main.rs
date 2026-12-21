//! Exercise the real demo, GPU resources, transfers, and scope finalizers on
//! both VM tiers without requiring a desktop in the test process.

mod commands;
mod commands_errors;
#[cfg(all(feature = "graphics", not(target_arch = "wasm32")))]
mod live;
#[cfg(all(feature = "graphics", not(target_arch = "wasm32")))]
mod live_pipelines;
#[cfg(all(feature = "graphics", not(target_arch = "wasm32")))]
mod live_render;
mod pipelines;
mod pipelines_errors;
mod resources;
mod sim;

use std::any::Any;
#[cfg(all(feature = "graphics", not(target_arch = "wasm32")))]
use std::cell::Cell;
use std::cell::RefCell;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Once;

use flick_core::diagnostics::Severity;
use flick_core::ir::Lit;
use flick_core::ir::memory::{HostPrimitive, HostServiceIntrinsic as H, Name, Program};
use flick_core::source::SourceMap;
use flick_core::{project, repl};
use flick_vm_core::sandbox::{Capability, CapabilitySet, SandboxConfig};
use flick_vm_core::{ClosureParts, Error, Heap, ProgramOutcome, Value};
use flick_vm_engine as engine;
#[cfg(all(feature = "graphics", not(target_arch = "wasm32")))]
use flick_vm_host::host::native_host_ops;
use flick_vm_reference as reference;
use flick_vm_stdlib::foreign_bridge::register_default_host_runtime;
use flick_vm_stdlib::host::error_format::{app_error_message, record_field};
use flick_vm_stdlib::host::{graphics_error, run_primitive_pure};
use flick_vm_stdlib::{
    HostContext, HostMode, HostRuntime, NativeHostOps, NativeHostState, VmHooks, eval_host_service,
};

use sim::SimGpu;

const APP: &str = include_str!("../../../../examples/vm-window/src/App/Main.fl");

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

pub(crate) fn main_name() -> Name {
    Name::new("App.Main", "main")
}

pub(crate) fn lower(source: &str) -> (Program, Name) {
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
    let lowered = repl::lower_compilation(&compilation, &[main_name()], false).expect("lower");
    (lowered.program, lowered.root.expect("Host.live"))
}

#[derive(Default, Debug)]
pub(crate) struct Trace {
    pub(crate) ops: Vec<H>,
    pub(crate) fault: Option<H>,
    pub(crate) pending: Option<H>,
    pub(crate) events: usize,
    pub(crate) colors: Vec<[u64; 4]>,
    pub(crate) finishes: Vec<String>,
    pub(crate) sim: SimGpu,
}

thread_local! {
    pub(crate) static TRACE: RefCell<Trace> = RefCell::default();
}

#[cfg(all(feature = "graphics", not(target_arch = "wasm32")))]
thread_local! {
    pub(crate) static USE_NATIVE: Cell<bool> = const { Cell::new(false) };
}

#[cfg(all(feature = "graphics", not(target_arch = "wasm32")))]
fn use_native() -> bool {
    USE_NATIVE.get()
}

#[derive(Debug)]
struct Recorder;
impl NativeHostState for Recorder {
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
}

impl NativeHostOps for Recorder {
    fn new_state(&self) -> Box<dyn NativeHostState> {
        #[cfg(all(feature = "graphics", not(target_arch = "wasm32")))]
        if use_native() {
            return native_host_ops().new_state();
        }
        Box::new(Self)
    }
    fn run_host_primitive(
        &self,
        heap: &mut Heap,
        op: HostPrimitive,
        value: &Value,
        hooks: &mut dyn VmHooks,
    ) -> Result<Value, Error> {
        #[cfg(all(feature = "graphics", not(target_arch = "wasm32")))]
        if use_native() {
            return native_host_ops().run_host_primitive(heap, op, value, hooks);
        }
        run_primitive_pure(heap, op, value, hooks)
    }
    fn run_host_service(
        &self,
        heap: &mut Heap,
        op: H,
        args: &[Value],
        hooks: &mut dyn VmHooks,
    ) -> Result<Value, Error> {
        #[cfg(all(feature = "graphics", not(target_arch = "wasm32")))]
        if use_native() {
            return native_host_ops().run_host_service(heap, op, args, hooks);
        }
        let _ = hooks;
        TRACE.with_borrow_mut(|trace| trace.run(heap, op, args))
    }
}

pub(crate) fn install() {
    static INSTALL: Once = Once::new();
    INSTALL.call_once(|| {
        assert!(register_default_host_runtime(HostRuntime {
            host_ops: Some(&Recorder),
            ..HostRuntime::pure()
        }));
    });
}

impl Trace {
    fn next_event(&mut self, heap: &mut Heap) -> Result<Value, Error> {
        self.events += 1;
        let space = |heap: &mut Heap| heap.literal(&Lit::String("Space".into()));
        let (tag, fields) = match self.events {
            1 | 3 | 7 => ("KeyDown", vec![space(heap)?, Value::Bool(false)]),
            2 => ("KeyDown", vec![space(heap)?, Value::Bool(true)]),
            4 => ("KeyUp", vec![space(heap)?]),
            5 => ("PointerMove", vec![Value::Float(10.), Value::Float(2.)]),
            6 => ("Resized", vec![Value::Int(900), Value::Int(600)]),
            8 => ("CloseRequested", vec![]),
            _ => panic!("read past close"),
        };
        let event = heap.construct(&format!("Vm.Input.Event.{tag}"), fields)?;
        heap.construct("Prelude.Option.Some", vec![event])
    }

    fn run(&mut self, heap: &mut Heap, op: H, args: &[Value]) -> Result<Value, Error> {
        self.ops.push(op);
        if self.fault == Some(op) {
            return graphics_error(heap, "Lost", "injected loss");
        }
        let pending = self.pending == Some(op);
        let value = match op {
            H::GraphicsOpen => {
                let id = self.sim.open_device();
                heap.construct("$vm_gpu_device", vec![Value::Int64(id)])?
            }
            H::GraphicsReady | H::WindowReady => Value::Bool(!pending),
            H::GraphicsClose => {
                if let Ok(Value::Int64(id)) = heap.field(&args[0], 0) {
                    self.sim.close_device(*id);
                }
                return Ok(Value::Unit);
            }
            H::WindowOpen => heap.construct("$vm_window", vec![Value::Int64(2)])?,
            H::WindowSurfaceFormat => {
                heap.construct("Vm.Graphics.Core.TextureFormat.Bgra8UnormSrgb", vec![])?
            }
            H::WindowAcquire => heap.construct("$vm_frame", vec![Value::Int64(3)])?,
            H::GraphicsClear => {
                let rgba = ["r", "g", "b", "a"].map(|field| {
                    let Value::Float(component) =
                        record_field(heap, &args[1], field).expect("color")
                    else {
                        panic!("expected Float")
                    };
                    component.to_bits()
                });
                self.colors.push(rgba);
                Value::Unit
            }
            H::WindowFinish => {
                self.finishes.push(heap.tag(&args[1])?.to_owned());
                Value::Unit
            }
            H::WindowAbandon | H::WindowClose => return Ok(Value::Unit),
            H::InputPoll if pending => heap.construct("Prelude.Option.None", vec![])?,
            H::InputPoll => self.next_event(heap)?,
            _ => return self.sim.run(heap, op, args, pending),
        };
        heap.construct("Prelude.Result.Ok", vec![value])
    }
}

#[derive(Copy, Clone, Debug)]
pub(crate) enum Tier {
    Reference,
    Engine,
}
pub(crate) const TIERS: [Tier; 2] = [Tier::Reference, Tier::Engine];

impl Tier {
    pub(crate) fn run(self, program: &Program, root: &Name, fault: Option<H>) -> Trace {
        self.run_with(
            program,
            root,
            Trace {
                fault,
                ..Trace::default()
            },
        )
    }

    pub(crate) fn run_with(self, program: &Program, root: &Name, trace: Trace) -> Trace {
        install();
        let fault = trace.fault;
        TRACE.set(trace);
        let mut heap = Heap::new();
        let entry = main_name();
        let report = match self {
            Self::Reference => reference::execute_rooted_main_program_outcome_with_args(
                &mut heap,
                program,
                &entry,
                root,
                5_000_000,
                HostMode::LiveOs,
                vec![],
            ),
            Self::Engine => engine::execute_rooted_main_program_outcome_with_args(
                &mut heap,
                program,
                &entry,
                root,
                5_000_000,
                HostMode::LiveOs,
                vec![],
            )
            .expect("prepare"),
        };
        let trace = TRACE.take();
        match (&report.outcome, fault) {
            (ProgramOutcome::Returned(_), None) => {}
            (ProgramOutcome::Raised(error), Some(_)) => assert_eq!(
                app_error_message(&heap, error).as_deref(),
                Some("injected loss")
            ),
            _ => panic!("{self:?} {report:?} {trace:?}"),
        }
        report.outcome.release(&mut heap).expect("release");
        heap.finish().expect("leak");
        trace
    }
}

#[test]
fn another_fiber_can_interrupt_a_pending_device_window_or_input_wait() {
    use H::{
        GraphicsClose, GraphicsOpen, GraphicsReady, InputPoll, WindowClose, WindowOpen, WindowReady,
    };
    let (program, root) = lower(
        r"module App.Main exposing (main)
import App
import Effect
import Vm.Graphics as Graphics exposing (GraphicsError(..))
import Vm.Input as Input
import Vm.Window as Window

main : Unit ->{IO, Async; AppError} Unit
let main () = scope s {
  let reader = Fiber.spawn s (fun _ -> ()) (task {
    try
      scope {
        let device = Graphics.open_device Graphics.defaults
        let window = Window.open_window device Window.defaults
        let _ = Input.next window
        ()
      }
    with
    | GraphicsError failure -> App.fail failure.message
  })
  // The reader can exhaust a scheduler slice during the two acquisitions.
  // Give it enough turns to reach the pending operation without a wall timer.
  Effect.yield_now ()
  Effect.yield_now ()
  Effect.yield_now ()
  Effect.yield_now ()
  Fiber.interrupt reader
}
",
    );
    for tier in TIERS {
        for (pending, expected) in [
            (
                GraphicsReady,
                vec![GraphicsOpen, GraphicsReady, GraphicsClose],
            ),
            (
                WindowReady,
                vec![
                    GraphicsOpen,
                    GraphicsReady,
                    WindowOpen,
                    WindowReady,
                    WindowClose,
                    GraphicsClose,
                ],
            ),
            (
                InputPoll,
                vec![
                    GraphicsOpen,
                    GraphicsReady,
                    WindowOpen,
                    WindowReady,
                    InputPoll,
                    WindowClose,
                    GraphicsClose,
                ],
            ),
        ] {
            let trace = tier.run_with(
                &program,
                &root,
                Trace {
                    pending: Some(pending),
                    ..Trace::default()
                },
            );
            assert_eq!(trace.ops, expected, "{tier:?} waiting for {pending:?}");
        }
    }
}

#[cfg(all(feature = "window", not(target_arch = "wasm32")))]
#[test]
fn debugger_stops_before_reading_input_then_resumes_and_releases_the_scope() {
    use flick_vm::debug::{BreakpointSpec, StepMode, StopReason};
    use flick_vm::session::{DebugOutcome, EvalOutcome, ExecutionTier, VmSession};

    install();
    let (program, _) = lower(APP);
    for tier in [ExecutionTier::Reference, ExecutionTier::Engine] {
        TRACE.set(Trace::default());
        let mut session = VmSession::new();
        session.set_tier(tier);
        assert!(matches!(
            session.eval_declarations(&program, "App.Main", &[], None, None),
            EvalOutcome::Declaration { .. }
        ));
        let id = session
            .add_breakpoint(BreakpointSpec::Function(Name::new("App.Main", "run")))
            .expect("breakpoint")
            .id;
        let task = session.start_step_call(&main_name(), tier).expect("start");
        let advance = |session: &mut VmSession| {
            for _ in 0..5000 {
                match session
                    .debug_step(task, StepMode::Continue, 1000)
                    .expect("step")
                {
                    DebugOutcome::Running => (),
                    outcome => return outcome,
                }
            }
            panic!("debugger step limit exceeded");
        };
        assert!(
            matches!(advance(&mut session), DebugOutcome::Stopped(StopReason::Breakpoint(stop)) if stop == id)
        );
        TRACE.with_borrow(|trace| {
            assert_eq!(trace.events, 0);
            assert_eq!(trace.finishes, ["Vm.Window.Decision.Present"]);
        });
        assert!(session.remove_breakpoint(id));
        assert!(matches!(
            advance(&mut session),
            DebugOutcome::Finished(EvalOutcome::Value { .. })
        ));
        session.shutdown().expect("shutdown");
        let trace = TRACE.take();
        assert_eq!(trace.events, 8);
        assert!(trace.ops.ends_with(&[H::WindowClose, H::GraphicsClose]));
        assert_eq!(
            trace.ops.iter().filter(|&&op| op == H::WindowClose).count(),
            1
        );
        assert_eq!(
            trace
                .ops
                .iter()
                .filter(|&&op| op == H::GraphicsClose)
                .count(),
            1
        );
    }
}

#[test]
fn the_demo_paints_only_on_transitions_and_resize_and_closes_in_scope_order() {
    use H::{
        GraphicsClear, GraphicsClose, GraphicsOpen, GraphicsReady, InputPoll, WindowAbandon,
        WindowAcquire, WindowClose, WindowFinish, WindowOpen, WindowReady,
    };
    let (program, root) = lower(APP);
    let blue = [0.02, 0.14, 0.84, 1.0].map(f64::to_bits);
    let orange = [1.0, 0.21, 0.03, 1.0].map(f64::to_bits);
    let mut expected = vec![GraphicsOpen, GraphicsReady, WindowOpen, WindowReady];
    let frame = [WindowAcquire, GraphicsClear, WindowFinish, WindowAbandon];
    expected.extend(frame);
    for event in 1..=8 {
        expected.push(InputPoll);
        if matches!(event, 1 | 6 | 7) {
            expected.extend(frame);
        }
    }
    expected.extend([WindowClose, GraphicsClose]);
    for tier in TIERS {
        let trace = tier.run(&program, &root, None);
        assert_eq!(trace.ops, expected);
        assert_eq!(trace.finishes, ["Vm.Window.Decision.Present"; 4]);
        assert_eq!(trace.colors, [blue, orange, orange, blue]);
    }
}

#[test]
fn failed_open_and_drawing_release_only_resources_already_acquired() {
    use H::{
        GraphicsClear, GraphicsClose, GraphicsOpen, GraphicsReady, WindowAbandon, WindowAcquire,
        WindowClose, WindowOpen, WindowReady,
    };
    let (program, root) = lower(APP);
    for tier in TIERS {
        for (failure, expected) in [
            (GraphicsOpen, vec![GraphicsOpen]),
            (
                GraphicsReady,
                vec![GraphicsOpen, GraphicsReady, GraphicsClose],
            ),
            (
                WindowOpen,
                vec![GraphicsOpen, GraphicsReady, WindowOpen, GraphicsClose],
            ),
            (
                WindowReady,
                vec![
                    GraphicsOpen,
                    GraphicsReady,
                    WindowOpen,
                    WindowReady,
                    WindowClose,
                    GraphicsClose,
                ],
            ),
            (
                GraphicsClear,
                vec![
                    GraphicsOpen,
                    GraphicsReady,
                    WindowOpen,
                    WindowReady,
                    WindowAcquire,
                    GraphicsClear,
                    WindowAbandon,
                    WindowClose,
                    GraphicsClose,
                ],
            ),
        ] {
            let trace = tier.run(&program, &root, Some(failure));
            assert_eq!(trace.ops, expected);
            assert!(trace.finishes.is_empty());
        }
    }
}

#[test]
fn discard_is_explicit() {
    let (program, root) = lower(&APP.replace("Window.Present", "Window.Discard"));
    for tier in TIERS {
        let trace = tier.run(&program, &root, None);
        assert_eq!(trace.finishes, ["Vm.Window.Decision.Discard"; 4]);
    }
}

#[test]
fn denied_capabilities_never_reach_the_recording_host() {
    install();
    let (program, _) = lower(APP);
    let mut heap = Heap::new();
    let mut fuel = u64::MAX;
    let mut stdout = String::new();
    for (capability, op) in [
        (Capability::Graphics, H::GraphicsOpen),
        (Capability::Window, H::WindowAcquire),
        (Capability::Input, H::InputPoll),
    ] {
        let grants = CapabilitySet::all().deny(capability);
        let sandbox = SandboxConfig {
            capabilities: grants,
            ..SandboxConfig::untrusted()
        };
        for tier in TIERS {
            let entry = main_name();
            let report = match tier {
                Tier::Reference => reference::execute_sandboxed_main_program_outcome(
                    &mut heap,
                    &program,
                    &entry,
                    HostMode::LiveOs,
                    &sandbox,
                ),
                Tier::Engine => engine::execute_sandboxed_main_program_outcome(
                    &mut heap,
                    &program,
                    &entry,
                    HostMode::LiveOs,
                    &sandbox,
                )
                .expect("prepare"),
            };
            assert!(
                matches!(report.outcome,ProgramOutcome::Fault(Error::CapabilityDenied{capability: denied,..}) if denied == capability),
                "{report:?}"
            );
        }
        let mut hooks =
            HostContext::new(&mut fuel, HostMode::LiveOs, &mut stdout).with_capabilities(grants);
        assert!(
            matches!(eval_host_service(&mut heap,op,&[Value::Unit],&mut hooks),Err(Error::CapabilityDenied{capability: denied,..}) if denied == capability)
        );
        assert!(matches!(
            eval_host_service(&mut heap, op, &[], &mut hooks),
            Err(Error::StructureArity { .. })
        ));
        assert!(TRACE.take().ops.is_empty());
    }
    heap.finish().expect("no allocations leaked");
}
