//! End-to-end integration tests for `flick:vm-plugin@0.2.0`:
//! - Cooperative async `Suspend` / `Pending` / `Ready` via [`PluginHostBridge`]
//!   and `HostWakeHub` across Reference, Engine, and `EngineNative` without polling.
//! - Clean fiber interruption cancelling a suspended plugin task (`cancel_task`)
//!   with zero heap leaks.
//! - Capability-gated host interface enforcement (`Clock`, `Window`, `Input`,
//!   `Graphics`).

#![cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]

use std::io;
use std::path::{Path, PathBuf};
use std::slice;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

use flick_core::diagnostics::Severity;
use flick_core::iface::Interface;
use flick_core::ir::memory::{Name, Program};
use flick_core::source::SourceMap;
use flick_core::{project, repl};
use flick_vm::engine::{self, native};
use flick_vm::plugins::{
    Buffer, Descriptor, Function, Linked, PluginCallOutcome, PluginError, PluginHost,
    PluginHostBridge, PluginPollOutcome, PluginValue, Plugins,
};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::sandbox::{Capability, CapabilitySet, SandboxConfig};

struct MemApp<'a>(&'a str);

impl project::Host for MemApp<'_> {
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
        Some(&["std"])
    }
}

struct LoweredApp {
    program: Program,
    entry: Name,
    root: Option<Name>,
    interfaces: Vec<Interface>,
}

fn lower(source: &str) -> LoweredApp {
    let (diagnostics, compilation) = project::compile(
        &MemApp(source),
        &mut SourceMap::default(),
        None,
        &[PathBuf::from("App/Main.fl")],
    );
    assert!(
        diagnostics.iter().all(|d| d.severity != Severity::Error),
        "{diagnostics:?}"
    );
    let entry = Name::new("App.Main", "main");
    let lowered =
        repl::lower_compilation(&compilation, slice::from_ref(&entry), false).expect("lower");
    LoweredApp {
        program: lowered.program,
        entry,
        root: lowered.root,
        interfaces: compilation
            .modules
            .iter()
            .map(|m| (*m.declarations).clone())
            .collect(),
    }
}

#[derive(Clone, Copy, Debug)]
enum Tier {
    Reference,
    Engine,
    EngineNative,
}

fn run_live(tier: Tier, app: &LoweredApp, plugins: &Linked, fuel: u64) -> Result<i32, String> {
    let mut heap = Heap::new();
    let sandbox = SandboxConfig::unrestricted().with_fuel(fuel);
    let report = match tier {
        Tier::Reference => Ok(reference::execute_main_with_plugins(
            &mut heap,
            &app.program,
            &app.entry,
            app.root.as_ref(),
            HostMode::LiveOs,
            &sandbox,
            plugins,
            vec![],
            None,
        )),
        Tier::Engine => engine::execute_main_with_plugins(
            &mut heap,
            &app.program,
            &app.entry,
            app.root.as_ref(),
            HostMode::LiveOs,
            &sandbox,
            plugins,
            vec![],
            None,
        ),
        Tier::EngineNative => native::execute_main_with_plugins(
            &mut heap,
            &app.program,
            &app.entry,
            app.root.as_ref(),
            HostMode::LiveOs,
            &sandbox,
            plugins,
            vec![],
            None,
        ),
    }
    .map_err(|e| e.to_string())?;
    let result = match &report.outcome {
        ProgramOutcome::Returned(Value::Int(n)) => Ok(*n),
        ProgramOutcome::Fault(err) => Err(err.to_string()),
        other => Err(format!("{other:?}")),
    };
    report.outcome.release(&mut heap).expect("release outcome");
    heap.finish().expect("no leaked heap objects");
    result
}

/// Async plugin double exercising `PluginHostBridge`:
/// - `await_answer`: suspends on a wake key, observes one spurious wake
///   (`PollOutcome::Pending`) and a second ready wake (`PollOutcome::Ready`).
/// - `await_forever`: suspends indefinitely until cancelled by fiber abort.
struct AsyncPlugin {
    bridge: Mutex<Option<Arc<dyn PluginHostBridge>>>,
    required: CapabilitySet,
    key: AtomicU64,
    phase: AtomicUsize,
    polls: AtomicUsize,
    cancels: AtomicUsize,
    saw_monotonic: AtomicBool,
}

impl AsyncPlugin {
    fn new(required: CapabilitySet) -> Self {
        Self {
            bridge: Mutex::new(None),
            required,
            key: AtomicU64::new(0),
            phase: AtomicUsize::new(0),
            polls: AtomicUsize::new(0),
            cancels: AtomicUsize::new(0),
            saw_monotonic: AtomicBool::new(false),
        }
    }

    fn bridge(&self) -> Arc<dyn PluginHostBridge> {
        self.bridge
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
            .map(Arc::clone)
            .expect("host bridge bound during run")
    }
}

impl PluginHost for AsyncPlugin {
    fn describe(&self) -> Result<Descriptor, String> {
        Ok(Descriptor {
            id: "async_test".to_owned(),
            version: "0.2.0".to_owned(),
            intrinsics: vec![],
            host_functions: vec![
                Function {
                    name: "await_answer".to_owned(),
                    signature: "Int -> Int".to_owned(),
                },
                Function {
                    name: "await_forever".to_owned(),
                    signature: "Unit -> Int".to_owned(),
                },
            ],
            passes: vec![],
        })
    }

    fn invoke_intrinsic(&self, name: &str, _: &[PluginValue]) -> Result<PluginValue, String> {
        Err(format!("no intrinsic `{name}`"))
    }

    fn invoke_host_function(&self, name: &str, _: &[PluginValue]) -> Result<PluginValue, String> {
        Err(format!("`{name}` is async"))
    }

    fn invoke_host_function_async(
        &self,
        name: &str,
        args: &[PluginValue],
    ) -> Result<PluginCallOutcome<PluginValue>, String> {
        let bridge = self.bridge();
        if bridge.monotonic_nanos() > 0 || bridge.wall_millis() > 0 {
            self.saw_monotonic.store(true, Ordering::Release);
        }
        match (name, args) {
            ("await_answer", [PluginValue::Int(base)]) => {
                let key = bridge.alloc_task_key();
                self.key.store(key, Ordering::Release);
                self.phase
                    .store(usize::try_from(*base).unwrap_or(0), Ordering::Release);
                let seen = bridge.task_key_version(key);
                let task_id = bridge
                    .park_on_task_key(key, seen, None)
                    .ok_or_else(|| "expected park on fresh key".to_owned())?;
                let wake_bridge = Arc::clone(&bridge);
                thread::spawn(move || {
                    thread::sleep(Duration::from_millis(10));
                    // First wake is filtered out by poll_task -> Pending.
                    wake_bridge.wake_task_key(key);
                    thread::sleep(Duration::from_millis(10));
                    // Second wake completes the task -> Ready.
                    wake_bridge.wake_task_key(key);
                });
                Ok(PluginCallOutcome::Suspend(task_id))
            }
            ("await_forever", [PluginValue::Unit]) => {
                let key = bridge.alloc_task_key();
                let seen = bridge.task_key_version(key);
                let task_id = bridge
                    .park_on_task_key(key, seen, None)
                    .ok_or_else(|| "expected park on fresh key".to_owned())?;
                Ok(PluginCallOutcome::Suspend(task_id))
            }
            _ => Err(format!("unknown async host function `{name}`")),
        }
    }

    fn poll_task(&self, _task_id: u64) -> Result<PluginPollOutcome<PluginValue>, String> {
        let poll_num = self.polls.fetch_add(1, Ordering::AcqRel) + 1;
        if poll_num == 1 {
            let bridge = self.bridge();
            let key = self.key.load(Ordering::Acquire);
            let seen = bridge.task_key_version(key);
            if let Some(next_id) = bridge.park_on_task_key(key, seen, None) {
                return Ok(PluginPollOutcome::Pending(next_id));
            }
        }
        let base = i32::try_from(self.phase.load(Ordering::Acquire)).unwrap_or(0);
        Ok(PluginPollOutcome::Ready(PluginValue::Int(base + 2)))
    }

    fn cancel_task(&self, task_id: u64) {
        self.cancels.fetch_add(1, Ordering::AcqRel);
        if let Some(bridge) = self
            .bridge
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
        {
            bridge.cancel_task_wait(task_id);
        }
    }

    fn required_capabilities(&self) -> CapabilitySet {
        self.required
    }

    fn bind_host_bridge(&self, bridge: Option<Arc<dyn PluginHostBridge>>) {
        *self.bridge.lock().unwrap_or_else(PoisonError::into_inner) = bridge;
    }

    fn run_pass(&self, name: &str, _: &[u8]) -> Result<Vec<u8>, String> {
        Err(format!("no pass `{name}`"))
    }

    fn hot_intrinsic_wasm(&self, _: &str) -> Result<Option<Vec<u8>>, String> {
        Ok(None)
    }

    fn adopt(&self, _: &[u8]) -> Result<Buffer, String> {
        Err("no buffers".to_owned())
    }

    fn take(&self, _: u32) -> Result<Vec<u8>, String> {
        Err("no buffers".to_owned())
    }

    fn release(&self, _: &[u32]) -> Result<(), String> {
        Ok(())
    }
}

const AWAIT_SRC: &str = r#"module App.Main exposing (main)

await_answer : Int ->{IO, Async} Int
foreign await_answer from "plugin:async_test" "await_answer"
  arity 1

main : Unit ->{IO, Async} Int
let main () = await_answer 40
"#;

const CANCEL_SRC: &str = r#"module App.Main exposing (main)
import Effect

await_forever : Unit ->{IO, Async} Int
foreign await_forever from "plugin:async_test" "await_forever"
  arity 1

main : Unit ->{IO, Async} Int
let main () = scope s {
  let child = Fiber.spawn s (fun _ -> ()) (task {
    let _ = await_forever ()
    ()
  })
  Effect.yield_now ()
  Effect.yield_now ()
  Effect.yield_now ()
  Fiber.interrupt child
  99
}
"#;

#[test]
fn async_plugin_suspend_pending_and_wake_work_on_every_tier_without_polling() {
    let app = lower(AWAIT_SRC);
    for tier in [Tier::Reference, Tier::Engine, Tier::EngineNative] {
        let host = Arc::new(AsyncPlugin::new(
            CapabilitySet::pure()
                .allow(Capability::Plugins)
                .allow(Capability::Clock),
        ));
        let mut plugins = Plugins::new();
        plugins
            .load(
                Arc::clone(&host) as Arc<dyn PluginHost>,
                CapabilitySet::all(),
            )
            .expect("loads");
        let linked = plugins.link(&app.program, &app.interfaces).expect("links");

        let start = Instant::now();
        let value = run_live(tier, &app, &linked, 200_000).expect("async plugin succeeds");
        let elapsed = start.elapsed();

        assert_eq!(value, 42, "{tier:?}");
        assert!(host.saw_monotonic.load(Ordering::Acquire), "{tier:?}");
        assert!(
            (1..=2).contains(&host.polls.load(Ordering::Acquire)),
            "{tier:?}: expected 1 or 2 polls, got {}",
            host.polls.load(Ordering::Acquire)
        );
        assert_eq!(host.cancels.load(Ordering::Acquire), 0, "{tier:?}");
        assert!(
            elapsed < Duration::from_millis(500),
            "{tier:?}: async wake took too long ({elapsed:?})"
        );
    }
}

#[test]
fn interrupting_a_fiber_parked_in_a_plugin_cancels_the_task_on_both_tiers() {
    let app = lower(CANCEL_SRC);
    for tier in [Tier::Reference, Tier::Engine] {
        let host = Arc::new(AsyncPlugin::new(
            CapabilitySet::pure().allow(Capability::Plugins),
        ));
        let mut plugins = Plugins::new();
        plugins
            .load(
                Arc::clone(&host) as Arc<dyn PluginHost>,
                CapabilitySet::all(),
            )
            .expect("loads");
        let linked = plugins.link(&app.program, &app.interfaces).expect("links");

        let start = Instant::now();
        let value = run_live(tier, &app, &linked, 200_000).expect("interrupted run succeeds");
        let elapsed = start.elapsed();

        assert_eq!(value, 99, "{tier:?}");
        assert_eq!(
            host.cancels.load(Ordering::Acquire),
            1,
            "{tier:?}: aborting a parked fiber must call cancel_task once"
        );
        assert!(
            elapsed < Duration::from_millis(500),
            "{tier:?}: cancel took too long ({elapsed:?})"
        );
    }
}

#[test]
fn plugin_load_enforces_required_host_capabilities() {
    for cap in [
        Capability::Clock,
        Capability::Window,
        Capability::Input,
        Capability::Graphics,
    ] {
        let host = Arc::new(AsyncPlugin::new(
            CapabilitySet::pure().allow(Capability::Plugins).allow(cap),
        ));
        let denied = CapabilitySet::all().deny(cap);
        let err = Plugins::new()
            .load(Arc::clone(&host) as Arc<dyn PluginHost>, denied)
            .expect_err("denied capability must refuse plugin load");
        assert!(
            matches!(err, PluginError::ImportDenied { capability, .. } if capability == cap),
            "expected ImportDenied({cap:?}), got {err:?}"
        );

        Plugins::new()
            .load(host, CapabilitySet::all())
            .expect("granted capability loads");
    }
}
