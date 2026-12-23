//! Window ownership is split between a session ticket and the main-thread
//! event loop. They share only a short-lived lock on bounded event/frame data.
mod driver;
mod input;
mod plugin_bridge;
mod state;
mod surface;
mod values;

use std::sync::atomic::{AtomicI64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

use flick_core::ir::memory::HostServiceIntrinsic;
use flick_vm_core::{Error, Heap, Value};
use flick_vm_stdlib::host::run_service_pure;
use flick_vm_stdlib::{
    HostMode, HostWaitAction, HostWakeHub, HostWakeKey, SessionPluginBridge, VmHooks,
};

use super::error_map::{handle_id, ok};
use super::gpu::{self, Failure, frame_pass::DeferredSeq, render_failure};
use super::{NativeHostTable, graphics_error, table_mut};
pub use driver::run_with_windows;
pub(crate) use state::FramePassBatch;
use state::State;
use values::Config;

const WINDOW: &str = "$vm_window";
const FRAME: &str = "$vm_frame";

fn closed() -> Failure {
    Failure::new("Closed", "closed or foreign window or frame")
}

fn next_id() -> Result<i64, Failure> {
    static NEXT: AtomicI64 = AtomicI64::new(1);
    NEXT.try_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
        .map_err(|_| Failure::new("OutOfMemory", "window handles exhausted"))
}

#[derive(Clone, Debug)]
struct Shared(Arc<Mutex<State>>);

impl Shared {
    fn lock(&self) -> MutexGuard<'_, State> {
        self.0.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

#[derive(Debug)]
pub(super) struct SessionWindow {
    id: i64,
    device: i64,
    state: Shared,
    driver: driver::Connection,
    plugin_bridge: Option<Arc<SessionPluginBridge>>,
}

impl SessionWindow {
    pub fn live_handle_count(&self) -> usize {
        1 + usize::from(self.state.lock().frame_id().is_some())
    }

    pub fn summarize(&self, out: &mut Vec<(String, String, String)>) {
        out.push((
            format!("window#{}", self.id),
            "Vm.Window.Window".into(),
            "an OS window cannot be serialized".into(),
        ));
        if let Some(id) = self.state.lock().frame_id() {
            out.push((
                format!("frame#{id}"),
                "Vm.Graphics.Frame".into(),
                "a borrowed frame cannot be serialized".into(),
            ));
        }
    }

    fn open(table: &NativeHostTable, device: i64, config: Config) -> Result<Self, Failure> {
        if table.window.is_some() {
            return Err(Failure::new("Invalid", "only one window can be open"));
        }
        let gpu = table.gpu.get(device)?.clone();
        let id = next_id()?;
        let state = Shared(Arc::new(Mutex::new(State::with_wake(
            config.capacity,
            id,
            table.wake_hub.clone(),
        ))));
        let driver = driver::open(config, gpu, state.clone())?;
        let plugin_bridge = table.plugin_bridge.clone();
        if let Some(bridge) = &plugin_bridge {
            bridge.set_window(Some(Arc::new(plugin_bridge::WindowPluginHandle {
                id,
                state: state.clone(),
                driver: driver.clone(),
            })));
        }
        Ok(Self {
            id,
            device,
            state,
            driver,
            plugin_bridge,
        })
    }

    pub(super) fn frame_target_info(
        &self,
        device_id: i64,
        frame_id: i64,
    ) -> Result<(u32, u32, wgpu::TextureFormat), Failure> {
        self.state
            .lock()
            .check_frame_target(self.device, device_id, frame_id)
    }

    pub(super) fn record_frame_passes(
        &self,
        batch: FramePassBatch,
        reserve_seq: impl FnOnce() -> Result<DeferredSeq, Failure>,
    ) -> Result<u64, Failure> {
        self.state
            .lock()
            .record_passes(self.device, batch, reserve_seq)
    }
}

impl Drop for SessionWindow {
    fn drop(&mut self) {
        if let Some(bridge) = &self.plugin_bridge {
            bridge.clear_window_if(self.id);
        }
        self.state.lock().close();
        let _ = self.driver.notify();
    }
}

fn open(heap: &mut Heap, table: &mut NativeHostTable, args: &[Value]) -> Result<Value, Error> {
    let Ok(device) = gpu::device_id(heap, &args[0]) else {
        return graphics_error(heap, "Invalid", "expected a graphics device");
    };
    let window = match Config::read(heap, &args[1])
        .and_then(|config| SessionWindow::open(table, device, config))
    {
        Ok(window) => window,
        Err(error) => return render_failure(heap, error),
    };
    let value = heap.construct(WINDOW, vec![Value::Int64(window.id)])?;
    let result = ok(heap, value)?;
    table.window = Some(window);
    Ok(result)
}

fn acquire(heap: &mut Heap, window: &SessionWindow) -> Result<Value, Error> {
    let id = match window.state.lock().acquire() {
        Ok(id) => id,
        Err(error) => return render_failure(heap, error),
    };
    let result = heap
        .construct(FRAME, vec![Value::Int64(id)])
        .and_then(|frame| ok(heap, frame));
    if result.is_err() {
        window.state.lock().abandon(id);
    }
    result
}

fn surface_format(heap: &mut Heap, window: &SessionWindow) -> Result<Value, Error> {
    let format = {
        let state = window.state.lock();
        if let Err(error) = state.check() {
            return render_failure(heap, error);
        }
        state.surface_format
    };
    let Some(format) = format else {
        return render_failure(heap, Failure::new("Invalid", "window surface is not ready"));
    };
    let tag = match values::texture_format_tag(format) {
        Ok(tag) => tag,
        Err(error) => return render_failure(heap, error),
    };
    let value = heap.construct(tag, vec![])?;
    ok(heap, value)
}

pub(super) fn prepare_wait(
    window: Option<&SessionWindow>,
    op: HostServiceIntrinsic,
    heap: &Heap,
    handle: &Value,
    hub: &Arc<HostWakeHub>,
) -> Option<HostWaitAction> {
    if heap.tag(handle).ok()? != WINDOW {
        return None;
    }
    let id = handle_id(heap, handle, WINDOW).ok()?;
    let Some(win) = window.filter(|w| w.id == id) else {
        return Some(HostWaitAction::Ready);
    };
    let key = match op {
        HostServiceIntrinsic::HostWaitReady => HostWakeKey::WindowReady(id),
        HostServiceIntrinsic::HostWait => HostWakeKey::WindowInput(id),
        _ => return None,
    };
    let seen = hub.version(key);
    let state = win.state.lock();
    let settled = match op {
        HostServiceIntrinsic::HostWaitReady => {
            state.ready || state.closed || state.failure.is_some()
        }
        HostServiceIntrinsic::HostWait => {
            !state.input.is_empty() || state.closed || state.failure.is_some()
        }
        _ => true,
    };
    drop(state);
    if settled {
        return Some(HostWaitAction::Ready);
    }
    Some(hub.register_if_unchanged(key, seen, None))
}

pub(super) fn run(
    heap: &mut Heap,
    op: HostServiceIntrinsic,
    args: &[Value],
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    use HostServiceIntrinsic as H;
    if hooks.host_mode() == HostMode::Deterministic {
        return run_service_pure(heap, op);
    }
    let table =
        table_mut(hooks).ok_or(Error::UnsupportedOperation("window host is unavailable"))?;
    if op == H::WindowOpen {
        return open(heap, table, args);
    }
    let is_frame = matches!(op, H::GraphicsClear | H::WindowFinish | H::WindowAbandon);
    let id = match handle_id(heap, &args[0], if is_frame { FRAME } else { WINDOW }) {
        Ok(id) => id,
        Err(error) if matches!(op, H::WindowClose | H::WindowAbandon) => return Err(error),
        Err(_) => return graphics_error(heap, "Invalid", "expected a window or frame"),
    };
    if op == H::WindowClose {
        table.window.take_if(|window| window.id == id);
        return Ok(Value::Unit);
    }
    if op == H::WindowAbandon {
        if let Some(window) = &table.window {
            window.state.lock().abandon(id);
        }
        return Ok(Value::Unit);
    }
    let Some(window) = table.window.as_ref().filter(|w| is_frame || w.id == id) else {
        return render_failure(heap, closed());
    };
    let device = table.gpu.get(window.device);
    if op == H::WindowReady {
        let result = device.and_then(|_| {
            let state = window.state.lock();
            state.check().map(|()| state.ready)
        });
        return match result {
            Ok(ready) => ok(heap, Value::Bool(ready)),
            Err(error) => {
                drop(table.window.take());
                render_failure(heap, error)
            }
        };
    }
    if let Err(failure) = device {
        return render_failure(heap, failure);
    }
    let result = match op {
        H::WindowSurfaceFormat => return surface_format(heap, window),
        H::WindowAcquire => return acquire(heap, window),
        H::InputPoll => {
            let event = {
                let mut state = window.state.lock();
                if let Some(error) = &state.failure {
                    return graphics_error(heap, error.reason, &error.message);
                }
                let event = state.input.pop();
                if state.closed && event.is_none() {
                    return render_failure(heap, closed());
                }
                event
            };
            let value = values::event(heap, event)?;
            return ok(heap, value);
        }
        H::GraphicsClear => {
            values::color(heap, &args[1]).and_then(|color| window.state.lock().clear(id, color))
        }
        H::WindowFinish => {
            let present = match heap.tag(&args[1])? {
                "Vm.Window.Decision.Present" => true,
                "Vm.Window.Decision.Discard" => false,
                _ => return graphics_error(heap, "Invalid", "invalid frame decision"),
            };
            let wake = window.state.lock().finish(id, present);
            wake.and_then(|wake| if wake { window.driver.notify() } else { Ok(()) })
        }
        _ => return Err(Error::UnsupportedOperation("invalid window operation")),
    };
    match result {
        Ok(()) => ok(heap, Value::Unit),
        Err(error) => render_failure(heap, error),
    }
}

#[cfg(test)]
mod tests {
    use std::slice;

    use flick_vm_stdlib::{HostContext, HostServices};

    use super::super::NATIVE_HOST_OPS;
    use super::*;
    use HostServiceIntrinsic as H;

    #[test]
    fn lost_device_during_open_releases_window_and_finalization_cannot_close_a_replacement() {
        let mut heap = Heap::new();
        let mut services = HostServices::with_ops(&NATIVE_HOST_OPS);
        let mut fuel = u64::MAX;
        let mut stdout = String::new();
        let mut hooks = HostContext::new(&mut fuel, HostMode::LiveOs, &mut stdout)
            .with_host_services(&mut services);
        let ticket = |id| SessionWindow {
            id,
            device: -1,
            state: Shared(Arc::new(Mutex::new(State::new(1)))),
            driver: driver::Connection::default(),
            plugin_bridge: None,
        };
        let request = ticket(1);
        let old = request.state.clone();
        table_mut(&mut hooks).expect("native").window = Some(request);
        let window = heap
            .construct(WINDOW, vec![Value::Int64(1)])
            .expect("window");
        let failure = run(
            &mut heap,
            H::WindowReady,
            slice::from_ref(&window),
            &mut hooks,
        )
        .expect("typed error");
        assert_eq!(heap.tag(&failure).expect("tag"), "Prelude.Result.Err");
        assert!(old.lock().closed);
        assert!(table_mut(&mut hooks).expect("native").window.is_none());
        let next = ticket(2);
        let current = next.state.clone();
        table_mut(&mut hooks).expect("native").window = Some(next);
        run(
            &mut heap,
            H::WindowClose,
            slice::from_ref(&window),
            &mut hooks,
        )
        .expect("old finalizer");
        assert!(!current.lock().closed);
        assert_eq!(services.live_handle_count(), 1);
        drop(services);
        assert!(current.lock().closed);
        heap.drop_values(vec![window, failure]).expect("release");
        heap.finish().expect("leak");
    }
}
