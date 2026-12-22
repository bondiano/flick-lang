//! The OS loop owns all window-system objects. The VM, including attach and
//! debugger stops, runs independently. No event loop exists until `WindowOpen`.
use std::cell::RefCell;
use std::panic;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver, SyncSender, TrySendError};
use std::sync::{Arc, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

use winit::application::ApplicationHandler;
use winit::event::{ElementState, WindowEvent};
use winit::event_loop::{ActiveEventLoop, ControlFlow, EventLoop, EventLoopProxy};
use winit::keyboard::PhysicalKey;
use winit::window::WindowId;

use super::gpu::Gpu;
use super::input::Event;
use super::surface::Viewport;
use super::{Config, Failure, Shared, closed};

struct Request {
    config: Config,
    gpu: Gpu,
    opening: Opening,
}

// The first request leaves the channel before the OS loop finishes starting.
// If startup fails, a replacement can already be waiting in the channel.
// Resolve any undispatched request when its owner or the receiver is dropped.
struct Opening {
    state: Shared,
}

impl Drop for Opening {
    fn drop(&mut self) {
        let mut state = self.state.lock();
        if !state.ready && !state.closed && state.failure.is_none() {
            state.set_failure(Failure::new("Unavailable", "window event loop stopped"));
        }
    }
}

/// No command backlog. The first request starts the loop, then a wake
/// signals that the single pending frame, open request or close flag changed.
#[derive(Debug, Default)]
struct Wake {
    proxy: OnceLock<EventLoopProxy<()>>,
    stopping: AtomicBool,
}

#[derive(Clone, Debug, Default)]
pub(super) struct Connection(Arc<Wake>);

impl Connection {
    pub fn notify(&self) -> Result<(), Failure> {
        if let Some(proxy) = self.0.proxy.get() {
            proxy.send_event(()).map_err(|_| closed())?;
        }
        Ok(())
    }
}

struct Link {
    send: SyncSender<Request>,
    connection: Connection,
}

impl Drop for Link {
    fn drop(&mut self) {
        self.connection.0.stopping.store(true, Ordering::Release);
        let _ = self.connection.notify();
    }
}

thread_local! {
    static LINK: RefCell<Option<Link>> = const { RefCell::new(None) };
}

pub(super) fn open(config: Config, gpu: Gpu, state: Shared) -> Result<Connection, Failure> {
    LINK.with_borrow(|link| {
        let Some(link) = link else {
            return Err(Failure::new(
                "Unavailable",
                "start the VM with run_with_windows on the main thread",
            ));
        };
        link.send
            .try_send(Request {
                config,
                gpu,
                opening: Opening { state },
            })
            .map_err(|error| match error {
                TrySendError::Full(_) => Failure::new("Timeout", "another window is opening"),
                TrySendError::Disconnected(_) => {
                    Failure::new("Unavailable", "no window event loop")
                }
            })?;
        link.connection.notify()?;
        Ok(link.connection.clone())
    })
}

/// Runs a VM entry point with lazy support for a native window. Call once
/// from the process main thread. The closure runs on a scoped VM thread.
/// Pure and offscreen runs never initialize a display or an event loop.
pub fn run_with_windows<T: Send>(run: impl FnOnce() -> T + Send) -> T {
    thread::scope(|scope| {
        let (send, receive) = mpsc::sync_channel(1);
        let wake = Arc::<Wake>::default();
        let connection = Connection(wake.clone());
        let vm = thread::Builder::new()
            .name("flick-vm".into())
            .stack_size(32 * 1024 * 1024)
            .spawn_scoped(scope, move || {
                LINK.set(Some(Link { send, connection }));
                let result = run();
                drop(LINK.take());
                result
            })
            .expect("start VM thread");
        if let Ok(first) = receive.recv() {
            drive(first, receive, wake);
        }
        vm.join()
            .unwrap_or_else(|error| panic::resume_unwind(error))
    })
}

fn drive(first: Request, receive: Receiver<Request>, wake: Arc<Wake>) {
    let mut builder = EventLoop::with_user_event();
    #[cfg(target_os = "macos")]
    {
        use winit::platform::macos::EventLoopBuilderExtMacOS;
        builder.with_activate_ignoring_other_apps(false);
    }
    let events = match builder.build() {
        Ok(events) => events,
        Err(error) => {
            first
                .opening
                .state
                .lock()
                .set_failure(Failure::new("Unavailable", error.to_string()));
            return;
        }
    };
    let _ = wake.proxy.set(events.create_proxy());
    let mut driver = Driver {
        view: None,
        tick: None,
        first: Some(first),
        receive,
        wake,
    };
    if let Err(error) = events.run_app(&mut driver) {
        driver.fail(Failure::new("Lost", error.to_string()));
    }
}

struct Driver {
    view: Option<Viewport>,
    tick: Option<Instant>,
    first: Option<Request>,
    receive: Receiver<Request>,
    wake: Arc<Wake>,
}

impl Driver {
    fn fail(&self, error: Failure) {
        if let Some(view) = &self.view {
            view.state.lock().set_failure(error);
        } else if let Some(first) = &self.first {
            first.opening.state.lock().set_failure(error);
        }
    }

    fn remove(&mut self) {
        if let Some(view) = self.view.take() {
            view.state.lock().close();
        }
    }

    fn create(&mut self, events: &ActiveEventLoop, request: Request) {
        let state = &request.opening.state;
        if state.lock().closed {
            return;
        }
        if self.view.is_some() {
            state
                .lock()
                .set_failure(Failure::new("Invalid", "another window is still active"));
            return;
        }
        match Viewport::create(events, request.config, request.gpu, state.clone()) {
            Ok(view) => {
                self.view = Some(view);
                state.lock().mark_ready();
            }
            Err(error) => state.lock().set_failure(error),
        }
    }

    fn dispatch(&mut self, events: &ActiveEventLoop) {
        if self.wake.stopping.load(Ordering::Acquire) {
            self.remove();
            events.exit();
            return;
        }
        if let Some(view) = &self.view {
            let state = view.state.lock();
            if state.closed {
                drop(state);
                self.remove();
            } else if state.pending.is_some() {
                view.window.request_redraw();
            }
        }
        if let Some(first) = self.first.take() {
            self.create(events, first);
        }
        if let Ok(next) = self.receive.try_recv() {
            self.create(events, next);
        }
    }
}

impl ApplicationHandler for Driver {
    fn resumed(&mut self, events: &ActiveEventLoop) {
        if let Some(view) = &mut self.view {
            view.resize(view.window.inner_size());
        }
        self.dispatch(events);
    }

    fn suspended(&mut self, _: &ActiveEventLoop) {
        if let Some(view) = &mut self.view {
            view.resize((0, 0).into());
        }
    }

    fn user_event(&mut self, events: &ActiveEventLoop, (): ()) {
        self.dispatch(events);
    }

    fn window_event(&mut self, _: &ActiveEventLoop, id: WindowId, event: WindowEvent) {
        let Some(view) = self.view.as_mut().filter(|v| v.window.id() == id) else {
            return;
        };
        let input = |event| view.state.lock().push_input(event);
        match event {
            WindowEvent::CloseRequested | WindowEvent::Destroyed => self.remove(),
            WindowEvent::Focused(false) => view.state.lock().focus_lost(),
            WindowEvent::KeyboardInput {
                event,
                is_synthetic: false,
                ..
            } => {
                if let PhysicalKey::Code(key) = event.physical_key {
                    let key = format!("{key:?}");
                    input(match event.state {
                        ElementState::Pressed => Event::KeyDown(key, event.repeat),
                        ElementState::Released => Event::KeyUp(key),
                    });
                }
            }
            WindowEvent::CursorMoved { position, .. } => {
                input(Event::PointerMove(position.x, position.y));
            }
            WindowEvent::MouseInput { state, button, .. } => {
                let button = format!("{button:?}");
                input(match state {
                    ElementState::Pressed => Event::PointerDown(button),
                    ElementState::Released => Event::PointerUp(button),
                });
            }
            WindowEvent::Resized(size) => view.resize(size),
            WindowEvent::ScaleFactorChanged { scale_factor, .. } => {
                input(Event::ScaleChanged(scale_factor));
                view.resize(view.window.inner_size());
            }
            WindowEvent::Occluded(occluded) => {
                let minimized = view.window.is_minimized();
                let size = view.window.inner_size().into();
                let restored = view.state.lock().visibility(occluded, minimized, size);
                if restored {
                    view.configured = false;
                    view.window.request_redraw();
                }
            }
            WindowEvent::RedrawRequested => {
                if let Err(failure) = view.redraw() {
                    self.fail(failure);
                }
            }
            _ => {}
        }
    }

    fn about_to_wait(&mut self, events: &ActiveEventLoop) {
        let busy = self.view.as_ref().is_some_and(|view| {
            let active = view.state.lock().check().is_ok();
            active && (view.retry || view.gpu.outstanding())
        });
        if !busy {
            self.tick = None;
            events.set_control_flow(ControlFlow::Wait);
            return;
        }
        // Keep the deadline across early wakes (e.g. continuous mouse motion).
        let now = Instant::now();
        let interval = Duration::from_millis(16);
        let mut tick = self.tick.unwrap_or(now + interval);
        if now >= tick
            && let Some(view) = &self.view
        {
            if view.retry {
                view.window.request_redraw();
            }
            if let Err(error) = view.gpu.poll() {
                self.fail(error);
            }
            tick = now + interval;
        }
        self.tick = Some(tick);
        events.set_control_flow(ControlFlow::WaitUntil(tick));
    }

    fn exiting(&mut self, _: &ActiveEventLoop) {
        self.remove();
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Mutex;

    use super::*;
    use crate::host::window::State;

    #[test]
    fn driver_exit_resolves_an_open_queued_while_starting_the_loop() {
        let state = Shared(Arc::new(Mutex::new(State::new(1))));
        let (send, receive) = mpsc::sync_channel(1);
        send.try_send(Opening {
            state: state.clone(),
        })
        .expect("queued replacement");
        drop(receive);
        assert_eq!(
            state.lock().check().expect_err("no driver").reason,
            "Unavailable"
        );
    }

    #[test]
    fn dispatch_preserves_an_open_result_or_a_more_specific_failure() {
        let state = Shared(Arc::new(Mutex::new(State::new(1))));
        state.lock().ready = true;
        drop(Opening {
            state: state.clone(),
        });
        state.lock().check().expect("ready");
        state.lock().ready = false;
        state.lock().failure = Some(Failure::new("Lost", "driver failure"));
        drop(Opening {
            state: state.clone(),
        });
        assert_eq!(state.lock().check().expect_err("preserved").reason, "Lost");
    }
}
