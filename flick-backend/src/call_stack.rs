//! Threads with a stack that is deep enough for the call of a component.

use std::cell::Cell;
#[cfg(feature = "host")]
use std::panic::resume_unwind;
use std::thread::{self, Scope, ScopedJoinHandle};

/// The Wasm stack of a call: release optimization of a long function recurses
/// as deep as its let chain, and 16 MiB fit 10,000 lines.
pub const MAX_WASM_STACK: usize = 16 << 20;
/// The native stack of a call: the Wasm stack and the host's frames around it.
const CALL_STACK: usize = MAX_WASM_STACK + (4 << 20);

thread_local! {
    /// Whether the stack of this thread has room for a call.
    static ROOM: Cell<bool> = const { Cell::new(false) };
}

/// Starts `run` on a thread that makes the calls of components itself, one
/// after another. Build threads make thousands of them.
pub fn spawn_with_call_stack<'scope, T: Send + 'scope>(
    scope: &'scope Scope<'scope, '_>,
    run: impl FnOnce() -> T + Send + 'scope,
) -> ScopedJoinHandle<'scope, T> {
    thread::Builder::new()
        .stack_size(CALL_STACK)
        .spawn_scoped(scope, || {
            ROOM.set(true);
            run()
        })
        .expect("a thread for component calls")
}

/// Runs `call`, which enters a component, with room for the Wasm stack the
/// engine allows, whatever stack the caller has.
#[cfg(feature = "host")]
pub fn on_call_stack<T: Send>(call: impl FnOnce() -> T + Send) -> T {
    // a call inside this one finds the stack in use
    if ROOM.replace(false) {
        let result = call();
        ROOM.set(true);
        return result;
    }
    thread::scope(|scope| {
        thread::Builder::new()
            .stack_size(CALL_STACK)
            .spawn_scoped(scope, call)
            .expect("a thread for a component call")
            .join()
            .unwrap_or_else(|panic| resume_unwind(panic))
    })
}

#[cfg(all(test, feature = "host"))]
mod tests {
    use std::thread;

    use super::{on_call_stack, spawn_with_call_stack};

    #[test]
    fn a_thread_with_room_makes_its_calls_itself() {
        let here = || thread::current().id();
        assert_ne!(on_call_stack(here), here());
        thread::scope(|scope| {
            let calls = spawn_with_call_stack(scope, || {
                for _ in 0..2 {
                    let (outer, inner) = on_call_stack(|| (here(), on_call_stack(here)));
                    assert_eq!(outer, here());
                    assert_ne!(inner, outer, "the stack is in use");
                }
            });
            calls.join().expect("the calls");
        });
    }
}
