//! Native `HostWait` / `HostWaitReady` dispatcher routing handle waits to GPU
//! or window wake sources on [`HostWakeHub`], plus feature-disabled fallbacks.

use std::sync::Arc;

use flick_core::ir::memory::HostServiceIntrinsic;
use flick_vm_core::{Error, Heap, Value};
#[cfg(not(feature = "window"))]
use flick_vm_stdlib::host::run_service_pure;
#[cfg(not(feature = "sqlite"))]
use flick_vm_stdlib::host::sqlite_error;
use flick_vm_stdlib::{HostWaitAction, HostWakeHub, SessionPluginBridge, VmHooks};

use super::NativeHostTable;

pub(super) fn set_table_wake_hub(table: &mut NativeHostTable, hub: Arc<HostWakeHub>) {
    #[cfg(feature = "graphics")]
    table.gpu.set_wake_hub(Arc::clone(&hub));
    table.wake_hub = Some(hub);
}

pub(super) fn set_table_plugin_bridge(
    table: &mut NativeHostTable,
    bridge: Arc<SessionPluginBridge>,
) {
    #[cfg(feature = "graphics")]
    table.gpu.set_plugin_bridge(Arc::clone(&bridge));
    table.plugin_bridge = Some(bridge);
}

pub(super) fn prepare_native_wait(
    table: &mut NativeHostTable,
    op: HostServiceIntrinsic,
    heap: &Heap,
    handle: &Value,
    hub: &Arc<HostWakeHub>,
    now_ns: u64,
) -> Option<HostWaitAction> {
    #[cfg(feature = "window")]
    if let Some(action) = super::window::prepare_wait(table.window.as_ref(), op, heap, handle, hub)
    {
        return Some(action);
    }
    #[cfg(feature = "graphics")]
    if op == HostServiceIntrinsic::HostWait
        && let Some(action) = super::gpu::prepare_wait(&table.gpu, heap, handle, hub, now_ns)
    {
        return Some(action);
    }
    let _ = (table, op, heap, handle, hub, now_ns);
    None
}

#[cfg(not(feature = "window"))]
pub(super) fn unavailable(
    heap: &mut Heap,
    op: HostServiceIntrinsic,
    _: &[Value],
    _: &mut dyn VmHooks,
) -> Result<Value, Error> {
    run_service_pure(heap, op)
}

pub(super) fn run_http(
    heap: &mut Heap,
    op: HostServiceIntrinsic,
    args: &[Value],
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    #[cfg(feature = "http")]
    {
        super::http::run(heap, op, args, hooks)
    }
    #[cfg(not(feature = "http"))]
    {
        let _ = (heap, op, args, hooks);
        Err(Error::UnsupportedOperation(
            "HTTP server support requires building flick-vm with the `http` feature",
        ))
    }
}

#[cfg(not(feature = "sqlite"))]
pub(super) fn sqlite_unavailable(
    heap: &mut Heap,
    op: HostServiceIntrinsic,
) -> Result<Value, Error> {
    if op == HostServiceIntrinsic::SqliteOpen {
        sqlite_error::unavailable(heap, sqlite_error::NOT_BUILT)
    } else {
        Err(Error::UnsupportedOperation(
            "SQLite requires building flick-vm with the `sqlite` feature",
        ))
    }
}
