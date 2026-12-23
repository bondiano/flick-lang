//! Tier-neutral host modes, deterministic/callback host fallback primitives,
//! and the pluggable [`NativeHostOps`] / [`NativeHostState`] seam implemented
//! by `flick-vm-host`.

pub mod error_format;
pub mod plugin_bridge;
mod pure_service;
pub mod sqlite_error;
pub mod wake;

use std::any::Any;
use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::time::Instant;

use flick_core::ir::Lit;
use flick_core::ir::memory::{HostPrimitive, HostServiceIntrinsic};
use flick_vm_core::sandbox::{
    CapabilitySet, missing_host_service_capability, required_capability_for_host_primitive,
};
use flick_vm_core::{ClosureParts, Error, Heap, Value};

use crate::foreign_bridge::default_host_runtime;
use crate::hooks::VmHooks;
use crate::primitives::IsaacRng;
pub use error_format::{format_uncaught_cause, format_uncaught_raised};
pub use plugin_bridge::SessionPluginBridge;
pub use pure_service::{graphics_error, run_service_pure};
pub use wake::{HostWaitAction, HostWakeHub, HostWakeKey};

/// The deterministic wall clock, in milliseconds since the epoch: 2025-06-15T17:46:40Z.
pub const MILLIS: f64 = 1_750_000_000_000.0;

/// The deterministic wall clock in nanoseconds, [`MILLIS`] exactly.
pub const NANOS: i64 = 1_750_000_000_000_000_000;

/// The deterministic monotonic clock, in nanoseconds.
pub const MONOTONIC_NANOS: i64 = 0;

/// Every deterministic draw of `Host.Random.next`, in [0, 1).
pub const DRAW: f64 = 0.5;

static FALLBACK_ENTROPY_COUNTER: AtomicU64 = AtomicU64::new(1);

/// Selects how host services behave during VM execution.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum HostMode {
    /// Deterministic reference-model host: fixed clock/draw, empty env/vars/args.
    #[default]
    Deterministic,
    /// Live OS process environment, clocks, randomness, filesystem, and child processes.
    LiveOs,
}

/// Execution-owned mutable native OS resource table stored inside [`HostServices`].
pub trait NativeHostState: fmt::Debug + Send {
    fn live_handle_count(&self) -> usize;
    fn active_resource_summaries(&self) -> Vec<(String, String, String)>;
    fn relink_http_handlers(
        &mut self,
        heap: &mut Heap,
        relinks: &[(ClosureParts, Value)],
    ) -> Result<(), Error>;
    fn take_http_handlers(&mut self, roots: &mut Vec<Value>);
    fn as_any(&self) -> &dyn Any;
    fn as_any_mut(&mut self) -> &mut dyn Any;
    #[cfg(not(target_arch = "wasm32"))]
    fn enable_gpu_timestamps(&mut self) {}
    #[cfg(not(target_arch = "wasm32"))]
    fn gpu_stats(&self) -> Option<flick_vm_core::GpuRunStats> {
        None
    }
    fn set_wake_hub(&mut self, _hub: Arc<HostWakeHub>) {}
    fn set_plugin_bridge(&mut self, _bridge: Arc<SessionPluginBridge>) {}
    fn prepare_host_wait(
        &mut self,
        _op: HostServiceIntrinsic,
        _heap: &Heap,
        _handle: &Value,
        _hub: &Arc<HostWakeHub>,
        _now_ns: u64,
    ) -> Option<HostWaitAction> {
        None
    }
}

/// Stateless native OS host operations dispatcher implemented by `flick-vm-host`.
pub trait NativeHostOps: fmt::Debug + Send + Sync {
    fn new_state(&self) -> Box<dyn NativeHostState>;
    fn run_host_primitive(
        &self,
        heap: &mut Heap,
        primitive: HostPrimitive,
        value: &Value,
        hooks: &mut dyn VmHooks,
    ) -> Result<Value, Error>;
    fn run_host_service(
        &self,
        heap: &mut Heap,
        op: HostServiceIntrinsic,
        args: &[Value],
        hooks: &mut dyn VmHooks,
    ) -> Result<Value, Error>;
}

/// Execution-owned table of live OS resources (open file handles, scoped temp
/// paths, child processes, HTTP servers, SQLite connections, monotonic clock
/// anchor, and OS-seeded PRNG state).
#[derive(Debug)]
pub struct HostServices {
    ops: Option<&'static dyn NativeHostOps>,
    state: Option<Box<dyn NativeHostState>>,
    wake_hub: Arc<HostWakeHub>,
    plugin_bridge: Arc<SessionPluginBridge>,
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    pub monotonic_start: Instant,
    pub os_rng: Option<IsaacRng>,
}

impl Default for HostServices {
    fn default() -> Self {
        Self::new()
    }
}

impl HostServices {
    #[must_use]
    pub fn new() -> Self {
        default_host_runtime().new_host_services()
    }

    /// Creates a pure [`HostServices`] table with no native OS backend.
    #[must_use]
    pub fn pure() -> Self {
        let wake_hub = Arc::new(HostWakeHub::new());
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        let monotonic_start = Instant::now();
        let plugin_bridge = Arc::new(SessionPluginBridge::new(
            Arc::clone(&wake_hub),
            #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
            monotonic_start,
        ));
        Self {
            ops: None,
            state: None,
            wake_hub,
            plugin_bridge,
            #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
            monotonic_start,
            os_rng: None,
        }
    }

    /// Creates a [`HostServices`] backed by a native OS host implementation.
    #[must_use]
    pub fn with_ops(ops: &'static dyn NativeHostOps) -> Self {
        let wake_hub = Arc::new(HostWakeHub::new());
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        let monotonic_start = Instant::now();
        let plugin_bridge = Arc::new(SessionPluginBridge::new(
            Arc::clone(&wake_hub),
            #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
            monotonic_start,
        ));
        let mut state = ops.new_state();
        state.set_wake_hub(Arc::clone(&wake_hub));
        state.set_plugin_bridge(Arc::clone(&plugin_bridge));
        Self {
            ops: Some(ops),
            state: Some(state),
            wake_hub,
            plugin_bridge,
            #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
            monotonic_start,
            os_rng: None,
        }
    }

    #[must_use]
    pub const fn ops(&self) -> Option<&'static dyn NativeHostOps> {
        self.ops
    }

    #[must_use]
    pub const fn wake_hub(&self) -> &Arc<HostWakeHub> {
        &self.wake_hub
    }

    #[must_use]
    pub const fn plugin_bridge(&self) -> &Arc<SessionPluginBridge> {
        &self.plugin_bridge
    }

    /// Updates the plugin bridge's clock mode and current virtual monotonic
    /// timestamp before invoking plugin host functions.
    pub fn sync_plugin_clock(&self, mode: HostMode, virtual_now_ns: u64) {
        self.plugin_bridge.sync_clock(mode, virtual_now_ns);
    }

    /// Prepares a cooperative fiber park for `HostWait` / `HostWaitReady`.
    /// Native hosts check resource readiness atomically against `wake_hub`;
    /// recording or deterministic hosts park indefinitely until interrupted.
    pub fn prepare_host_wait(
        &mut self,
        op: HostServiceIntrinsic,
        heap: &Heap,
        handle: &Value,
        now_ns: u64,
    ) -> HostWaitAction {
        if let Some(action) = self
            .state
            .as_mut()
            .and_then(|s| s.prepare_host_wait(op, heap, handle, &self.wake_hub, now_ns))
        {
            return action;
        }
        HostWaitAction::Park(self.wake_hub.register_indefinite())
    }

    /// Downcasts the active native state, lazily initializing it with `ops` if absent.
    pub fn state_mut_or_init<T: NativeHostState + 'static>(
        &mut self,
        ops: &'static dyn NativeHostOps,
    ) -> &mut T {
        self.ops.get_or_insert(ops);
        let hub = Arc::clone(&self.wake_hub);
        let bridge = Arc::clone(&self.plugin_bridge);
        self.state
            .get_or_insert_with(|| {
                let mut state = ops.new_state();
                state.set_wake_hub(hub);
                state.set_plugin_bridge(bridge);
                state
            })
            .as_any_mut()
            .downcast_mut::<T>()
            .expect("native host state matches NativeHostOps")
    }

    /// Downcasts the active native state, lazily initializing it from the
    /// registered default [`NativeHostOps`] if absent.
    #[must_use]
    pub fn state_mut<T: NativeHostState + 'static>(&mut self) -> Option<&mut T> {
        if self.state.is_none()
            && let Some(ops) = self.ops.or_else(|| default_host_runtime().host_ops)
        {
            self.ops = Some(ops);
            let mut state = ops.new_state();
            state.set_wake_hub(Arc::clone(&self.wake_hub));
            state.set_plugin_bridge(Arc::clone(&self.plugin_bridge));
            self.state = Some(state);
        }
        self.state.as_mut()?.as_any_mut().downcast_mut::<T>()
    }

    /// Returns the number of currently live native OS handles.
    #[must_use]
    pub fn live_handle_count(&self) -> usize {
        self.state.as_ref().map_or(0, |s| s.live_handle_count())
    }

    /// Summarizes currently open native OS resources as `(name, kind, reason)`
    /// tuples for `:image save`.
    #[must_use]
    pub fn active_resource_summaries(&self) -> Vec<(String, String, String)> {
        self.state
            .as_ref()
            .map_or_else(Vec::new, |s| s.active_resource_summaries())
    }

    /// Hands native HTTP servers new handler values on hot swap.
    pub fn relink_http_handlers(
        &mut self,
        heap: &mut Heap,
        relinks: &[(ClosureParts, Value)],
    ) -> Result<(), Error> {
        self.state
            .as_mut()
            .map_or(Ok(()), |s| s.relink_http_handlers(heap, relinks))
    }

    /// Drains rooted HTTP handler closures owned by active listeners on teardown.
    pub fn take_http_handlers(&mut self, roots: &mut Vec<Value>) {
        if let Some(state) = self.state.as_mut() {
            state.take_http_handlers(roots);
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub fn enable_gpu_timestamps(&mut self) {
        if let Some(state) = self.state.as_mut() {
            state.enable_gpu_timestamps();
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[must_use]
    pub fn gpu_stats(&self) -> Option<flick_vm_core::GpuRunStats> {
        self.state.as_ref().and_then(|s| s.gpu_stats())
    }
}

/// Evaluates a [`HostPrimitive`], dispatching to [`NativeHostOps`] when
/// attached or using the pure deterministic/callback implementation otherwise.
pub fn run_with_hooks(
    heap: &mut Heap,
    primitive: HostPrimitive,
    value: &Value,
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    if let Some((capability, binding)) = required_capability_for_host_primitive(primitive)
        && !hooks.capabilities().contains(capability)
    {
        return Err(Error::CapabilityDenied {
            capability,
            binding: binding.to_owned(),
        });
    }
    let ops = hooks
        .host_services()
        .and_then(|s| s.ops())
        .or_else(|| default_host_runtime().host_ops);
    if let Some(ops) = ops {
        return ops.run_host_primitive(heap, primitive, value, hooks);
    }
    run_primitive_pure(heap, primitive, value, hooks)
}

/// Pure (`wasm32`-clean) implementation of [`HostPrimitive`] supporting
/// deterministic mode and embedder-provided `HostCallbacks`.
pub fn run_primitive_pure(
    heap: &mut Heap,
    primitive: HostPrimitive,
    value: &Value,
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    match primitive {
        HostPrimitive::StderrLine => {
            let mut text = heap.string_lossy(value)?;
            text.push('\n');
            hooks.write_stderr(&text);
            Ok(Value::Unit)
        }
        HostPrimitive::StdoutWrite => {
            let text = heap.string_lossy(value)?;
            hooks.write_stdout(&text);
            Ok(Value::Unit)
        }
        HostPrimitive::Env => pure_get_env(heap, value, hooks),
        HostPrimitive::Vars => pure_list_vars(heap, hooks),
        HostPrimitive::Args => pure_list_args(heap, hooks),
        HostPrimitive::CurrentTimeMillis => Ok(pure_time_millis(hooks)),
        HostPrimitive::CurrentTimeNanos => pure_time_nanos(heap, hooks),
        HostPrimitive::MonotonicTimeNanos => pure_monotonic_nanos(heap, hooks),
        HostPrimitive::RandomNext => Ok(Value::Float(pure_random_next(hooks))),
        HostPrimitive::ProcessSpawn => Err(Error::UnsupportedOperation("a child process")),
    }
}

/// Check the ABI and the session grants before any host work, including
/// when calling the native dispatcher directly.
pub fn validate_service(
    heap: &Heap,
    op: HostServiceIntrinsic,
    args: &[Value],
    capabilities: CapabilitySet,
) -> Result<(), Error> {
    if args.len() != op.arity() {
        return Err(Error::StructureArity {
            expected: op.arity(),
            actual: args.len(),
        });
    }
    heap.admit_values(args)?;
    if let Some((capability, binding)) = missing_host_service_capability(op, capabilities) {
        return Err(Error::CapabilityDenied {
            capability,
            binding,
        });
    }
    Ok(())
}

/// Evaluates a [`HostServiceIntrinsic`], dispatching to [`NativeHostOps`] when
/// attached or returning typed unavailable/unsupported errors on pure builds.
pub fn run_service_with_hooks(
    heap: &mut Heap,
    op: HostServiceIntrinsic,
    args: &[Value],
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    validate_service(heap, op, args, hooks.capabilities())?;
    let ops = hooks
        .host_services()
        .and_then(|s| s.ops())
        .or_else(|| default_host_runtime().host_ops);
    if let Some(ops) = ops {
        return ops.run_host_service(heap, op, args, hooks);
    }
    run_service_pure(heap, op)
}

fn pure_get_env(heap: &mut Heap, key_val: &Value, hooks: &mut dyn VmHooks) -> Result<Value, Error> {
    let key = heap.string(key_val)?.to_owned();
    match hooks.host_mode() {
        HostMode::Deterministic => heap.construct("Prelude.Option.None", vec![]),
        HostMode::LiveOs => {
            if let Some(found) = hooks.host_env_var(&key) {
                let text = heap.literal(&Lit::String(found))?;
                heap.construct("Prelude.Option.Some", vec![text])
            } else {
                heap.construct("Prelude.Option.None", vec![])
            }
        }
    }
}

fn pure_list_vars(heap: &mut Heap, hooks: &mut dyn VmHooks) -> Result<Value, Error> {
    match hooks.host_mode() {
        HostMode::Deterministic => heap.construct("$list", vec![]),
        HostMode::LiveOs => {
            let entries = hooks.host_env_vars().unwrap_or_default();
            let mut pairs = Vec::with_capacity(entries.len());
            for (k, v) in entries {
                let key = match heap.literal(&Lit::String(k)) {
                    Ok(val) => val,
                    Err(err) => {
                        heap.drop_values(pairs)?;
                        return Err(err);
                    }
                };
                let val = match heap.literal(&Lit::String(v)) {
                    Ok(val) => val,
                    Err(err) => {
                        heap.drop_value(key)?;
                        heap.drop_values(pairs)?;
                        return Err(err);
                    }
                };
                match heap.construct("$tuple", vec![key, val]) {
                    Ok(pair) => pairs.push(pair),
                    Err(err) => {
                        heap.drop_values(pairs)?;
                        return Err(err);
                    }
                }
            }
            heap.construct("$list", pairs)
        }
    }
}

fn pure_list_args(heap: &mut Heap, hooks: &mut dyn VmHooks) -> Result<Value, Error> {
    match hooks.host_mode() {
        HostMode::Deterministic => heap.construct("$list", vec![]),
        HostMode::LiveOs => {
            let args: Vec<String> = hooks.program_args().to_vec();
            let mut values = Vec::with_capacity(args.len());
            for arg in args {
                match heap.literal(&Lit::String(arg)) {
                    Ok(val) => values.push(val),
                    Err(err) => {
                        heap.drop_values(values)?;
                        return Err(err);
                    }
                }
            }
            heap.construct("$list", values)
        }
    }
}

fn pure_time_millis(hooks: &mut dyn VmHooks) -> Value {
    if let Some(now_ns) = hooks.virtual_now_ns() {
        #[expect(clippy::cast_precision_loss, reason = "virtual ms fits f64")]
        let ms = (now_ns / 1_000_000) as f64;
        return Value::Float(ms);
    }
    match hooks.host_mode() {
        HostMode::Deterministic => Value::Float(MILLIS),
        HostMode::LiveOs => Value::Float(hooks.host_wall_time_millis().unwrap_or(MILLIS)),
    }
}

fn pure_time_nanos(heap: &mut Heap, hooks: &mut dyn VmHooks) -> Result<Value, Error> {
    if let Some(now_ns) = hooks.virtual_now_ns() {
        return heap.literal(&Lit::BigInt(now_ns.to_string()));
    }
    match hooks.host_mode() {
        HostMode::Deterministic => heap.literal(&Lit::BigInt(NANOS.to_string())),
        HostMode::LiveOs => {
            if let Some(nanos) = hooks.host_wall_time_nanos() {
                heap.literal(&Lit::BigInt(nanos.to_string()))
            } else {
                heap.literal(&Lit::BigInt(NANOS.to_string()))
            }
        }
    }
}

fn pure_monotonic_nanos(heap: &mut Heap, hooks: &mut dyn VmHooks) -> Result<Value, Error> {
    if let Some(now_ns) = hooks.virtual_now_ns() {
        return heap.literal(&Lit::BigInt(now_ns.to_string()));
    }
    match hooks.host_mode() {
        HostMode::Deterministic => heap.literal(&Lit::BigInt(MONOTONIC_NANOS.to_string())),
        HostMode::LiveOs => {
            if let Some(nanos) = hooks.host_monotonic_nanos() {
                heap.literal(&Lit::BigInt(nanos.to_string()))
            } else {
                heap.literal(&Lit::BigInt(MONOTONIC_NANOS.to_string()))
            }
        }
    }
}

fn pure_random_next(hooks: &mut dyn VmHooks) -> f64 {
    if let Some(draw) = hooks.next_seeded_random() {
        return draw;
    }
    match hooks.host_mode() {
        HostMode::Deterministic => DRAW,
        HostMode::LiveOs => {
            if let Some(draw) = hooks.host_random_next() {
                return draw;
            }
            if let Some(svc) = hooks.host_services() {
                let rng = svc.os_rng.get_or_insert_with(fallback_rng);
                rng.next_f64()
            } else {
                fallback_rng().next_f64()
            }
        }
    }
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "folding 64-bit counter down to 32-bit ISAAC seed"
)]
fn fallback_rng() -> IsaacRng {
    let n = FALLBACK_ENTROPY_COUNTER
        .fetch_add(1, Ordering::Relaxed)
        .wrapping_mul(0x9e37_79b9_7f4a_7c15);
    IsaacRng::from_seed(f64::from((n ^ (n >> 32)) as u32))
}
