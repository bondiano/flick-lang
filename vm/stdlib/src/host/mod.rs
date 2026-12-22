//! Tier-neutral host modes, deterministic/callback host fallback primitives,
//! and the pluggable [`NativeHostOps`] / [`NativeHostState`] seam implemented
//! by `flick-vm-host`.

pub mod error_format;
pub mod sqlite_error;

use std::any::Any;
use std::fmt;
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
        Self {
            ops: None,
            state: None,
            #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
            monotonic_start: Instant::now(),
            os_rng: None,
        }
    }

    /// Creates a [`HostServices`] backed by a native OS host implementation.
    #[must_use]
    pub fn with_ops(ops: &'static dyn NativeHostOps) -> Self {
        Self {
            ops: Some(ops),
            state: Some(ops.new_state()),
            #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
            monotonic_start: Instant::now(),
            os_rng: None,
        }
    }

    #[must_use]
    pub const fn ops(&self) -> Option<&'static dyn NativeHostOps> {
        self.ops
    }

    /// Downcasts the active native state, lazily initializing it with `ops` if absent.
    pub fn state_mut_or_init<T: NativeHostState + 'static>(
        &mut self,
        ops: &'static dyn NativeHostOps,
    ) -> &mut T {
        self.ops.get_or_insert(ops);
        self.state
            .get_or_insert_with(|| ops.new_state())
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
            self.state = Some(ops.new_state());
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

/// Shared wire representation of a typed GPU, window or input failure.
pub fn graphics_error(heap: &mut Heap, reason: &str, message: &str) -> Result<Value, Error> {
    let reason = heap.construct(&format!("Vm.Graphics.Core.Reason.{reason}"), vec![])?;
    let message = match heap.literal(&Lit::String(message.to_owned())) {
        Ok(value) => value,
        Err(error) => {
            heap.drop_value(reason)?;
            return Err(error);
        }
    };
    let failure =
        heap.allocate_record(vec![("message".into(), message), ("reason".into(), reason)]);
    let error = heap.construct(
        "Vm.Graphics.Core.GraphicsError.GraphicsError",
        vec![failure],
    )?;
    heap.construct("Prelude.Result.Err", vec![error])
}

/// Pure fallback for [`HostServiceIntrinsic`] when native host services are absent.
pub fn run_service_pure(heap: &mut Heap, op: HostServiceIntrinsic) -> Result<Value, Error> {
    use HostServiceIntrinsic as H;
    match op {
        H::GraphicsClose
        | H::GraphicsBufferDestroy
        | H::GraphicsTextureDestroy
        | H::GraphicsTextureViewDestroy
        | H::GraphicsSamplerDestroy
        | H::GraphicsReadbackCancel
        | H::GraphicsShaderModuleDestroy
        | H::GraphicsBindGroupLayoutDestroy
        | H::GraphicsPipelineLayoutDestroy
        | H::GraphicsBindGroupDestroy
        | H::GraphicsRenderPipelineDestroy
        | H::WindowClose
        | H::WindowAbandon => return Ok(Value::Unit),
        H::GraphicsOpen
        | H::GraphicsReady
        | H::GraphicsInfo
        | H::GraphicsQueue
        | H::GraphicsBufferCreate
        | H::GraphicsBufferWrite
        | H::GraphicsBufferCopy
        | H::GraphicsBufferRead
        | H::GraphicsTextureCreate
        | H::GraphicsTextureWrite
        | H::GraphicsTextureRead
        | H::GraphicsBufferToTexture
        | H::GraphicsTextureToBuffer
        | H::GraphicsTextureViewCreate
        | H::GraphicsSamplerCreate
        | H::GraphicsReadbackPoll
        | H::GraphicsShaderModuleCreate
        | H::GraphicsBindGroupLayoutCreate
        | H::GraphicsPipelineLayoutCreate
        | H::GraphicsBindGroupCreate
        | H::GraphicsRenderPipelineCreate
        | H::GraphicsQueueSubmit
        | H::GraphicsSubmissionPoll
        | H::GraphicsQueueLastSubmission => {
            return graphics_error(heap, "Unavailable", "this host has no graphics service");
        }
        H::GraphicsClear
        | H::WindowOpen
        | H::WindowReady
        | H::WindowSurfaceFormat
        | H::WindowAcquire
        | H::WindowFinish
        | H::InputPoll => {
            return graphics_error(heap, "Unavailable", "this host has no window service");
        }
        _ => {}
    }
    if matches!(
        op,
        HostServiceIntrinsic::SqliteOpen
            | HostServiceIntrinsic::SqliteClose
            | HostServiceIntrinsic::SqliteQuery
            | HostServiceIntrinsic::SqliteExecute
    ) {
        return if op == HostServiceIntrinsic::SqliteOpen {
            sqlite_error::unavailable(heap, sqlite_error::NOT_BUILT)
        } else {
            Err(Error::UnsupportedOperation(
                "SQLite requires building flick-vm with the `sqlite` feature",
            ))
        };
    }
    Err(Error::UnsupportedOperation(
        "host filesystem and process services require native-host",
    ))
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
