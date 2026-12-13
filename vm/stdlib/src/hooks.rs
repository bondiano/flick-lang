//! Caller-supplied fuel, allocation, and host environment hooks for the
//! tier-neutral stdlib interface.

use flick_vm_core::sandbox::{CapabilitySet, WallDeadline};
use flick_vm_core::{Accounting, Error, FuelCounter};
pub use flick_vm_core::{CountingHooks, Fuel, Unmetered, charge, with_alloc_accounting};

use crate::host::{HostMode, HostServices};
use crate::host_callbacks::{ConsoleSink, HostCallbacks, HostFetchRequest, HostFetchResponse};
use crate::primitives::IsaacRng;

/// Host environment and I/O hook supplied by the calling VM tier.
pub trait HostEnv {
    /// Selects deterministic vs live OS environment behavior.
    fn host_mode(&self) -> HostMode {
        HostMode::Deterministic
    }

    /// Appends text to the execution's standard output stream.
    fn write_stdout(&mut self, text: &str);

    /// Appends text to the execution's standard error stream.
    /// Defaults to a no-op for deterministic model runs.
    fn write_stderr(&mut self, _text: &str) {}

    /// Program CLI arguments forwarded after `--`.
    fn program_args(&self) -> &[String] {
        &[]
    }

    /// Mutable access to live OS host service resources (files, temp paths,
    /// child processes, monotonic start, OS PRNG).
    fn host_services(&mut self) -> Option<&mut HostServices> {
        None
    }

    /// Optional virtual wall/monotonic clock time in nanoseconds (`Clock`/`TestClock`).
    /// Returning `None` falls back to [`HostMode`]'s fixed deterministic clock
    /// (or real OS time in [`HostMode::LiveOs`]).
    fn virtual_now_ns(&self) -> Option<u64> {
        None
    }

    /// Optional next draw in `[0, 1)` from an active seeded RNG (`Random.with_seed`).
    /// Returning `None` falls back to [`super::DRAW`] (or live OS randomness in
    /// [`HostMode::LiveOs`]).
    fn next_seeded_random(&mut self) -> Option<f64> {
        None
    }

    /// Capability set enforced dynamically on host primitives and services.
    /// Defaults to [`CapabilitySet::all`] for backward compatibility.
    fn capabilities(&self) -> CapabilitySet {
        CapabilitySet::all()
    }

    /// The wall-clock deadline of the sandboxed execution, which a host
    /// operation that blocks, such as a SQLite statement, stops at.
    fn wall_deadline(&self) -> Option<&WallDeadline> {
        None
    }

    /// Optional embedder-provided wall-clock milliseconds (`HostMode::LiveOs`).
    fn host_wall_time_millis(&mut self) -> Option<f64> {
        None
    }

    /// Optional embedder-provided wall-clock nanoseconds (`HostMode::LiveOs`).
    fn host_wall_time_nanos(&mut self) -> Option<u128> {
        None
    }

    /// Optional embedder-provided monotonic nanoseconds (`HostMode::LiveOs`).
    fn host_monotonic_nanos(&mut self) -> Option<u128> {
        None
    }

    /// Optional embedder-provided random draw in `[0, 1)` (`HostMode::LiveOs`).
    fn host_random_next(&mut self) -> Option<f64> {
        None
    }

    /// Optional embedder-provided environment variable lookup (`HostMode::LiveOs`).
    fn host_env_var(&mut self, _key: &str) -> Option<String> {
        None
    }

    /// Optional embedder-provided environment variable listing (`HostMode::LiveOs`).
    fn host_env_vars(&mut self) -> Option<Vec<(String, String)>> {
        None
    }

    /// Optional embedder-provided HTTP fetch when `Capability::Net` is granted.
    fn host_fetch(&mut self, _req: &HostFetchRequest) -> Option<Result<HostFetchResponse, String>> {
        None
    }
}

/// Combined accounting and host environment hook required by host/IO intrinsics.
pub trait VmHooks: Accounting + HostEnv {}

impl<T: Accounting + HostEnv + ?Sized> VmHooks for T {}

/// Default [`VmHooks`] implementation bundling a fuel counter, [`HostMode`],
/// stdout/stderr buffers, CLI program arguments, optional virtual clock,
/// optional seeded RNG, and optional live [`HostServices`].
pub struct HostContext<'a> {
    fuel: &'a mut u64,
    host_mode: HostMode,
    stdout: &'a mut String,
    stderr: Option<&'a mut String>,
    program_args: &'a [String],
    virtual_now_ns: Option<u64>,
    seeded_rng: Option<&'a mut IsaacRng>,
    host_services: Option<&'a mut HostServices>,
    host_callbacks: Option<&'a mut (dyn HostCallbacks + 'static)>,
    console_sink: Option<&'a mut (dyn ConsoleSink + 'static)>,
    capabilities: CapabilitySet,
    wall_deadline: Option<&'a WallDeadline>,
}

impl<'a> HostContext<'a> {
    pub fn new(fuel: &'a mut u64, host_mode: HostMode, stdout: &'a mut String) -> Self {
        Self {
            fuel,
            host_mode,
            stdout,
            stderr: None,
            program_args: &[],
            virtual_now_ns: None,
            seeded_rng: None,
            host_services: None,
            host_callbacks: None,
            console_sink: None,
            capabilities: CapabilitySet::all(),
            wall_deadline: None,
        }
    }

    #[must_use]
    pub fn with_host_callbacks(mut self, callbacks: &'a mut (dyn HostCallbacks + 'static)) -> Self {
        self.host_callbacks = Some(callbacks);
        self
    }

    #[must_use]
    pub fn with_console_sink(mut self, sink: &'a mut (dyn ConsoleSink + 'static)) -> Self {
        self.console_sink = Some(sink);
        self
    }

    #[must_use]
    pub fn with_capabilities(mut self, capabilities: CapabilitySet) -> Self {
        self.capabilities = capabilities;
        self
    }

    #[must_use]
    pub fn with_wall_deadline(mut self, deadline: Option<&'a WallDeadline>) -> Self {
        self.wall_deadline = deadline;
        self
    }

    #[must_use]
    pub fn with_stderr(mut self, stderr: &'a mut String) -> Self {
        self.stderr = Some(stderr);
        self
    }

    #[must_use]
    pub fn with_program_args(mut self, args: &'a [String]) -> Self {
        self.program_args = args;
        self
    }

    #[must_use]
    pub fn with_host_services(mut self, services: &'a mut HostServices) -> Self {
        self.host_services = Some(services);
        self
    }

    #[must_use]
    pub fn with_virtual_now_ns(mut self, now_ns: u64) -> Self {
        self.virtual_now_ns = Some(now_ns);
        self
    }

    #[must_use]
    pub fn with_seeded_rng(mut self, rng: &'a mut IsaacRng) -> Self {
        self.seeded_rng = Some(rng);
        self
    }
}

impl Accounting for HostContext<'_> {
    fn charge_fuel(&mut self, work: usize) -> Result<(), Error> {
        FuelCounter(self.fuel).charge_fuel(work)
    }
}

impl HostEnv for HostContext<'_> {
    fn host_mode(&self) -> HostMode {
        self.host_mode
    }

    fn write_stdout(&mut self, text: &str) {
        if let Some(sink) = self.console_sink.as_deref_mut() {
            sink.write_stdout(text);
        } else {
            self.stdout.push_str(text);
        }
        if let Some(cb) = self.host_callbacks.as_deref_mut() {
            cb.write_stdout(text);
        }
    }

    fn write_stderr(&mut self, text: &str) {
        if let Some(sink) = self.console_sink.as_deref_mut() {
            sink.write_stderr(text);
        } else if let Some(stderr) = self.stderr.as_deref_mut() {
            stderr.push_str(text);
        }
        if let Some(cb) = self.host_callbacks.as_deref_mut() {
            cb.write_stderr(text);
        }
    }

    fn program_args(&self) -> &[String] {
        self.program_args
    }

    fn host_services(&mut self) -> Option<&mut HostServices> {
        self.host_services.as_deref_mut()
    }

    fn virtual_now_ns(&self) -> Option<u64> {
        self.virtual_now_ns
    }

    fn next_seeded_random(&mut self) -> Option<f64> {
        self.seeded_rng.as_deref_mut().map(IsaacRng::next_f64)
    }

    fn capabilities(&self) -> CapabilitySet {
        self.capabilities
    }

    fn wall_deadline(&self) -> Option<&WallDeadline> {
        self.wall_deadline
    }

    fn host_wall_time_millis(&mut self) -> Option<f64> {
        self.host_callbacks
            .as_deref_mut()
            .and_then(HostCallbacks::current_time_millis)
    }

    fn host_wall_time_nanos(&mut self) -> Option<u128> {
        self.host_callbacks
            .as_deref_mut()
            .and_then(HostCallbacks::current_time_nanos)
    }

    fn host_monotonic_nanos(&mut self) -> Option<u128> {
        self.host_callbacks
            .as_deref_mut()
            .and_then(HostCallbacks::monotonic_time_nanos)
    }

    fn host_random_next(&mut self) -> Option<f64> {
        self.host_callbacks
            .as_deref_mut()
            .and_then(HostCallbacks::random_next)
    }

    fn host_env_var(&mut self, key: &str) -> Option<String> {
        self.host_callbacks
            .as_deref_mut()
            .and_then(|cb| cb.env_var(key))
    }

    fn host_env_vars(&mut self) -> Option<Vec<(String, String)>> {
        self.host_callbacks
            .as_deref_mut()
            .and_then(HostCallbacks::env_vars)
    }

    fn host_fetch(&mut self, req: &HostFetchRequest) -> Option<Result<HostFetchResponse, String>> {
        self.host_callbacks.as_deref_mut().map(|cb| cb.fetch(req))
    }
}
