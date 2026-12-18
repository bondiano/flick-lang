//! Shared REPL VM host wrapping [`VmSession`] for both the terminal CLI and
//! the `wasm32` browser runtime.
//!
//! Owns persistent host configuration (`host_mode`, `sandbox`, `program_args`,
//! `tier`, `force_region_guard_fail`) so [`ReplHost::reset`] and atomic
//! [`ReplHost::load_repl_image`] swaps preserve every configured limit and
//! execution setting, alongside unified cooperative phrase stepping,
//! debugger stop/frame/breakpoint management, `.fvm` image save/load,
//! ephemeral measurement, and live hot-swap/migration helpers.

mod debug;
mod eval;
mod image;
mod measure;
mod redef;
#[cfg(test)]
mod tests;

use std::collections::BTreeSet;
use std::sync::Arc;

use crate::image::{ImageError, UnloadReport};
use crate::reference::{Error, HostMode};
use crate::sandbox::{Capability, SandboxConfig, WallClock};
use crate::session::{ExecutionTier, VmSession};
use crate::stdlib::{HostCallbacks, HostFetchRequest, HostFetchResponse};

pub use debug::{
    DebugCommandReply, DebugSourceInfo, DebugSourceInput, FrameEvalRequest, ReplHostDebugger,
    StopReport, resolve_qualified_break_target,
};
pub use eval::{
    ActivePhrase, DEFAULT_DEBUG_SLICE, ExpressionRequest, LetBangRequest, ReplHostStep,
    StartDeclarations, StartExpression, StartLetBang,
};
pub use image::{LoadedImageInfo, LoadedReplImage, SaveSummary, SavedReplImage};
pub use measure::MeasureRequest;
pub use redef::remap_program_globals;

/// Persistent VM host configuration preserved across [`ReplHost::reset`] and
/// atomic [`ReplHost::load_repl_image`] swaps.
#[derive(Debug, Clone)]
pub struct ReplHostConfig {
    /// Host service backend (`LiveOs` or `Deterministic`).
    pub host_mode: HostMode,
    /// Active capability allowlist and resource limits.
    pub sandbox: SandboxConfig,
    /// Arguments exposed through `Host.Arguments.args`.
    pub program_args: Vec<String>,
    /// Execution tier (`Reference`, `Engine`, or `EngineNative`).
    pub tier: ExecutionTier,
    /// Test hook forcing Wasm guard bailouts in native pure regions.
    pub force_region_guard_fail: bool,
}

impl Default for ReplHostConfig {
    fn default() -> Self {
        Self {
            host_mode: HostMode::LiveOs,
            sandbox: SandboxConfig::unrestricted(),
            program_args: Vec::new(),
            tier: ExecutionTier::Reference,
            force_region_guard_fail: false,
        }
    }
}

/// Shared REPL VM host managing one persistent [`VmSession`], its preserved
/// [`ReplHostConfig`], cooperative phrase state, debugger state, and image
/// snapshot summary.
pub struct ReplHost {
    session: VmSession,
    config: ReplHostConfig,
    active: Option<ActivePhrase>,
    debugger: ReplHostDebugger,
    last_save: SaveSummary,
}

impl Default for ReplHost {
    fn default() -> Self {
        Self::new()
    }
}

impl ReplHost {
    /// Creates a REPL VM host with default unrestricted configuration.
    pub fn new() -> Self {
        Self::with_config(ReplHostConfig::default())
    }

    /// Creates a REPL VM host configured from `config`.
    pub fn with_config(config: ReplHostConfig) -> Self {
        let session = build_session(&config);
        Self {
            session,
            config,
            active: None,
            debugger: ReplHostDebugger::default(),
            last_save: SaveSummary::default(),
        }
    }

    /// Returns the preserved host configuration.
    #[must_use]
    pub const fn config(&self) -> &ReplHostConfig {
        &self.config
    }

    /// Replaces the host configuration and applies it immediately to the live
    /// [`VmSession`].
    pub fn set_config(&mut self, config: ReplHostConfig) {
        self.session.host_mode = config.host_mode;
        self.session.set_sandbox(config.sandbox.clone());
        self.session.set_program_args(config.program_args.clone());
        self.session.set_tier(config.tier);
        self.session
            .set_force_region_guard_fail(config.force_region_guard_fail);
        self.config = config;
    }

    /// Sets the execution tier on both the preserved config and live session.
    pub fn set_tier(&mut self, tier: ExecutionTier) {
        self.config.tier = tier;
        self.session.set_tier(tier);
    }

    /// Returns the configured execution tier.
    #[must_use]
    pub const fn tier(&self) -> ExecutionTier {
        self.config.tier
    }

    /// Switches between [`ExecutionTier::EngineNative`] and [`ExecutionTier::Engine`].
    pub fn set_native_enabled(&mut self, enabled: bool) {
        self.set_tier(if enabled {
            ExecutionTier::EngineNative
        } else {
            ExecutionTier::Engine
        });
    }

    /// Returns `true` when the configured tier is [`ExecutionTier::EngineNative`].
    #[must_use]
    pub fn native_enabled(&self) -> bool {
        self.config.tier == ExecutionTier::EngineNative
    }

    /// Enables or disables forced Wasm guard bailouts in native pure regions.
    pub fn set_force_region_guard_fail(&mut self, enabled: bool) {
        self.config.force_region_guard_fail = enabled;
        self.session.set_force_region_guard_fail(enabled);
    }

    /// Grants `capability` on both the preserved sandbox config and live session.
    pub fn grant_capability(&mut self, capability: Capability) {
        self.config.sandbox.capabilities.grant(capability);
        self.session
            .set_capabilities(self.config.sandbox.capabilities);
    }

    /// Revokes `capability` on both the preserved sandbox config and live session.
    pub fn revoke_capability(&mut self, capability: Capability) {
        self.config.sandbox.capabilities.revoke(capability);
        self.session
            .set_capabilities(self.config.sandbox.capabilities);
    }

    /// Returns `true` when `capability` is currently granted.
    #[must_use]
    pub const fn has_capability(&self, capability: Capability) -> bool {
        self.config.sandbox.capabilities.contains(capability)
    }

    /// Replaces the sandbox wall-clock implementation (for browser clocks or tests).
    pub fn set_wall_clock(&mut self, clock: Arc<dyn WallClock>) {
        self.config.sandbox.limits = self.config.sandbox.limits.clone().with_clock(clock);
        self.session.set_sandbox(self.config.sandbox.clone());
    }

    /// Installs or clears embedder-supplied [`HostCallbacks`].
    pub fn set_host_callbacks(&mut self, callbacks: Option<Box<dyn HostCallbacks>>) {
        self.session.set_host_callbacks(callbacks);
    }

    /// Executes a host-provided HTTP fetch through installed callbacks after
    /// enforcing [`Capability::Net`].
    pub fn host_fetch(&mut self, request: &HostFetchRequest) -> Result<HostFetchResponse, Error> {
        self.session.host_fetch(request)
    }

    /// Resets the VM session to a fresh empty heap while preserving [`Self::config`].
    ///
    /// Callers with non-cloneable host callbacks (such as browser `JsValue`
    /// bridges) should re-install them with [`Self::set_host_callbacks`] after
    /// calling `reset`.
    pub fn reset(&mut self) {
        self.active = None;
        self.debugger = ReplHostDebugger::default();
        let _ = self.session.shutdown();
        self.session = self.fresh_session();
    }

    /// Unloads `module` from the live session.
    pub fn unload_module(&mut self, module: &str) -> Result<UnloadReport, ImageError> {
        self.session.unload_module(module)
    }

    /// Returns the names of all modules currently loaded in the session.
    #[must_use]
    pub fn loaded_modules(&self) -> BTreeSet<String> {
        self.session.loaded_modules()
    }

    /// Returns live accounted heap bytes in this session.
    #[must_use]
    pub const fn heap_live_bytes(&self) -> usize {
        self.session.heap_live_bytes()
    }

    /// Lists effect names currently handled by installed `:handle` wrappers.
    #[must_use]
    pub fn handled_effects(&self) -> Vec<String> {
        self.session.handled_effects()
    }

    /// Lists service names currently provided by installed `:provide` layers.
    #[must_use]
    pub fn provided_services(&self) -> Vec<String> {
        self.session.provided_services()
    }

    /// Borrows the underlying [`VmSession`] for target-specific inspection
    /// (such as region stats or CLI background jobs).
    #[must_use]
    pub const fn session(&self) -> &VmSession {
        &self.session
    }

    /// Mutably borrows the underlying [`VmSession`] for target-specific
    /// operations (such as CLI background jobs or TUI bytecode stepping).
    pub const fn session_mut(&mut self) -> &mut VmSession {
        &mut self.session
    }

    /// Releases all persistent roots and checks zero leaked heap slots.
    pub fn shutdown(&mut self) -> Result<(), String> {
        self.active = None;
        self.debugger.clear_phrase();
        self.session.shutdown()
    }

    pub(super) fn fresh_session(&self) -> VmSession {
        let mut session = build_session(&self.config);
        session.set_runtime(self.session.runtime());
        session
    }
}

fn build_session(config: &ReplHostConfig) -> VmSession {
    let mut session = VmSession::with_sandbox(config.host_mode, config.sandbox.clone());
    session.set_program_args(config.program_args.clone());
    session.set_tier(config.tier);
    session.set_force_region_guard_fail(config.force_region_guard_fail);
    session
}
