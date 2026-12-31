//! Measurement entry points (`:time`, `:alloc`, `:profile`) on [`VmSession`].

use std::slice;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::ir::memory::{Name, Program};
use flick_core::repl::{PrintLimits, TypePrintContext};
use flick_core::types::Type;

use crate::engine::profile::{
    DEFAULT_SAMPLE_INTERVAL, EngineMetrics, ProfileData, execute_session_prepared_measured,
};
use crate::reference::{
    Error, ExecutionReport, ProgramOutcome, SessionHandlerKind, SessionRunSpec, Value,
    execute_session_step_ephemeral,
};

use super::format::extract_value;
use super::hotswap::prepare_verified_engine;
use super::program::SessionProgram;
use super::{EvalOutcome, PrintableEvalOutcome, VmSession};
use flick_vm_core::StorageBytes;

/// Exact Reference heap allocation, free, FBIP reuse, RC, peak-live, and leak counts
/// for one measured expression (`:alloc`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct AllocStats {
    pub allocations: usize,
    pub frees: usize,
    pub reuses: usize,
    pub reuse_fallbacks: usize,
    pub dups: usize,
    pub drops: usize,
    pub peak_live_objects: usize,
    pub leaked_objects: usize,
}

/// Result of one `:time` measurement run on [`VmSession`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TimeReport {
    pub outcome: PrintableEvalOutcome,
    pub metrics: Option<EngineMetrics>,
}

/// Result of one `:alloc` measurement run on Reference of [`VmSession`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AllocReport {
    pub outcome: PrintableEvalOutcome,
    pub stats: AllocStats,
    pub leak_check_error: Option<String>,
}

/// Result of one `:profile` sampling run on the Engine of [`VmSession`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProfileReport {
    pub outcome: PrintableEvalOutcome,
    pub profile: ProfileData,
}

/// Code bodies a session holds (`code_inventory`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct CodeInventory {
    /// Every function of the session program, retired ones included.
    pub functions: usize,
    /// Functions a hot swap or unload replaced that are kept until no live
    /// value reaches them.
    pub retired: usize,
}

impl VmSession {
    /// The most each part of the session's storage took.
    #[must_use]
    pub fn storage(&self) -> StorageBytes {
        self.heap.storage()
    }

    /// Counts the code bodies this session holds.
    #[must_use]
    pub fn code_inventory(&self) -> CodeInventory {
        CodeInventory {
            functions: self.program.program().functions.len(),
            retired: self.program.retired_codes.values().map(Vec::len).sum(),
        }
    }

    /// Runs `entry` ephemerally on the counted Reference heap and reports exact
    /// allocation, free, FBIP reuse, RC inc/dec, peak live, and leak counts.
    #[allow(clippy::too_many_arguments)]
    pub fn measure_alloc(
        &mut self,
        incoming: &Program,
        entry: &Name,
        value_type: Option<&Type>,
        type_ctx: &TypePrintContext,
        limits: &PrintLimits,
        root: Option<&Name>,
        await_task: bool,
        interrupt: Option<Arc<AtomicBool>>,
    ) -> AllocReport {
        if let Some(denied) = self.check_link(incoming, slice::from_ref(entry), root) {
            return AllocReport {
                outcome: PrintableEvalOutcome::Other(denied),
                stats: AllocStats::default(),
                leak_check_error: None,
            };
        }
        self.program.load(incoming);
        if await_task && let Some(err_outcome) = self.ensure_root_layer(root, interrupt.clone()) {
            self.rollback_module(&entry.module);
            return AllocReport {
                outcome: PrintableEvalOutcome::Other(err_outcome),
                stats: AllocStats::default(),
                leak_check_error: None,
            };
        }

        let before = self.heap.stats();
        let prev_peak = self.heap.begin_phrase_peak();
        let report = self.run_global_ephemeral(entry, await_task, await_task, interrupt);
        let outcome = self.finish_measured_report(report, value_type, type_ctx, limits);
        self.rollback_module(&entry.module);

        let phrase_peak = self.heap.end_phrase_peak(prev_peak);
        let after = self.heap.stats();
        let (actual_live, leak_check_error) = match self.heap.verify_live_count() {
            Ok(actual) => (actual, None),
            Err(err) => (after.live_objects, Some(err.to_string())),
        };
        let stats = AllocStats {
            allocations: after.allocations.saturating_sub(before.allocations),
            frees: after.frees.saturating_sub(before.frees),
            reuses: after.reuses.saturating_sub(before.reuses),
            reuse_fallbacks: after.reuse_fallbacks.saturating_sub(before.reuse_fallbacks),
            dups: after.dups.saturating_sub(before.dups),
            drops: after.drops.saturating_sub(before.drops),
            peak_live_objects: phrase_peak.saturating_sub(before.live_objects),
            leaked_objects: actual_live.saturating_sub(before.live_objects),
        };
        AllocReport {
            outcome,
            stats,
            leak_check_error,
        }
    }

    /// Runs `entry` ephemerally on the Engine with instruction/frame counters
    /// enabled (falling back cleanly to Reference without VM counters when
    /// session handlers or Reference-only operations are present).
    #[allow(clippy::too_many_arguments)]
    pub fn measure_time(
        &mut self,
        incoming: &Program,
        entry: &Name,
        value_type: Option<&Type>,
        type_ctx: &TypePrintContext,
        limits: &PrintLimits,
        root: Option<&Name>,
        await_task: bool,
        interrupt: Option<Arc<AtomicBool>>,
    ) -> TimeReport {
        if let Some(denied) = self.check_link(incoming, slice::from_ref(entry), root) {
            return TimeReport {
                outcome: PrintableEvalOutcome::Other(denied),
                metrics: None,
            };
        }
        self.program.load(incoming);
        if let Some(err_outcome) = self.ensure_root_layer(root, interrupt.clone()) {
            self.rollback_module(&entry.module);
            return TimeReport {
                outcome: PrintableEvalOutcome::Other(err_outcome),
                metrics: None,
            };
        }

        let (report, metrics) = if self.handlers.is_empty() {
            let extra_codes = self.all_pinned_codes();
            match prepare_verified_engine(
                self.program.program(),
                entry,
                None,
                &extra_codes,
                #[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
                self.linked_vm_plugins(),
            ) {
                Ok(image) => {
                    let provided_reps: Vec<Value> = self
                        .layers
                        .iter()
                        .map(|l| l.value.representation())
                        .collect();
                    let (report, metrics, _) = execute_session_prepared_measured(
                        &mut self.heap,
                        &image,
                        self.execution,
                        &mut self.persistent,
                        entry,
                        self.root_layer.as_ref(),
                        &provided_reps,
                        await_task,
                        self.fuel,
                        self.host_mode,
                        interrupt,
                        None,
                    );
                    (report, Some(metrics))
                }
                Err(_) => (
                    self.run_global_ephemeral(entry, await_task, true, interrupt),
                    None,
                ),
            }
        } else {
            (
                self.run_global_ephemeral(entry, await_task, true, interrupt),
                None,
            )
        };

        let outcome = self.finish_measured_report(report, value_type, type_ctx, limits);
        self.rollback_module(&entry.module);
        TimeReport { outcome, metrics }
    }

    /// Runs `entry` ephemerally on the Engine with deterministic fixed-interval
    /// frame stack sampling (`:profile`).
    #[allow(clippy::too_many_arguments)]
    pub fn measure_profile(
        &mut self,
        incoming: &Program,
        entry: &Name,
        value_type: Option<&Type>,
        type_ctx: &TypePrintContext,
        limits: &PrintLimits,
        root: Option<&Name>,
        await_task: bool,
        interval: Option<u64>,
        interrupt: Option<Arc<AtomicBool>>,
    ) -> ProfileReport {
        if let Some(denied) = self.check_link(incoming, slice::from_ref(entry), root) {
            return ProfileReport {
                outcome: PrintableEvalOutcome::Other(denied),
                profile: ProfileData::default(),
            };
        }
        self.program.load(incoming);
        if let Some(err_outcome) = self.ensure_root_layer(root, interrupt.clone()) {
            self.rollback_module(&entry.module);
            return ProfileReport {
                outcome: PrintableEvalOutcome::Other(err_outcome),
                profile: ProfileData::default(),
            };
        }
        let extra_codes = self.all_pinned_codes();
        let image = match prepare_verified_engine(
            self.program.program(),
            entry,
            None,
            &extra_codes,
            #[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
            self.linked_vm_plugins(),
        ) {
            Ok(image) => image,
            Err(err) => {
                self.rollback_module(&entry.module);
                return ProfileReport {
                    outcome: PrintableEvalOutcome::Other(EvalOutcome::Fault {
                        message: format!("`:profile` requires Engine bytecode: {err}"),
                        stdout: String::new(),
                    }),
                    profile: ProfileData::default(),
                };
            }
        };
        let provided_reps: Vec<Value> = self
            .layers
            .iter()
            .map(|l| l.value.representation())
            .collect();
        let step_interval = interval.unwrap_or(DEFAULT_SAMPLE_INTERVAL).max(1);
        let (report, _, profile) = execute_session_prepared_measured(
            &mut self.heap,
            &image,
            self.execution,
            &mut self.persistent,
            entry,
            self.root_layer.as_ref(),
            &provided_reps,
            await_task,
            self.fuel,
            self.host_mode,
            interrupt,
            Some(step_interval),
        );
        let outcome = self.finish_measured_report(report, value_type, type_ctx, limits);
        self.rollback_module(&entry.module);
        ProfileReport {
            outcome,
            profile: profile.unwrap_or_default(),
        }
    }

    fn run_global_ephemeral(
        &mut self,
        entry: &Name,
        await_task: bool,
        include_root_layer: bool,
        interrupt: Option<Arc<AtomicBool>>,
    ) -> ExecutionReport {
        let provided_reps: Vec<Value> = if include_root_layer {
            self.layers
                .iter()
                .map(|l| l.value.representation())
                .collect()
        } else {
            Vec::new()
        };
        let handler_reps: Vec<(Value, SessionHandlerKind)> = if include_root_layer {
            self.handlers
                .iter()
                .map(|h| (h.closure.representation(), h.kind.into()))
                .collect()
        } else {
            Vec::new()
        };
        let spec = SessionRunSpec {
            entry,
            await_task,
            root_layer: if include_root_layer {
                self.root_layer.as_ref()
            } else {
                None
            },
            provided_layers: &provided_reps,
            handlers: &handler_reps,
            fuel: self.fuel,
            host_mode: self.host_mode,
            program_args: &self.program_args,
            external_interrupt: interrupt,
            synthetic_codes: SessionProgram::synthetic_codes(),
            sandbox: &self.sandbox,
        };
        let prev_mod = self.heap.set_allocation_module(Some(&entry.module));
        let report = execute_session_step_ephemeral(
            &mut self.heap,
            self.program.program(),
            self.execution,
            &mut self.persistent,
            &spec,
            self.host_callbacks.as_deref_mut(),
        );
        self.heap.restore_allocation_module(prev_mod);
        report
    }

    fn finish_measured_report(
        &mut self,
        report: ExecutionReport,
        value_type: Option<&Type>,
        type_ctx: &TypePrintContext,
        limits: &PrintLimits,
    ) -> PrintableEvalOutcome {
        let stdout = report.stdout;
        let value = match report.outcome {
            ProgramOutcome::Returned(val) => val,
            other => {
                return PrintableEvalOutcome::Other(self.classify_non_value_outcome(other, stdout));
            }
        };
        let view = extract_value(&self.heap, &value, value_type, type_ctx, limits);
        let drop_res = self.heap.drop_value(value);
        match (view, drop_res) {
            (Ok(view), Ok(())) => PrintableEvalOutcome::Value {
                value: view,
                stdout,
            },
            (Err(err), _) | (_, Err(err)) => PrintableEvalOutcome::Other(EvalOutcome::Fault {
                message: err.to_string(),
                stdout,
            }),
        }
    }

    /// Returns the per-drop work budget configured on the session heap (`None` = eager).
    #[must_use]
    pub const fn drop_budget(&self) -> Option<usize> {
        self.heap.drop_budget()
    }

    /// Configures a bounded per-drop work budget on the session heap.
    pub const fn set_drop_budget(&mut self, budget: Option<usize>) {
        self.heap.set_drop_budget(budget);
    }

    /// Returns the number of queued deferred drop items waiting to be drained.
    #[must_use]
    pub const fn pending_drop_count(&self) -> usize {
        self.heap.pending_drop_count()
    }

    /// Drains up to `budget` queued deferred drop items on the session heap.
    ///
    /// # Errors
    /// Returns [`Error`] if a deferred heap release encounters an invalid token.
    pub fn drain_drops(&mut self, budget: usize) -> Result<usize, Error> {
        self.heap.drain_drops(budget)
    }
}
