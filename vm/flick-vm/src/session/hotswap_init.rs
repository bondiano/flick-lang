//! Staged hot-swap validation, bytecode verification, initializer execution,
//! and atomic rollback on [`super::VmSession`].

use std::collections::BTreeSet;
use std::slice;
use std::sync::Arc;

use flick_core::iface::Interface;
use flick_core::ir::memory::{CodeId, Name, Program};
use flick_core::types::hot_swap::check_scheme_subsumes;

use crate::engine::native::Prepared as NativePrepared;
#[cfg(not(all(feature = "vm-plugins", not(target_arch = "wasm32"))))]
use crate::engine::native::compile_prepared;
use crate::engine::opcode::{PrepareError, Prepared};
use crate::engine::session as engine_session;
#[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
use crate::plugins::{self, Linked};
use crate::reference::{
    ProgramOutcome, SessionRunSpec, Value, execute_session_step, release_staged_cells_and_lazies,
};
use crate::sandbox::{SandboxError, check_program_capabilities, verify_bytecode};

use super::hotswap_types::{ExecutionTier, HotSwapError, SwapDefinitionsRequest};
use super::program::SessionProgram;
use super::program_swap::StagedProgramSwap;
use super::{EvalOutcome, VmSession};

/// Rollback/commit handle for eagerly initialized staged swap and added globals.
pub(super) struct StagedSwapInit {
    /// `(name, previous_initializer_code, previous_cached_value)` for swapped targets.
    pub(super) stashed_targets: Vec<(Name, CodeId, Option<Value>)>,
    pub(super) prev_cells: usize,
    pub(super) prev_lazies: usize,
    pub(super) created_root_layer: bool,
}

impl VmSession {
    pub(crate) fn describe_failed_outcome(&mut self, outcome: ProgramOutcome) -> String {
        let eval = self.classify_non_value_outcome(outcome, String::new());
        describe_eval_outcome(eval)
    }

    pub(super) fn validate_swap_ir_request(
        &self,
        req: &SwapDefinitionsRequest,
        target_names: &[Name],
        added_names: &[Name],
    ) -> Result<(), HotSwapError> {
        let mut check_roots = Vec::with_capacity(target_names.len() + added_names.len());
        check_roots.extend(target_names.iter().cloned());
        check_roots.extend(added_names.iter().cloned());
        if let Err(err) =
            check_program_capabilities(&req.incoming, Some(&check_roots), self.sandbox.capabilities)
        {
            return Err(match err {
                SandboxError::CapabilityDenied {
                    capability,
                    binding,
                    span,
                } => HotSwapError::CapabilityDenied {
                    capability,
                    binding,
                    span,
                },
                other => HotSwapError::InvalidIr(other.to_string()),
            });
        }
        let mut seen = BTreeSet::new();
        for target in &req.targets {
            if !seen.insert(&target.name) {
                return Err(HotSwapError::InvalidIr(format!(
                    "duplicate swap target `{}.{}`",
                    target.name.module, target.name.name
                )));
            }
            if !self.program.has_global(&target.name) {
                return Err(HotSwapError::UnknownBinding(target.name.clone()));
            }
            if !req.incoming.globals.iter().any(|g| g.name == target.name) {
                return Err(HotSwapError::UnknownBinding(target.name.clone()));
            }
        }
        for added in &req.added_bindings {
            if !seen.insert(&added.name) {
                return Err(HotSwapError::InvalidIr(format!(
                    "duplicate added binding `{}.{}`",
                    added.name.module, added.name.name
                )));
            }
            if self.program.has_global(&added.name) {
                return Err(HotSwapError::InvalidIr(format!(
                    "added binding `{}.{}` already exists in session",
                    added.name.module, added.name.name
                )));
            }
            if !req.incoming.globals.iter().any(|g| g.name == added.name) {
                return Err(HotSwapError::UnknownBinding(added.name.clone()));
            }
        }
        Ok(())
    }

    pub(super) fn validate_swap_request(
        &self,
        req: &SwapDefinitionsRequest,
        target_names: &[Name],
        added_names: &[Name],
        interfaces: &[Interface],
        built: &[Interface],
    ) -> Result<(), HotSwapError> {
        self.validate_swap_ir_request(req, target_names, added_names)?;
        for target in &req.targets {
            if let Some(new_scheme) = &target.new_scheme
                && let Some(old_scheme) = self.binding_scheme(&target.name)
                && let Err(compatibility) =
                    check_scheme_subsumes(new_scheme, old_scheme, interfaces, built)
            {
                let dependents = self
                    .program
                    .reverse_binding_dependents(slice::from_ref(&target.name));
                return Err(HotSwapError::Incompatible {
                    target: target.name.clone(),
                    compatibility: Box::new(compatibility),
                    dependents,
                });
            }
        }
        Ok(())
    }

    pub(super) fn verify_staged_swap_bytecode(
        &self,
        staged: &StagedProgramSwap,
        added_names: &[Name],
        root: Option<&Name>,
    ) -> Result<bool, HotSwapError> {
        // Check the remapped replacement initializers against the live
        // dependencies before migrations, eager initialization or commit.
        let mut roots = staged.temp_globals.clone();
        roots.extend_from_slice(added_names);
        self.check_services(self.program.program(), &roots, root)
            .map_err(HotSwapError::Vm)?;
        let extra_codes = self.all_pinned_codes();
        let mut all_verified = true;
        for entry_name in staged.temp_globals.iter().chain(added_names.iter()) {
            #[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
            let prep_res = if let Some(linked) = self.linked_vm_plugins() {
                engine_session::prepare_session_for_plugins(
                    self.program.program(),
                    entry_name,
                    None,
                    &extra_codes,
                )
                .and_then(|raw| plugins::apply_passes(raw, linked).map_err(PrepareError::Plugin))
            } else {
                engine_session::prepare_session(
                    self.program.program(),
                    entry_name,
                    None,
                    &extra_codes,
                )
            };
            #[cfg(not(all(feature = "vm-plugins", not(target_arch = "wasm32"))))]
            let prep_res = engine_session::prepare_session(
                self.program.program(),
                entry_name,
                None,
                &extra_codes,
            );
            match prep_res {
                Ok(prepared) => {
                    verify_bytecode(&prepared).map_err(HotSwapError::BytecodeVerification)?;
                }
                Err(PrepareError::Unsupported { .. }) if self.tier == ExecutionTier::Reference => {
                    all_verified = false;
                }
                Err(err) => {
                    return Err(HotSwapError::InvalidIr(err.to_string()));
                }
            }
        }
        Ok(all_verified)
    }

    /// Eagerly initializes every swapped target and newly added binding under
    /// temporary staged initializers. On any failure, restores every prior
    /// initializer, cached global, cell, lazy, root layer, and staged code with
    /// zero heap leaks.
    pub(super) fn initialize_staged_swaps(
        &mut self,
        staged: &StagedProgramSwap,
        targets: &[Name],
        added: &[Name],
        root_layer: Option<&Name>,
    ) -> Result<StagedSwapInit, HotSwapError> {
        let _pins = self.heap.pin_refs(&self.persistent.cells);
        let prev_cells = self.persistent.cells.len();
        let prev_lazies = self.persistent.lazies.len();
        let had_root_layer = self.root_layer.is_some();

        let saved_inits = self.program.apply_staged_initializers(staged);
        let stashed_targets: Vec<(Name, CodeId, Option<Value>)> = saved_inits
            .into_iter()
            .map(|(name, old_init)| {
                let old_val = self.persistent.globals.remove(&name);
                (name, old_init, old_val)
            })
            .collect();
        let mut init = StagedSwapInit {
            stashed_targets,
            prev_cells,
            prev_lazies,
            created_root_layer: false,
        };

        if let Some(root_name) = root_layer
            && !had_root_layer
        {
            if let Some(err_outcome) = self.ensure_root_layer(Some(root_name), None) {
                let reason = describe_eval_outcome(err_outcome);
                self.rollback_staged_swap_init(staged, init);
                return Err(HotSwapError::InitializationFailed {
                    target: root_name.clone(),
                    reason,
                });
            }
            if self.root_layer.is_some() {
                init.created_root_layer = true;
            }
        }

        for name in targets.iter().chain(added.iter()) {
            let spec = SessionRunSpec {
                entry: name,
                await_task: false,
                root_layer: self.root_layer.as_ref(),
                provided_layers: &[],
                handlers: &[],
                fuel: self.fuel,
                host_mode: self.host_mode,
                program_args: &self.program_args,
                external_interrupt: None,
                synthetic_codes: SessionProgram::synthetic_codes(),
                sandbox: &self.sandbox,
            };
            let prev_mod = self.heap.set_allocation_module(Some(&name.module));
            let report = execute_session_step(
                &mut self.heap,
                self.program.program(),
                self.execution,
                &mut self.persistent,
                &spec,
                self.host_callbacks.as_deref_mut(),
            );
            self.heap.restore_allocation_module(prev_mod);
            match report.outcome {
                ProgramOutcome::Returned(val) => {
                    if let Err(err) = self.heap.drop_value(val) {
                        self.rollback_staged_swap_init(staged, init);
                        return Err(HotSwapError::Vm(err.to_string()));
                    }
                }
                other => {
                    let reason = self.describe_failed_outcome(other);
                    self.rollback_staged_swap_init(staged, init);
                    return Err(HotSwapError::InitializationFailed {
                        target: name.clone(),
                        reason,
                    });
                }
            }
        }
        Ok(init)
    }

    pub(super) fn rollback_staged_swap_init(
        &mut self,
        staged: &StagedProgramSwap,
        init: StagedSwapInit,
    ) {
        let saved_inits: Vec<(Name, CodeId)> = init
            .stashed_targets
            .iter()
            .map(|(name, code, _)| (name.clone(), *code))
            .collect();
        self.program.restore_staged_initializers(&saved_inits);

        let mut to_drop = Vec::new();
        for (name, _, old_val) in init.stashed_targets {
            if let Some(new_val) = self.persistent.globals.remove(&name) {
                to_drop.push(new_val);
            }
            if let Some(old_val) = old_val {
                self.persistent.globals.insert(name, old_val);
            }
        }
        for gname in &staged.added_globals {
            if let Some(val) = self.persistent.globals.remove(gname) {
                to_drop.push(val);
            }
        }
        if init.created_root_layer {
            if let Some(layer) = self.root_layer.take() {
                to_drop.push(layer);
            }
            self.root_layer_name = None;
        }
        release_staged_cells_and_lazies(
            &mut self.heap,
            &mut self.persistent,
            init.prev_cells,
            init.prev_lazies,
            &mut to_drop,
        );
        let _ = self.heap.drop_values(to_drop);
        self.program.rollback_staged_swap(staged);
    }
    pub(super) fn get_or_prepare_native(
        &mut self,
        entry: &Name,
        root: Option<&Name>,
    ) -> Result<Arc<NativePrepared>, HotSwapError> {
        let extra_codes = self.all_pinned_codes();
        if let Some(cached) = self.native_cache.get(entry, root)
            && extra_codes
                .iter()
                .all(|code| cached.bytecode.code_indices.contains_key(code))
        {
            return Ok(cached);
        }
        let bytecode = prepare_verified_engine(
            self.program.program(),
            entry,
            root,
            &extra_codes,
            #[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
            self.linked_vm_plugins(),
        )?;
        #[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
        let prepared = self.compile_native_prepared(bytecode)?;
        #[cfg(not(all(feature = "vm-plugins", not(target_arch = "wasm32"))))]
        let prepared =
            compile_prepared(bytecode).map_err(|e| HotSwapError::InvalidIr(e.to_string()))?;
        let mut deps: BTreeSet<Name> = prepared.bytecode.global_names.iter().cloned().collect();
        deps.extend(prepared.region_deps());
        let arc = Arc::new(prepared);
        self.native_cache
            .insert(entry.clone(), root.cloned(), Arc::clone(&arc), deps);
        Ok(arc)
    }
}

fn describe_eval_outcome(eval: EvalOutcome) -> String {
    match eval {
        EvalOutcome::TypedError { rendered, .. } => format!("raised error `{rendered}`"),
        EvalOutcome::UnhandledEffect { effect, op, .. } => {
            format!("unhandled effect `{effect}.{op}`")
        }
        EvalOutcome::Interrupted { .. } => "interrupted".to_owned(),
        EvalOutcome::CapabilityDenied {
            capability,
            binding,
            ..
        } => format!("capability `{capability}` denied for `{binding}`"),
        EvalOutcome::LimitExceeded { message, .. } | EvalOutcome::Fault { message, .. } => message,
        EvalOutcome::Value { .. } | EvalOutcome::Declaration { .. } => {
            "unexpected outcome".to_owned()
        }
    }
}

/// Prepares and structurally verifies an Engine [`Prepared`] image (`#992`),
/// applying plugin preparation passes when `plugins` is active.
pub(super) fn prepare_verified_engine(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    extra_codes: &BTreeSet<CodeId>,
    #[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))] plugins: Option<&Linked>,
) -> Result<Prepared, HotSwapError> {
    #[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
    let prepared = if let Some(linked) = plugins {
        let raw = engine_session::prepare_session_for_plugins(program, entry, root, extra_codes)
            .map_err(|e| HotSwapError::InvalidIr(e.to_string()))?;
        plugins::apply_passes(raw, linked).map_err(|e| HotSwapError::InvalidIr(e.to_string()))?
    } else {
        engine_session::prepare_session(program, entry, root, extra_codes)
            .map_err(|e| HotSwapError::InvalidIr(e.to_string()))?
    };
    #[cfg(not(all(feature = "vm-plugins", not(target_arch = "wasm32"))))]
    let prepared = engine_session::prepare_session(program, entry, root, extra_codes)
        .map_err(|e| HotSwapError::InvalidIr(e.to_string()))?;
    verify_bytecode(&prepared).map_err(HotSwapError::BytecodeVerification)?;
    Ok(prepared)
}
