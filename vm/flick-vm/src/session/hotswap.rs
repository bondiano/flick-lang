//! Live hot swap, bytecode verification, and cache/region invalidation on
//! [`super::VmSession`].

use std::collections::BTreeSet;
use std::slice;

use flick_core::iface::{Interface, Namespace};
use flick_core::ir::memory::{CodeId, Name};
use flick_core::types::hot_swap::check_scheme_subsumes;
use flick_core::types::{Type, builtins};

use crate::engine::opcode::{PrepareError, Prepared};
use crate::engine::session as engine_session;
use crate::sandbox::{SandboxError, check_program_capabilities, verify_bytecode};

use super::VmSession;
pub(super) use super::hotswap_init::prepare_verified_engine;
use super::hotswap_types::{
    ExecutionTier, HotSwapError, MigrationBatchRequest, RegionInvalidator, SwapDefinitionsRequest,
    SwapReport,
};
use super::program_swap::StagedProgramSwap;
use super::stepper::SuspendedTask;

impl VmSession {
    /// Returns the default execution tier for this session.
    #[must_use]
    pub const fn tier(&self) -> ExecutionTier {
        self.tier
    }

    /// Sets the default execution tier for this session.
    pub fn set_tier(&mut self, tier: ExecutionTier) {
        self.tier = tier;
    }

    /// Registers a [`RegionInvalidator`] hook notified on every committed hot swap.
    pub fn register_region_invalidator(&mut self, invalidator: Box<dyn RegionInvalidator>) {
        self.region_invalidators.push(invalidator);
    }

    /// Registers or updates the declared Flick type scheme of a top-level binding.
    pub fn register_binding_scheme(&mut self, name: Name, scheme: Type) {
        self.binding_schemes.insert(name, scheme);
    }

    /// Returns whether top-level global `name` is currently loaded in this session.
    #[must_use]
    pub fn has_global(&self, name: &Name) -> bool {
        self.program.has_global(name)
    }

    /// Returns the known Flick type scheme for `name` (either explicitly
    /// registered or exported by its loaded module [`Interface`]).
    #[must_use]
    pub fn binding_scheme(&self, name: &Name) -> Option<&Type> {
        if let Some(scheme) = self.binding_schemes.get(name) {
            return Some(scheme);
        }
        if let Some(scheme) = self
            .modules
            .get(&name.module)
            .and_then(|iface| iface.find(Namespace::Value, &name.name))
            .and_then(|export| export.scheme.as_ref())
        {
            return Some(scheme);
        }
        self.module_declarations
            .get(&name.module)
            .and_then(|iface| iface.find(Namespace::Value, &name.name))
            .and_then(|export| export.scheme.as_ref())
    }

    /// Atomically hot-swaps top-level definitions at a safe point.
    ///
    /// Enforces exact scheme subsumption (`σ_new ≤ σ_old`), verifies
    /// replacement bytecode through `#992`'s bytecode verifier, invalidates
    /// cached Engine bytecode and registered [`RegionInvalidator`] hooks, and
    /// preserves old code for active frames and pre-swap closures.
    ///
    /// # Errors
    /// Returns [`HotSwapError`] and leaves all code, globals, and heap slots
    /// unchanged when any compatibility, capability, verification, or
    /// initialization check fails.
    pub fn swap_definitions(
        &mut self,
        request: SwapDefinitionsRequest,
    ) -> Result<SwapReport, HotSwapError> {
        self.swap_with_migration(Some(request), None)
    }

    /// Atomically migrates one or more declared state cells using pure
    /// `Old -> New` functions under sandboxed resource limits.
    ///
    /// # Errors
    /// Returns [`HotSwapError`] and rolls back every cell cleanly with zero
    /// heap leaks if any migration fails type checking, raises, defects,
    /// performs disallowed side effects, or exhausts fuel/limits.
    pub fn migrate_state_cells(
        &mut self,
        batch: &MigrationBatchRequest,
    ) -> Result<SwapReport, HotSwapError> {
        self.swap_with_migration(None, Some(batch))
    }

    /// Atomically hot-swaps top-level IR definitions at a safe point without
    /// invoking compiler built-in scheme loading (`flick_core::types::builtins`).
    ///
    /// Intended for embedders (such as `flick-vm-wasm`) that have already
    /// checked types externally and pass `new_scheme: None` for every target.
    /// Enforces capability checks, target existence, bytecode verification,
    /// cache and [`RegionInvalidator`] eviction, and safe retired-code cleanup.
    ///
    /// # Errors
    /// Returns [`HotSwapError`] and leaves all code, globals, and heap slots
    /// unchanged if any target specifies `new_scheme`, or if capability,
    /// existence, verification, or initialization checks fail.
    pub fn swap_definitions_ir(
        &mut self,
        request: SwapDefinitionsRequest,
    ) -> Result<SwapReport, HotSwapError> {
        let target_names: Vec<Name> = request.targets.iter().map(|t| t.name.clone()).collect();
        self.validate_swap_ir_request(&request, &target_names)?;
        for target in &request.targets {
            if target.new_scheme.is_some() {
                return Err(HotSwapError::InvalidIr(
                    "swap_definitions_ir does not accept type-scheme checks; use swap_definitions"
                        .to_owned(),
                ));
            }
        }
        self.execute_validated_swap(Some(request), None, target_names)
    }

    /// Atomically performs a definition hot swap and/or a typed state-cell
    /// migration batch as one all-or-nothing transaction.
    ///
    /// # Errors
    /// Returns [`HotSwapError`] with zero mutations to live code, globals,
    /// state cells, or heap allocations if any check or migration fails.
    pub fn swap_with_migration(
        &mut self,
        swap: Option<SwapDefinitionsRequest>,
        migration: Option<&MigrationBatchRequest>,
    ) -> Result<SwapReport, HotSwapError> {
        let interfaces = self.all_interfaces();
        let built = builtins();

        // Phase 1: Validate swap targets, capabilities, and exact scheme subsumption.
        let target_names: Vec<Name> = swap
            .as_ref()
            .map_or_default(|req| req.targets.iter().map(|t| t.name.clone()).collect());
        if let Some(req) = &swap {
            self.validate_swap_request(req, &target_names, &interfaces, built)?;
        }

        // Phase 2: Validate migration batch types, declared state cells, capabilities, and purity.
        if let Some(batch) = migration {
            self.validate_migration_batch(batch, &interfaces, built)?;
        }

        self.execute_validated_swap(swap, migration, target_names)
    }

    #[allow(clippy::too_many_lines)]
    fn execute_validated_swap(
        &mut self,
        swap: Option<SwapDefinitionsRequest>,
        migration: Option<&MigrationBatchRequest>,
        target_names: Vec<Name>,
    ) -> Result<SwapReport, HotSwapError> {
        // Phase 3: Stage replacement IR and verify bytecode (#992).
        let staged_swap = match &swap {
            Some(req) => Some(self.program.stage_swap(&req.incoming, &target_names)?),
            None => None,
        };
        let mut bytecode_verified = false;
        if let Some(staged) = &staged_swap {
            match self.verify_staged_swap_bytecode(staged) {
                Ok(verified) => bytecode_verified = verified,
                Err(err) => {
                    if let Some(staged) = &staged_swap {
                        self.program.rollback_staged_swap(staged);
                    }
                    return Err(err);
                }
            }
        }

        // Phase 4: Execute staged pure migrations (rolling back on any failure).
        let staged_migrations = if let Some(batch) = migration {
            match self.run_staged_migrations(batch) {
                Ok(values) => values,
                Err(err) => {
                    if let Some(staged) = &staged_swap {
                        self.program.rollback_staged_swap(staged);
                    }
                    return Err(err);
                }
            }
        } else {
            Vec::new()
        };

        // Phase 5: Eagerly initialize swapped globals into staged values.
        let staged_swap_values = if let (Some(req), Some(staged)) = (&swap, &staged_swap)
            && req.eager_initialize
        {
            match self.initialize_staged_swaps(staged, &target_names) {
                Ok(vals) => vals,
                Err(err) => {
                    self.drop_staged_migrations(staged_migrations);
                    if let Some(staged) = &staged_swap {
                        self.rollback_staged_swap_and_globals(staged);
                    }
                    return Err(err);
                }
            }
        } else {
            Vec::new()
        };

        // Phase 6: Stage extended Engine Prepared images for paused Engine tasks.
        let staged_engine_extensions =
            match self.stage_engine_task_extensions(staged_swap.as_ref(), &target_names) {
                Ok(exts) => exts,
                Err(err) => {
                    self.drop_staged_swap_values(staged_swap_values);
                    self.drop_staged_migrations(staged_migrations);
                    if let Some(staged) = &staged_swap {
                        self.rollback_staged_swap_and_globals(staged);
                    }
                    return Err(err);
                }
            };
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        let staged_main_ext =
            match self.stage_active_main_extension(staged_swap.as_ref(), &target_names) {
                Ok(ext) => ext,
                Err(err) => {
                    self.drop_staged_swap_values(staged_swap_values);
                    self.drop_staged_migrations(staged_migrations);
                    if let Some(staged) = &staged_swap {
                        self.rollback_staged_swap_and_globals(staged);
                    }
                    return Err(err);
                }
            };

        // Phase 7: ATOMIC COMMIT.
        let mut replaced = Vec::new();
        if let Some(staged) = &staged_swap {
            self.program.commit_staged_swap(staged);
        }
        if let Some(req) = swap {
            for iface in req.updated_interfaces {
                self.modules.insert(iface.module.clone(), iface);
            }
            for target in req.targets {
                if let Some(scheme) = target.new_scheme {
                    self.binding_schemes.insert(target.name, scheme);
                }
            }
            if req.eager_initialize {
                for (name, new_val) in staged_swap_values {
                    if let Some(old_val) = self.persistent.globals.insert(name.clone(), new_val) {
                        if let Some(old) = self.heap.closure_parts(&old_val) {
                            replaced.push((name, old));
                        }
                        self.heap
                            .drop_value(old_val)
                            .map_err(|e| HotSwapError::Vm(e.to_string()))?;
                    }
                }
            } else {
                for name in &target_names {
                    if let Some(old_val) = self.persistent.globals.remove(name) {
                        self.heap
                            .drop_value(old_val)
                            .map_err(|e| HotSwapError::Vm(e.to_string()))?;
                    }
                }
            }
        }

        let (migrated_cells, mutated_cells) = self.commit_staged_migrations(staged_migrations)?;

        for (task_id, extended) in staged_engine_extensions {
            if let Some(SuspendedTask::Engine(t1)) = self.step_tasks.get_mut(&task_id) {
                t1.commit_hot_swap(extended);
            }
        }
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        self.commit_active_main_swap(&target_names, staged_main_ext, replaced)?;

        let mut root_changed = target_names.clone();
        for c in &mutated_cells {
            if !root_changed.contains(c) {
                root_changed.push(c.clone());
            }
        }
        let invalidated_bindings = if root_changed.is_empty() {
            Vec::new()
        } else {
            self.jobs.notify_swap(self.program.program(), &root_changed);
            let mut affected: BTreeSet<Name> = root_changed.iter().cloned().collect();
            affected.extend(self.program.reverse_binding_dependents(&root_changed));
            let affected_vec: Vec<Name> = affected.into_iter().collect();
            self.invalidate_prepared_caches(&affected_vec);
            affected_vec
        };

        let pinned = self.all_pinned_codes();
        self.program.reclaim_retired_codes(&pinned);

        Ok(SwapReport {
            swapped_bindings: target_names,
            invalidated_bindings,
            migrated_cells,
            bytecode_verified,
        })
    }

    pub(crate) fn all_pinned_codes(&self) -> BTreeSet<CodeId> {
        let mut pinned = self.heap.live_code_ids();
        if let Some(active) = &self.active_eval {
            pinned.extend(active.pinned_codes());
        }
        for task in self.step_tasks.values() {
            pinned.extend(task.pinned_codes());
        }
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        if let Some(main_task) = &self.active_main {
            pinned.extend(main_task.pinned_codes());
        }
        pinned
    }

    fn all_interfaces(&self) -> Vec<Interface> {
        self.modules.values().cloned().collect()
    }

    pub(crate) fn invalidate_prepared_caches(&mut self, affected: &[Name]) {
        if affected.is_empty() {
            return;
        }
        let affected_set: BTreeSet<&Name> = affected.iter().collect();
        self.engine_cache.retain(|(entry, _), cached| {
            !affected_set.contains(entry) && !cached.deps.iter().any(|d| affected_set.contains(d))
        });
        for invalidator in &mut self.region_invalidators {
            invalidator.invalidate(affected);
        }
    }

    fn validate_swap_ir_request(
        &self,
        req: &SwapDefinitionsRequest,
        target_names: &[Name],
    ) -> Result<(), HotSwapError> {
        if let Err(err) =
            check_program_capabilities(&req.incoming, Some(target_names), self.sandbox.capabilities)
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
        for target in &req.targets {
            if !self.program.has_global(&target.name) {
                return Err(HotSwapError::UnknownBinding(target.name.clone()));
            }
            if !req.incoming.globals.iter().any(|g| g.name == target.name) {
                return Err(HotSwapError::UnknownBinding(target.name.clone()));
            }
        }
        Ok(())
    }

    fn validate_swap_request(
        &self,
        req: &SwapDefinitionsRequest,
        target_names: &[Name],
        interfaces: &[Interface],
        built: &[Interface],
    ) -> Result<(), HotSwapError> {
        self.validate_swap_ir_request(req, target_names)?;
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

    fn verify_staged_swap_bytecode(
        &self,
        staged: &StagedProgramSwap,
    ) -> Result<bool, HotSwapError> {
        let extra_codes = self.all_pinned_codes();
        let mut all_verified = true;
        for temp_name in &staged.temp_globals {
            match engine_session::prepare_session(
                self.program.program(),
                temp_name,
                None,
                &extra_codes,
            ) {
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

    fn stage_engine_task_extensions(
        &self,
        staged: Option<&StagedProgramSwap>,
        target_names: &[Name],
    ) -> Result<Vec<(super::StepTaskId, Prepared)>, HotSwapError> {
        let extra_codes = self.all_pinned_codes();
        let has_t1 = self.step_tasks.values().any(|task| {
            matches!(task, SuspendedTask::Engine(t1) if staged.is_some() || t1.needs_code_extension(&extra_codes))
        });
        if !has_t1 {
            return Ok(Vec::new());
        }
        let mut candidate_program = self.program.program().clone();
        if let Some(staged) = staged {
            for global in &mut candidate_program.globals {
                if let Some(&new_init) = staged.new_initializers.get(&global.name) {
                    global.initializer = new_init;
                }
            }
        }
        let mut extensions = Vec::new();
        for (&task_id, task) in &self.step_tasks {
            if let SuspendedTask::Engine(t1) = task
                && (staged.is_some() || t1.needs_code_extension(&extra_codes))
            {
                let ext = t1
                    .stage_hot_swap(&candidate_program, target_names, &extra_codes)
                    .map_err(|e| HotSwapError::InvalidIr(e.to_string()))?;
                extensions.push((task_id, ext));
            }
        }
        Ok(extensions)
    }
}
