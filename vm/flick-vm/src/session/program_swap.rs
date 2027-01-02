//! Binding-level dependency graph and atomic staging/commit/rollback helpers
//! on [`super::program::SessionProgram`].

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::mem;

use flick_core::ir::memory::{
    self, Block, CodeId, Exit, Global, Instruction, Name, Operation, Program,
};

use super::hotswap_types::HotSwapError;
use super::program::{SessionProgram, collect_block_codes};

/// Staged replacement functions added to [`SessionProgram`] awaiting atomic commit.
pub(crate) struct StagedProgramSwap {
    pub(crate) added_codes: Vec<CodeId>,
    pub(crate) added_globals: Vec<Name>,
    pub(crate) new_initializers: BTreeMap<Name, CodeId>,
    pub(crate) temp_globals: Vec<Name>,
}

/// Temporary functions/globals loaded solely for running a pure migration.
pub(crate) struct StagedTempProgram {
    pub(crate) added_codes: Vec<CodeId>,
    pub(crate) added_globals: Vec<Name>,
}

impl SessionProgram {
    /// Returns every binding in this session that transitively depends on any
    /// binding in `targets` (via `Operation::Global` references), sorted and
    /// deduplicated by `(module, name)`.
    #[must_use]
    pub(crate) fn reverse_binding_dependents(&self, targets: &[Name]) -> Vec<Name> {
        let mut rev: BTreeMap<Name, BTreeSet<Name>> = BTreeMap::new();
        for global in &self.program().globals {
            let mut visited = BTreeSet::new();
            let mut work = vec![global.initializer];
            let mut refs = BTreeSet::new();
            while let Some(code) = work.pop() {
                if !visited.insert(code) {
                    continue;
                }
                if let Some(func) = self.program().functions.get(&code) {
                    collect_block_global_names(&func.body, &mut refs);
                    let mut callees = BTreeSet::new();
                    collect_block_codes(&func.body, &mut callees);
                    work.extend(callees);
                }
            }
            for dep in refs {
                if dep != global.name {
                    rev.entry(dep).or_default().insert(global.name.clone());
                }
            }
        }

        let target_set: BTreeSet<&Name> = targets.iter().collect();
        let mut seen: BTreeSet<Name> = BTreeSet::new();
        let mut queue: VecDeque<Name> = targets.iter().cloned().collect();
        while let Some(curr) = queue.pop_front() {
            if let Some(callers) = rev.get(&curr) {
                for caller in callers {
                    if !target_set.contains(caller) && seen.insert(caller.clone()) {
                        queue.push_back(caller.clone());
                    }
                }
            }
        }
        seen.into_iter().collect()
    }

    /// Returns whether `name` is currently registered as a global in this session.
    #[must_use]
    pub(crate) fn has_global(&self, name: &Name) -> bool {
        self.program().globals.iter().any(|g| &g.name == name)
    }

    /// Stages replacement functions for `targets` and any newly added bindings
    /// `added` from `incoming` into this session's program using fresh monotonic
    /// `CodeId`s, without updating existing live `globals` entries yet.
    ///
    /// Also registers temporary global names (`$hotswap_stage.<n>`) pointing to
    /// each target's new initializer so replacement bytecode can be verified
    /// before commit.
    pub(crate) fn stage_swap(
        &mut self,
        incoming: &Program,
        targets: &[Name],
        added: &[Name],
    ) -> Result<StagedProgramSwap, HotSwapError> {
        let mut seen = BTreeSet::new();
        for target in targets {
            if !seen.insert(target) {
                return Err(HotSwapError::InvalidIr(format!(
                    "duplicate swap target `{}.{}`",
                    target.module, target.name
                )));
            }
            if !self.has_global(target) {
                return Err(HotSwapError::UnknownBinding(target.clone()));
            }
            if !incoming.globals.iter().any(|g| &g.name == target) {
                return Err(HotSwapError::UnknownBinding(target.clone()));
            }
        }
        for name in added {
            if !seen.insert(name) {
                return Err(HotSwapError::InvalidIr(format!(
                    "duplicate added binding `{}.{}`",
                    name.module, name.name
                )));
            }
            if self.has_global(name) {
                return Err(HotSwapError::InvalidIr(format!(
                    "added binding `{}.{}` already exists in session",
                    name.module, name.name
                )));
            }
            if !incoming.globals.iter().any(|g| &g.name == name) {
                return Err(HotSwapError::UnknownBinding(name.clone()));
            }
        }
        let needs_merged_validation = self.prevalidate_incoming(incoming)?;

        let mut incoming_clean = incoming.clone();
        // Keep globals list empty during code-only load so existing live globals stay untouched.
        let incoming_globals = mem::take(&mut incoming_clean.globals);
        let explicit_owners = infer_owners_from(&incoming_clean, &incoming_globals);
        let id_map = self.load_with_owners(&incoming_clean, Some(&explicit_owners));

        // Stage any newly introduced helper or dictionary globals not yet in this session.
        let mut added_globals = Vec::new();
        let mut installed = Vec::new();
        for global in &incoming_globals {
            if !self.has_global(&global.name) {
                let mapped_init = id_map
                    .get(&global.initializer)
                    .copied()
                    .unwrap_or(global.initializer);
                installed.push(mapped_init);
                self.push_temp_global(Global {
                    name: global.name.clone(),
                    initializer: mapped_init,
                });
                added_globals.push(global.name.clone());
            }
        }

        let mut new_initializers = BTreeMap::new();
        let mut temp_globals = Vec::new();
        for (idx, target) in targets.iter().enumerate() {
            let old_init = incoming_globals
                .iter()
                .find(|g| &g.name == target)
                .map(|g| g.initializer)
                .ok_or_else(|| HotSwapError::UnknownBinding(target.clone()))?;
            let mapped_init = id_map.get(&old_init).copied().unwrap_or(old_init);
            new_initializers.insert(target.clone(), mapped_init);
            installed.push(mapped_init);
            let temp_name = Name::new(
                "$hotswap_stage",
                &format!("init_{idx}_{}_{}", target.module, target.name),
            );
            self.push_temp_global(Global {
                name: temp_name.clone(),
                initializer: mapped_init,
            });
            temp_globals.push(temp_name);
        }

        // The rest of the incoming program belongs to bindings the session
        // already runs under older ids: no global would ever reach it (#2263).
        let reachable = self.code_closure(installed);
        let (added_codes, unreachable): (Vec<CodeId>, Vec<CodeId>) = id_map
            .into_values()
            .partition(|code| reachable.contains(code));
        self.remove_added_codes(&unreachable);

        let staged = StagedProgramSwap {
            added_codes,
            added_globals,
            new_initializers,
            temp_globals,
        };
        if needs_merged_validation && let Err(err) = memory::validate_program(&self.program) {
            self.rollback_staged_swap(&staged);
            return Err(HotSwapError::InvalidIr(err.to_string()));
        }
        Ok(staged)
    }

    /// Atomically commits a [`StagedProgramSwap`]: updates each target global's
    /// initializer `CodeId`, removes staging entries, and retires replaced code.
    pub(crate) fn commit_staged_swap(&mut self, staged: &StagedProgramSwap) {
        self.remove_temp_globals(&staged.temp_globals);
        let mut retired = Vec::new();
        self.update_global_initializers(&staged.new_initializers, &mut retired);
        self.retire_code_ids(retired);
    }

    /// Temporarily installs each target's staged replacement initializer so
    /// eager initialization sees the new definitions together, returning
    /// `(name, previous_initializer)` pairs for rollback or retirement.
    pub(crate) fn apply_staged_initializers(
        &mut self,
        staged: &StagedProgramSwap,
    ) -> Vec<(Name, CodeId)> {
        let mut saved = Vec::with_capacity(staged.new_initializers.len());
        for global in &mut self.program.globals {
            if let Some(&new_init) = staged.new_initializers.get(&global.name) {
                let old_init = mem::replace(&mut global.initializer, new_init);
                saved.push((global.name.clone(), old_init));
            }
        }
        saved
    }

    /// Restores target global initializers saved by [`Self::apply_staged_initializers`].
    pub(crate) fn restore_staged_initializers(&mut self, saved: &[(Name, CodeId)]) {
        let mut saved_map: BTreeMap<&Name, CodeId> = BTreeMap::new();
        saved_map.extend(saved.iter().map(|(name, code)| (name, *code)));
        for global in &mut self.program.globals {
            if let Some(&old_init) = saved_map.get(&global.name) {
                global.initializer = old_init;
            }
        }
    }

    /// Commits a [`StagedProgramSwap`] whose target initializers were already
    /// installed by [`Self::apply_staged_initializers`]: removes staging
    /// entries and retires the replaced `CodeId`s from `saved`.
    pub(crate) fn commit_preapplied_staged_swap(
        &mut self,
        staged: &StagedProgramSwap,
        saved: Vec<(Name, CodeId)>,
    ) {
        self.remove_temp_globals(&staged.temp_globals);
        let mut retired = Vec::new();
        for (name, old_init) in saved {
            if staged
                .new_initializers
                .get(&name)
                .is_some_and(|&new_init| old_init != new_init)
            {
                retired.push((name.module, old_init));
            }
        }
        self.retire_code_ids(retired);
    }

    /// Rolls back a [`StagedProgramSwap`], removing every added function, span,
    /// owner entry, added helper global, and temporary global without affecting live state.
    pub(crate) fn rollback_staged_swap(&mut self, staged: &StagedProgramSwap) {
        self.remove_temp_globals(&staged.temp_globals);
        self.remove_temp_globals(&staged.added_globals);
        self.remove_added_codes(&staged.added_codes);
    }

    /// Temporarily loads `incoming` (e.g. a pure migration program) under fresh
    /// monotonic `CodeId`s and a unique alias for `entry`, returning a handle
    /// that must be removed with [`Self::cleanup_temp_program`].
    pub(crate) fn stage_temp_program(
        &mut self,
        incoming: &Program,
        entry: &Name,
        tag: &str,
    ) -> Result<(Name, StagedTempProgram), HotSwapError> {
        let entry_init = incoming
            .globals
            .iter()
            .find(|g| &g.name == entry)
            .map(|g| g.initializer)
            .ok_or_else(|| HotSwapError::UnknownBinding(entry.clone()))?;
        let needs_merged_validation = self.prevalidate_incoming(incoming)?;

        let mut code_only = incoming.clone();
        let incoming_globals = mem::take(&mut code_only.globals);
        let explicit_owners = infer_owners_from(&code_only, &incoming_globals);
        let id_map = self.load_with_owners(&code_only, Some(&explicit_owners));
        let added_codes: Vec<CodeId> = id_map.values().copied().collect();

        let mut added_globals = Vec::new();
        for global in &incoming_globals {
            if &global.name != entry && !self.has_global(&global.name) {
                let mapped_init = id_map
                    .get(&global.initializer)
                    .copied()
                    .unwrap_or(global.initializer);
                self.push_temp_global(Global {
                    name: global.name.clone(),
                    initializer: mapped_init,
                });
                added_globals.push(global.name.clone());
            }
        }

        let mapped_entry_init = id_map.get(&entry_init).copied().unwrap_or(entry_init);
        let temp_name = Name::new("$hotswap_migrate", &format!("{tag}_{}", entry.name));
        self.push_temp_global(Global {
            name: temp_name.clone(),
            initializer: mapped_entry_init,
        });
        added_globals.push(temp_name.clone());

        let staged = StagedTempProgram {
            added_codes,
            added_globals,
        };
        if needs_merged_validation && let Err(err) = memory::validate_program(&self.program) {
            self.cleanup_temp_program(&staged, &BTreeSet::new());
            return Err(HotSwapError::InvalidIr(err.to_string()));
        }
        Ok((temp_name, staged))
    }

    /// Removes temporary globals added by [`Self::stage_temp_program`], reclaiming
    /// unreferenced temporary codes while retiring any code still pinned on the heap.
    pub(crate) fn cleanup_temp_program(
        &mut self,
        staged: &StagedTempProgram,
        pinned_codes: &BTreeSet<CodeId>,
    ) {
        self.remove_temp_globals(&staged.added_globals);
        let mut removable = Vec::new();
        let mut retire_later = Vec::new();
        for &id in &staged.added_codes {
            if pinned_codes.contains(&id) {
                retire_later.push(id);
            } else {
                removable.push(id);
            }
        }
        self.remove_added_codes(&removable);
        if !retire_later.is_empty() {
            self.retired_codes
                .entry("$hotswap_migrate".to_owned())
                .or_default()
                .extend(retire_later);
        }
    }

    fn prevalidate_incoming(&self, incoming: &Program) -> Result<bool, HotSwapError> {
        match memory::validate_program(incoming) {
            Ok(()) => Ok(false),
            Err(memory::Error::InCode { error, .. }) if matches!(error.as_ref(), memory::Error::UnknownGlobal(name) if self.has_global(name)) =>
            {
                for func in incoming.functions.values() {
                    memory::validate(func).map_err(|e| HotSwapError::InvalidIr(e.to_string()))?;
                }
                Ok(true)
            }
            Err(err) => Err(HotSwapError::InvalidIr(err.to_string())),
        }
    }

    fn push_temp_global(&mut self, global: Global) {
        self.known_globals.insert(global.name.clone());
        self.program.globals.push(global);
    }

    fn remove_temp_globals(&mut self, names: &[Name]) {
        let remove_set: BTreeSet<&Name> = names.iter().collect();
        self.program
            .globals
            .retain(|g| !remove_set.contains(&g.name));
        self.known_globals.retain(|n| !remove_set.contains(n));
    }

    fn remove_added_codes(&mut self, codes: &[CodeId]) {
        let remove_set: BTreeSet<CodeId> = codes.iter().copied().collect();
        for id in codes {
            self.program.functions.remove(id);
            self.code_owner.remove(id);
        }
        self.program
            .op_spans
            .retain(|&(code, _), _| !remove_set.contains(&code));
        self.program
            .op_evidence
            .retain(|&(code, _), _| !remove_set.contains(&code));
        self.program
            .debug
            .retain_codes(|code| !remove_set.contains(&code));
        self.program
            .no_alloc
            .retain(|demand| !remove_set.contains(&demand.code));
    }

    fn update_global_initializers(
        &mut self,
        new_initializers: &BTreeMap<Name, CodeId>,
        retired: &mut Vec<(String, CodeId)>,
    ) {
        for global in &mut self.program.globals {
            if let Some(&new_init) = new_initializers.get(&global.name) {
                let old_init = mem::replace(&mut global.initializer, new_init);
                if old_init != new_init {
                    retired.push((global.name.module.clone(), old_init));
                }
            }
        }
    }

    fn retire_code_ids(&mut self, retired: Vec<(String, CodeId)>) {
        for (module, root_code) in retired {
            let codes = self.code_closure([root_code]);
            self.retired_codes.entry(module).or_default().extend(codes);
        }
    }

    /// `roots` and every code their bodies create or call, transitively.
    fn code_closure(&self, roots: impl IntoIterator<Item = CodeId>) -> BTreeSet<CodeId> {
        let mut visited = BTreeSet::new();
        let mut work: Vec<CodeId> = roots.into_iter().collect();
        while let Some(code) = work.pop() {
            if !visited.insert(code) {
                continue;
            }
            if let Some(func) = self.program.functions.get(&code) {
                let mut refs = BTreeSet::new();
                collect_block_codes(&func.body, &mut refs);
                work.extend(refs);
            }
        }
        visited
    }
}

pub(super) fn collect_block_global_names(block: &Block, out: &mut BTreeSet<Name>) {
    for inst in &block.instructions {
        if let Instruction::Let {
            value: Operation::Global(name),
            ..
        } = inst
        {
            out.insert(name.clone());
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        collect_block_global_names(then_, out);
        collect_block_global_names(else_, out);
    }
}

fn infer_owners_from(program: &Program, globals: &[Global]) -> BTreeMap<CodeId, String> {
    let mut owners = BTreeMap::new();
    for global in globals {
        let mut work = vec![global.initializer];
        while let Some(id) = work.pop() {
            if owners.contains_key(&id) {
                continue;
            }
            owners.insert(id, global.name.module.clone());
            if let Some(func) = program.functions.get(&id) {
                let mut refs = BTreeSet::new();
                collect_block_codes(&func.body, &mut refs);
                work.extend(refs);
            }
        }
    }
    owners
}
