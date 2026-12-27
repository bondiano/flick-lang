//! Opt-in VM profile recording for `#2565` (`flick.vm-profile` v1).
//!
//! Zero overhead when disabled: normal Engine execution (`run_loop::<false>()`)
//! never instantiates or touches [`VmProfileRecorder`]. Only explicit recording
//! runs attach a recorder via [`super::profile::Instrumentation`], collecting
//! aggregate counts keyed by logical `(module, name)` identities and
//! pre-VM-rewrite `body_hash`es without storing raw application values,
//! payloads, or private filesystem paths.

#[path = "profile_record_exec.rs"]
mod exec;

use std::collections::BTreeMap;

use flick_core::ir::memory::{Name, Program};
use flick_core::ir::vm_profile::{
    BypassedFunction, CoverageGaps, FunctionProfile, FunctionProfileEntry, IrSiteInfo,
    ProfileIdentity, TargetAssumptions, VmProfile, VmProfileHeader, compute_memory_body_hash,
};
use flick_vm_core::flat::{FlatHeap, FlatVal};

pub use exec::{
    execute_main_program_recording_profile, execute_rooted_main_program_recording_profile,
};

use super::machine::Frame;
use super::opcode::{Instr, Prepared};
use exec::{
    branch_targets, is_alloc_instr, is_branch_instr, is_suspend_instr, observe_collection_len,
    resolve_code_owners,
};

/// Whether VM native-region and native-loop acceleration is active while
/// recording a [`VmProfile`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NativeAccel {
    /// Run strictly in the bytecode interpreter for complete counter coverage.
    Disabled,
    /// Enable native regions/loops and record any bypassed functions in `coverage_gaps`.
    Enabled,
}

/// Configuration and pre-VM-rewrite identity metadata for recording a [`VmProfile`].
#[derive(Debug, Clone)]
pub struct ProfileRecordConfig {
    /// Human-readable workload label (sanitized before serialization).
    pub provenance_label: String,
    pub entry_module: String,
    pub entry_name: String,
    pub compiler_version: String,
    pub release_ir: bool,
    /// Pre-VM-rewrite `body_hash`es computed from typed `flick_ir::Module`s.
    pub ir_body_hashes: BTreeMap<(String, String), String>,
    /// Optional pre-order IR site spans for mapping bytecode branches back to IR sites.
    pub ir_sites: BTreeMap<(String, String), IrSiteInfo>,
}

impl ProfileRecordConfig {
    /// Constructs a default recording configuration for `entry`.
    #[must_use]
    pub fn for_entry(entry: &Name) -> Self {
        Self {
            provenance_label: "vm-run".to_owned(),
            entry_module: entry.module.clone(),
            entry_name: entry.name.clone(),
            compiler_version: env!("CARGO_PKG_VERSION").to_owned(),
            release_ir: false,
            ir_body_hashes: BTreeMap::new(),
            ir_sites: BTreeMap::new(),
        }
    }
}

#[derive(Clone, Copy)]
struct MatchBranchSite {
    site: u32,
    arm_idx: u32,
    is_last_for_site: bool,
}

/// Active opt-in VM profile counter table owned by [`super::profile::Instrumentation`].
pub(super) struct VmProfileRecorder {
    code_owners: Vec<(String, String)>,
    branch_sites: BTreeMap<(usize, usize), u32>,
    apply_sites: BTreeMap<(usize, usize), u32>,
    switch_sites: BTreeMap<(usize, usize), u32>,
    match_branch_sites: BTreeMap<(usize, usize), MatchBranchSite>,
    functions: BTreeMap<(String, String), FunctionProfile>,
    native_bypasses: BTreeMap<(String, String, String), u64>,
    total_native_entries: u64,
    total_dispatches: u64,
    instrumented_events: u64,
}

impl VmProfileRecorder {
    pub(super) fn new(
        prepared: &Prepared,
        ir_sites: &BTreeMap<(String, String), IrSiteInfo>,
    ) -> Self {
        let code_owners = resolve_code_owners(prepared);
        let mut branch_sites = BTreeMap::new();
        let mut apply_sites = BTreeMap::new();
        let mut switch_sites = BTreeMap::new();
        let mut match_branch_sites = BTreeMap::new();

        for (code, func) in prepared.functions.iter().enumerate() {
            let owner = &code_owners[code];
            let ir_info = ir_sites.get(owner);
            let mut next_branch = 0u32;
            let mut next_apply = 0u32;
            let mut next_switch = 0u32;
            let mut next_arm_for_site: BTreeMap<u32, u32> = BTreeMap::new();
            let mut last_pc_for_site: BTreeMap<u32, usize> = BTreeMap::new();

            for (pc, instr) in func.instructions.iter().enumerate() {
                let span = func.spans.get(pc).copied().flatten();
                if is_branch_instr(instr) {
                    let mapped = span
                        .and_then(|sp| {
                            ir_info
                                .and_then(|info| info.find_branch_site_for_range(sp.start, sp.end))
                        })
                        .unwrap_or_else(|| {
                            let idx = next_branch;
                            next_branch = next_branch.saturating_add(1);
                            idx
                        });
                    branch_sites.insert((code, pc), mapped);
                }
                if matches!(instr, Instr::Apply { .. } | Instr::TailApply { .. }) {
                    let idx = next_apply;
                    next_apply = next_apply.saturating_add(1);
                    apply_sites.insert((code, pc), idx);
                }
                match instr {
                    Instr::SwitchTag(_) => {
                        let mapped = span
                            .and_then(|sp| {
                                ir_info.and_then(|info| {
                                    info.find_match_site_for_range(sp.start, sp.end)
                                })
                            })
                            .unwrap_or_else(|| {
                                let idx = next_switch;
                                next_switch = next_switch.saturating_add(1);
                                idx
                            });
                        switch_sites.insert((code, pc), mapped);
                    }
                    Instr::MatchBranch { .. } => {
                        let site = span
                            .and_then(|sp| {
                                ir_info.and_then(|info| {
                                    info.find_match_site_for_range(sp.start, sp.end)
                                })
                            })
                            .unwrap_or_else(|| {
                                let idx = next_switch;
                                next_switch = next_switch.saturating_add(1);
                                idx
                            });
                        let arm_entry = next_arm_for_site.entry(site).or_insert(0);
                        let arm_idx = *arm_entry;
                        *arm_entry = arm_entry.saturating_add(1);
                        match_branch_sites.insert(
                            (code, pc),
                            MatchBranchSite {
                                site,
                                arm_idx,
                                is_last_for_site: false,
                            },
                        );
                        last_pc_for_site.insert(site, pc);
                    }
                    _ => {}
                }
            }

            for last_pc in last_pc_for_site.into_values() {
                if let Some(info) = match_branch_sites.get_mut(&(code, last_pc)) {
                    info.is_last_for_site = true;
                }
            }
        }

        Self {
            code_owners,
            branch_sites,
            apply_sites,
            switch_sites,
            match_branch_sites,
            functions: BTreeMap::new(),
            native_bypasses: BTreeMap::new(),
            total_native_entries: 0,
            total_dispatches: 0,
            instrumented_events: 0,
        }
    }

    pub(super) fn on_enter(&mut self, code: usize) {
        if let Some(owner) = self.code_owners.get(code).cloned() {
            let entry = self.functions.entry(owner).or_default();
            entry.call_count = entry.call_count.saturating_add(1);
            self.instrumented_events = self.instrumented_events.saturating_add(1);
        }
    }

    pub(super) fn on_before_step(
        &mut self,
        code: usize,
        instr: &Instr,
        base: usize,
        frames: &[Frame],
        registers: &[FlatVal],
        heap: &FlatHeap,
    ) {
        self.total_dispatches = self.total_dispatches.saturating_add(1);
        let Some(owner) = self.code_owners.get(code).cloned() else {
            return;
        };

        if is_alloc_instr(instr) {
            let entry = self.functions.entry(owner.clone()).or_default();
            entry.alloc_count = entry.alloc_count.saturating_add(1);
            self.instrumented_events = self.instrumented_events.saturating_add(1);
        }
        if is_suspend_instr(instr) {
            let entry = self.functions.entry(owner.clone()).or_default();
            entry.suspend_count = entry.suspend_count.saturating_add(1);
            // Effect operation wrappers (`Effect.op`) synthesize a separate
            // Memory-IR global; also attribute their suspension to the caller.
            if owner.1.contains('.')
                && let Some(caller_owner) = frames
                    .iter()
                    .rev()
                    .skip(1)
                    .find_map(|f| self.code_owners.get(f.code))
                    .filter(|c| *c != &owner)
                    .cloned()
            {
                let caller = self.functions.entry(caller_owner).or_default();
                caller.suspend_count = caller.suspend_count.saturating_add(1);
            }
            self.instrumented_events = self.instrumented_events.saturating_add(1);
        }
        if let Some(len) = observe_collection_len(instr, base, registers, heap) {
            let entry = self.functions.entry(owner).or_default();
            entry.record_collection_len(len);
            self.instrumented_events = self.instrumented_events.saturating_add(1);
        }
    }

    pub(super) fn on_after_step(
        &mut self,
        prev_depth: usize,
        code: usize,
        pc: usize,
        frames: &[Frame],
        instr: &Instr,
    ) {
        let Some(owner) = self.code_owners.get(code).cloned() else {
            return;
        };
        let curr_depth = frames.len();
        let top = frames.last();

        if let Some(curr) = top
            && curr.code == code
            && curr_depth == prev_depth
        {
            self.record_intra_frame_control(&owner, code, pc, curr.pc, instr);
        }

        // Indirect closure target symbol tracking (`Apply` / `TailApply`).
        if matches!(instr, Instr::Apply { .. } | Instr::TailApply { .. })
            && let Some(curr) = top
            && (curr_depth > prev_depth || curr.code != code || curr.pc == 0)
            && let Some(&site) = self.apply_sites.get(&(code, pc))
            && let Some((callee_mod, callee_name)) = self.code_owners.get(curr.code)
        {
            let symbol = format!("{callee_mod}.{callee_name}");
            let entry = self.functions.entry(owner).or_default();
            let c = entry
                .closure_targets
                .entry(site)
                .or_default()
                .entry(symbol)
                .or_insert(0);
            *c = c.saturating_add(1);
            self.instrumented_events = self.instrumented_events.saturating_add(1);
        }

        // Callee entry count on calls, direct calls, tail calls, and applies.
        let entered_frame = curr_depth > prev_depth
            || (curr_depth == prev_depth
                && matches!(
                    instr,
                    Instr::TailCall { .. } | Instr::TailCallDirect(_) | Instr::TailApply { .. }
                )
                && top.is_some_and(|f| f.pc == 0));
        if entered_frame && let Some(curr) = top {
            self.on_enter(curr.code);
        }
    }

    fn record_intra_frame_control(
        &mut self,
        owner: &(String, String),
        code: usize,
        pc: usize,
        next_pc: usize,
        instr: &Instr,
    ) {
        if let Some((taken_pc, not_taken_pc)) = branch_targets(instr)
            && let Some(&site) = self.branch_sites.get(&(code, pc))
        {
            let entry = self.functions.entry(owner.clone()).or_default();
            let counts = entry.branch_counts.entry(site).or_default();
            if next_pc == taken_pc {
                counts.taken = counts.taken.saturating_add(1);
                self.instrumented_events = self.instrumented_events.saturating_add(1);
            } else if next_pc == not_taken_pc {
                counts.not_taken = counts.not_taken.saturating_add(1);
                self.instrumented_events = self.instrumented_events.saturating_add(1);
            }
        }

        match instr {
            Instr::SwitchTag(op) => {
                if let Some(&site) = self.switch_sites.get(&(code, pc)) {
                    let tag_id = op
                        .arms
                        .iter()
                        .enumerate()
                        .find(|(_, arm)| arm.target_pc == next_pc)
                        .map_or_else(
                            || u32::try_from(op.arms.len()).unwrap_or(u32::MAX),
                            |(idx, _)| u32::try_from(idx).unwrap_or(u32::MAX),
                        );
                    let entry = self.functions.entry(owner.clone()).or_default();
                    let c = entry
                        .adt_case_counts
                        .entry(site)
                        .or_default()
                        .entry(tag_id)
                        .or_insert(0);
                    *c = c.saturating_add(1);
                    self.instrumented_events = self.instrumented_events.saturating_add(1);
                }
            }
            Instr::MatchBranch {
                then_pc, else_pc, ..
            } => {
                if let Some(&mb) = self.match_branch_sites.get(&(code, pc)) {
                    let matched_arm = if next_pc == *then_pc {
                        Some(mb.arm_idx)
                    } else if next_pc == *else_pc && mb.is_last_for_site {
                        Some(mb.arm_idx.saturating_add(1))
                    } else {
                        None
                    };
                    if let Some(arm) = matched_arm {
                        let entry = self.functions.entry(owner.clone()).or_default();
                        let c = entry
                            .adt_case_counts
                            .entry(mb.site)
                            .or_default()
                            .entry(arm)
                            .or_insert(0);
                        *c = c.saturating_add(1);
                        self.instrumented_events = self.instrumented_events.saturating_add(1);
                    }
                }
            }
            _ => {}
        }
    }

    #[cfg(feature = "wasm-region-emit")]
    pub(super) fn on_native_bypass(&mut self, code: usize, reason: &'static str) {
        self.total_native_entries = self.total_native_entries.saturating_add(1);
        if let Some((module, name)) = self.code_owners.get(code) {
            let key = (module.clone(), name.clone(), reason.to_owned());
            let count = self.native_bypasses.entry(key).or_insert(0);
            *count = count.saturating_add(1);
        }
    }

    pub(super) fn finish(
        self,
        config: &ProfileRecordConfig,
        prepared: &Prepared,
        program: &Program,
        native_accel: NativeAccel,
    ) -> VmProfile {
        let vm_tier = match native_accel {
            NativeAccel::Disabled => "engine",
            NativeAccel::Enabled => "engine-native",
        };
        let mut header = VmProfileHeader::new(
            config.compiler_version.clone(),
            TargetAssumptions {
                pointer_bits: if usize::BITS == 32 { 32 } else { 64 },
                vm_tier: vm_tier.to_owned(),
                release_ir: config.release_ir,
            },
            &config.provenance_label,
            config.entry_module.clone(),
            config.entry_name.clone(),
        );
        let overhead_bps = self
            .instrumented_events
            .saturating_mul(10_000)
            .checked_div(self.total_dispatches)
            .map_or(0, |scaled| u32::try_from(scaled).unwrap_or(10_000));
        header.coverage_gaps = CoverageGaps {
            bypassed_functions: self
                .native_bypasses
                .into_iter()
                .map(
                    |((module, name, reason), native_entries)| BypassedFunction {
                        module,
                        name,
                        native_entries,
                        reason,
                    },
                )
                .collect(),
            total_native_region_entries: self.total_native_entries,
            total_interpreted_dispatches: self.total_dispatches,
            sampling_overhead_bps: overhead_bps,
        };

        // Precompute fallback memory-IR hashes keyed by `(module, name)`.
        let mut mem_hashes = BTreeMap::new();
        for (g_idx, name) in prepared.global_names.iter().enumerate() {
            if let Some(&code_idx) = prepared.globals.get(g_idx)
                && let Some(&ir_code) = prepared.ir_codes.get(code_idx)
            {
                mem_hashes.insert(
                    (name.module.clone(), name.name.clone()),
                    compute_memory_body_hash(program, ir_code),
                );
            }
        }

        let mut profile = VmProfile::new(header);
        for ((module, name), counts) in self.functions {
            let key = (module.clone(), name.clone());
            let Some(body_hash) = config
                .ir_body_hashes
                .get(&key)
                .or_else(|| mem_hashes.get(&key))
                .cloned()
            else {
                // Skip synthetic internal helpers without a stable logical identity.
                continue;
            };
            profile.entries.push(FunctionProfileEntry {
                identity: ProfileIdentity {
                    module,
                    name,
                    ordinal: 0,
                    body_hash,
                },
                counts,
            });
        }
        profile.canonicalize();
        profile
    }
}
