//! VM-guided AOT profile consumption (`#2565`): validates an opt-in
//! `flick.vm-profile` v1 artifact against pre-rewrite `BodyHash`es and lowers
//! matched counts into LLVM `!prof` (`function_entry_count`, `branch_weights`)
//! metadata and `hot` / `cold` function placement attributes.
//!
//! Profile observations are strictly advisory optimization hints: every branch,
//! guard, and fallback path remains sound under stale, reversed, or adversarial
//! distributions, and rejected or incompatible entries fall back cleanly to
//! ordinary heuristics.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use flick_backend_support::specialize::{DefMode, FallbackReason, SpecializedProgram};
use flick_ir::vm_profile::{
    FunctionProfile, ProfileDiagnostic, ProfileDiagnosticKind, ValidatedVmProfile, VmProfile,
};
use flick_ir::{InlineHint, Program};

use super::expr::FnLower;
use super::ir_writer::ModuleWriter;
use super::tail_trampoline::TailScc;

/// Function placement tier derived from a validated VM profile.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HotnessTier {
    /// Consistently hot in the training workload; receives LLVM `hot`.
    Hot,
    /// Explicitly cold / unexecuted in a matched profile; receives LLVM `cold`.
    Cold,
    /// Ordinary heuristic placement (no attribute added).
    Normal,
}

/// Validated VM profile bound to one native LLVM compilation.
#[derive(Debug, Clone)]
pub struct CodegenProfile {
    validated: ValidatedVmProfile,
    rejected_sources: BTreeSet<(String, String)>,
    max_call_count: u64,
}

impl CodegenProfile {
    /// Decodes and validates a raw CBOR `flick.vm-profile` payload against `program`.
    ///
    /// Corrupt, schema-incompatible, or stale payloads never abort compilation:
    /// they record structured [`ProfileDiagnostic`]s and leave `has_usable_entries()`
    /// false for rejected functions so ordinary heuristics take over cleanly.
    #[must_use]
    pub fn from_cbor(bytes: &[u8], program: &Program) -> Self {
        let validated = VmProfile::validate_cbor_against_program(bytes, program);
        Self::from_validated(validated)
    }

    /// Wraps an already-validated [`ValidatedVmProfile`] for LLVM codegen.
    #[must_use]
    pub fn from_validated(validated: ValidatedVmProfile) -> Self {
        let mut rejected_sources = BTreeSet::new();
        for diag in &validated.diagnostics {
            if diag.kind != ProfileDiagnosticKind::Matched
                && let (Some(module), Some(name)) = (&diag.module, &diag.name)
            {
                rejected_sources.insert((module.clone(), name.clone()));
            }
        }
        let max_call_count = validated
            .matched
            .values()
            .map(|f| f.call_count)
            .max()
            .unwrap_or(0);
        Self {
            validated,
            rejected_sources,
            max_call_count,
        }
    }

    /// Returns the underlying validated profile report.
    #[must_use]
    pub const fn validated(&self) -> &ValidatedVmProfile {
        &self.validated
    }

    /// Whether at least one profile entry matched this program's `body_hash`es.
    #[must_use]
    pub fn has_usable_entries(&self) -> bool {
        self.validated.matched_count() > 0
    }

    /// Returns diagnostics for entries or headers that were rejected / fell back.
    #[must_use]
    pub fn rejection_diagnostics(&self) -> Vec<&ProfileDiagnostic> {
        self.validated
            .diagnostics
            .iter()
            .filter(|d| d.kind != ProfileDiagnosticKind::Matched)
            .collect()
    }

    /// Looks up the validated [`FunctionProfile`] for `(module, name)`.
    #[must_use]
    pub fn function(&self, source: &(String, String)) -> Option<&FunctionProfile> {
        self.validated.function(&source.0, &source.1)
    }

    /// Returns the matched function entry count (`> 0`) for LLVM
    /// `!"function_entry_count"` metadata.
    #[must_use]
    pub fn entry_count(&self, source: &(String, String)) -> Option<u64> {
        let count = self.function(source)?.call_count;
        (count > 0).then_some(count)
    }

    /// Classifies `(module, name)` into `Hot`, `Cold`, or `Normal` placement.
    ///
    /// Functions whose profile entry was rejected (e.g. `StaleBodyHash` or
    /// `AmbiguousIdentity`) always receive [`HotnessTier::Normal`].
    #[must_use]
    pub fn hotness_tier(&self, source: &(String, String)) -> HotnessTier {
        if !self.has_usable_entries() || self.rejected_sources.contains(source) {
            return HotnessTier::Normal;
        }
        if let Some(entry) = self.function(source) {
            let calls = entry.call_count;
            if calls >= 16 && (calls.saturating_mul(10) >= self.max_call_count || calls >= 100) {
                return HotnessTier::Hot;
            }
            if calls == 0
                || (self.max_call_count >= 100 && calls.saturating_mul(100) < self.max_call_count)
            {
                return HotnessTier::Cold;
            }
            return HotnessTier::Normal;
        }
        // Function was never called during a valid matching training run;
        // keep entrypoints (`main`) normal while placing unexecuted helpers cold.
        if self.max_call_count >= 16 && source.1 != "main" {
            HotnessTier::Cold
        } else {
            HotnessTier::Normal
        }
    }

    /// Returns scaled `(taken, not_taken)` LLVM `branch_weights` for `site`.
    #[must_use]
    pub fn branch_weights(&self, source: &(String, String), site: u32) -> Option<(u32, u32)> {
        let counts = self.validated.branch_counts(&source.0, &source.1, site)?;
        scale_pair_u32(counts.taken, counts.not_taken)
    }

    /// Returns scaled `(arm_hit, remaining_arms)` LLVM `branch_weights` for
    /// one sequential ADT/pattern match test at `match_site`, arm `arm_idx`.
    #[must_use]
    pub fn match_arm_branch_weights(
        &self,
        source: &(String, String),
        match_site: u32,
        arm_idx: u32,
    ) -> Option<(u32, u32)> {
        let cases = self
            .validated
            .adt_case_counts(&source.0, &source.1, match_site)?;
        let hit = cases.get(&arm_idx).copied().unwrap_or(0);
        let rest: u64 = cases
            .iter()
            .filter(|&(&k, _)| k > arm_idx)
            .map(|(_, &v)| v)
            .fold(0u64, u64::saturating_add);
        scale_pair_u32(hit, rest)
    }

    /// Computes LLVM `switch` `branch_weights` (`[default=0, member_0, ...]`)
    /// for a mutual tail-call trampoline dispatcher.
    #[must_use]
    pub fn scc_switch_weights(
        &self,
        scc: &TailScc,
        specialized: &SpecializedProgram,
    ) -> Option<Vec<u32>> {
        if !self.has_usable_entries() {
            return None;
        }
        let mut raw = Vec::with_capacity(scc.members.len() + 1);
        // Default branch leads to `unreachable` (`scc.trap`).
        raw.push(0u64);
        let mut any_nonzero = false;
        for sym in &scc.members {
            let calls = specialized
                .definitions
                .get(sym)
                .and_then(|def| self.entry_count(&def.source))
                .unwrap_or(0);
            if calls > 0 {
                any_nonzero = true;
            }
            raw.push(calls);
        }
        if !any_nonzero {
            return None;
        }
        Some(scale_slice_u32(&raw))
    }

    /// Formats a deterministic JSON traceability summary for `exports.json`.
    #[must_use]
    pub fn summary_json(&self) -> serde_json::Value {
        let stale = self.validated.stale_count();
        let incompatible = self
            .validated
            .count_kind(ProfileDiagnosticKind::IncompatibleSchema);
        let ambiguous = self
            .validated
            .count_kind(ProfileDiagnosticKind::AmbiguousIdentity);
        let corrupt = self
            .validated
            .count_kind(ProfileDiagnosticKind::CorruptPayload);
        let unmatched = self
            .validated
            .count_kind(ProfileDiagnosticKind::UnmatchedFunction);
        serde_json::json!({
            "digest_sha256": self.validated.digest_sha256,
            "has_usable_entries": self.has_usable_entries(),
            "matched_functions": self.validated.matched_count(),
            "stale_entries": stale,
            "incompatible_schema": incompatible,
            "ambiguous_identities": ambiguous,
            "corrupt_payload": corrupt,
            "unmatched_functions": unmatched,
            "max_call_count": self.max_call_count,
        })
    }
}

/// Formats LLVM function attributes (`inline` hint + optional `hot`/`cold` +
/// `nounwind`) and optional `!prof !N` entry-count attachment for a definition.
#[must_use]
pub(super) fn fn_header_suffix(
    mw: &mut ModuleWriter,
    profile: Option<&CodegenProfile>,
    source: &(String, String),
    mode: DefMode,
    hint: Option<InlineHint>,
) -> String {
    let mut out = String::new();
    match hint {
        Some(InlineHint::Always) => out.push_str(" alwaysinline"),
        Some(InlineHint::Prefer) => out.push_str(" inlinehint"),
        Some(InlineHint::Never) => out.push_str(" noinline"),
        None => {}
    }
    let is_budget_fallback = matches!(
        mode,
        DefMode::Fallback(FallbackReason::ProfileBudgetFallback)
    );
    if is_budget_fallback {
        out.push_str(" cold");
    } else if let Some(prof) = profile {
        match prof.hotness_tier(source) {
            HotnessTier::Hot => out.push_str(" hot"),
            HotnessTier::Cold => out.push_str(" cold"),
            HotnessTier::Normal => {}
        }
    }
    out.push_str(" nounwind");
    if !is_budget_fallback && let Some(count) = profile.and_then(|p| p.entry_count(source)) {
        let id = mw.register_prof_entry_count(count);
        let _ = write!(out, " !prof !{id}");
    }
    out
}

/// Formats an optional `, !prof !N` suffix for an SCC trampoline `switch`.
#[must_use]
pub(super) fn scc_switch_prof_suffix(
    mw: &mut ModuleWriter,
    profile: Option<&CodegenProfile>,
    scc: &TailScc,
    specialized: &SpecializedProgram,
) -> String {
    let Some(weights) = profile.and_then(|p| p.scc_switch_weights(scc, specialized)) else {
        return String::new();
    };
    let id = mw.register_prof_branch_weights(&weights);
    format!(", !prof !{id}")
}

/// Scales two `u64` counters into LLVM `i32` (`u32 <= i32::MAX`) branch weights
/// while preserving ratios and non-zero edges.
fn scale_pair_u32(a: u64, b: u64) -> Option<(u32, u32)> {
    if a == 0 && b == 0 {
        return None;
    }
    let scaled = scale_slice_u32(&[a, b]);
    Some((scaled[0], scaled[1]))
}

fn scale_slice_u32(values: &[u64]) -> Vec<u32> {
    let max_val = values.iter().copied().max().unwrap_or(0);
    let max_i32 = i32::MAX.cast_unsigned();
    let cap = u64::from(max_i32);
    let mut shift = 0u32;
    while (max_val >> shift) > cap && shift < 63 {
        shift += 1;
    }
    values
        .iter()
        .map(|&v| {
            if v == 0 {
                0
            } else {
                let s = (v >> shift).max(1);
                u32::try_from(s).unwrap_or(max_i32)
            }
        })
        .collect()
}

impl<'a> FnLower<'a> {
    /// Attaches active VM profile metadata for the function currently being lowered.
    pub(super) fn set_profile_context(
        &mut self,
        vm_profile: Option<&'a CodegenProfile>,
        source: (String, String),
    ) {
        self.vm_profile = vm_profile;
        self.current_source = Some(source);
        self.next_branch_site = 0;
        self.next_match_site = 0;
    }

    /// Consumes the next sequential IR branch site (`if` / `while` / `ControlLoop`)
    /// and returns `", !prof !N"` when the validated VM profile supplies branch weights.
    pub(super) fn branch_prof_suffix(&mut self) -> String {
        let site = self.next_branch_site;
        self.next_branch_site = self.next_branch_site.saturating_add(1);
        let Some(prof) = self.vm_profile else {
            return String::new();
        };
        let Some(source) = self.current_source.as_ref() else {
            return String::new();
        };
        let Some((taken, not_taken)) = prof.branch_weights(source, site) else {
            return String::new();
        };
        let id = self.mw.register_prof_branch_weights(&[taken, not_taken]);
        format!(", !prof !{id}")
    }

    /// Consumes and returns the next sequential IR `match` site index.
    pub(super) fn next_match_site(&mut self) -> u32 {
        let site = self.next_match_site;
        self.next_match_site = self.next_match_site.saturating_add(1);
        site
    }

    /// Emits a conditional `br i1` carrying optional `!prof` `branch_weights`.
    pub(super) fn emit_cond_br(&mut self, cond: &str, then_lbl: &str, else_lbl: &str) {
        let prof = self.branch_prof_suffix();
        self.fw.emit_term(&format!(
            "br i1 {cond}, label %{then_lbl}, label %{else_lbl}{prof}"
        ));
    }

    /// Emits a pattern-match `br i1` carrying optional `!prof` ADT arm weights.
    pub(super) fn emit_match_br(
        &mut self,
        cond: &str,
        ok_lbl: &str,
        fail_lbl: &str,
        match_arm: Option<(u32, u32)>,
    ) {
        let prof = match match_arm {
            Some((site, arm_idx)) => self.match_arm_prof_suffix(site, arm_idx),
            None => String::new(),
        };
        self.fw.emit_term(&format!(
            "br i1 {cond}, label %{ok_lbl}, label %{fail_lbl}{prof}"
        ));
    }

    fn match_arm_prof_suffix(&mut self, match_site: u32, arm_idx: u32) -> String {
        let Some(prof) = self.vm_profile else {
            return String::new();
        };
        let Some(source) = self.current_source.as_ref() else {
            return String::new();
        };
        let Some((hit, rest)) = prof.match_arm_branch_weights(source, match_site, arm_idx) else {
            return String::new();
        };
        let id = self.mw.register_prof_branch_weights(&[hit, rest]);
        format!(", !prof !{id}")
    }
}
