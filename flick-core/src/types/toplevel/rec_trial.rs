//! Snapshot and rollback of non-store checker state for speculative recursive
//! stage passes (`unsigned_rec.rs`).

use crate::types::proofs::ProofTrialMark;
use crate::types::typing::{Range, TypingMark};
use crate::types::{Checker, effects, ownership};

/// Snapshot of non-store checker state for rolling back a failed recursive
/// stage pass. For top-level `rec` groups `local_cx` is `None` because
/// `check_item` starts with a fresh `ItemCx`.
pub(super) struct RecTrialMark {
    diagnostics: usize,
    sites: usize,
    literals: usize,
    signatures: usize,
    equalities: usize,
    sugar: usize,
    recs: usize,
    calls: usize,
    func_refs: usize,
    holes: usize,
    edges: usize,
    wanted: usize,
    given_names: usize,
    evidence: usize,
    steps: u32,
    pending_indices: usize,
    proofs: ProofTrialMark,
    typing: TypingMark,
    local_cx: Option<LocalCxMark>,
}

#[allow(clippy::struct_excessive_bools)]
struct LocalCxMark {
    locals: usize,
    hole_locals: usize,
    tyvars: usize,
    runtime: bool,
    performed: usize,
    stage: effects::Stage,
    subrows: usize,
    widened_rows: usize,
    forced_runtime: usize,
    widened_links: usize,
    operators: usize,
    trusted: bool,
    assumed_pure: usize,
    kept_operands: usize,
    facts: usize,
    index_pending: usize,
    ownership: ownership::State,
    erased_use_ok: bool,
    erased_match_arm: bool,
    region_names: usize,
    region_binders: usize,
    holds: usize,
    scopes: usize,
    provides: usize,
    provided: usize,
    provided_late: usize,
    passed_provided: bool,
    late_owners: usize,
    uses: usize,
    outlives: usize,
    raised: usize,
    tail_calls: usize,
    needs: usize,
    lent: usize,
    rigid_kinds: usize,
    storage_blocks: usize,
    storage_origins: usize,
    signed: usize,
    error_elements: usize,
    deferred: usize,
    held: usize,
}

impl Checker<'_> {
    pub(super) fn mark_rec_trial(&self, local: bool) -> RecTrialMark {
        RecTrialMark {
            diagnostics: self.diagnostics.len(),
            sites: self.sites.len(),
            literals: self.literals.len(),
            signatures: self.signatures.len(),
            equalities: self.equalities.len(),
            sugar: self.sugar.len(),
            recs: self.recs.len(),
            calls: self.calls.len(),
            func_refs: self.func_refs.len(),
            holes: self.holes.len(),
            edges: self.top.edges.len(),
            wanted: self.classes.wanted.len(),
            given_names: self.classes.given_names.len(),
            evidence: self.classes.evidence.len(),
            steps: self.classes.steps,
            pending_indices: self.indices.pending.len(),
            proofs: self.mark_proof_trial(),
            typing: self.typing.mark(),
            local_cx: local.then(|| LocalCxMark {
                locals: self.cx.locals.len(),
                hole_locals: self.cx.hole_locals.len(),
                tyvars: self.cx.tyvars.len(),
                runtime: self.cx.runtime,
                performed: self.cx.performed.len(),
                stage: self.cx.stage.clone(),
                subrows: self.cx.subrows.len(),
                widened_rows: self.cx.widened_rows.len(),
                forced_runtime: self.cx.forced_runtime.len(),
                widened_links: self.cx.widened_links.len(),
                operators: self.cx.operators.len(),
                trusted: self.cx.trusted,
                assumed_pure: self.cx.assumed_pure.len(),
                kept_operands: self.cx.kept_operands.len(),
                facts: self.cx.facts.len(),
                index_pending: self.cx.index.pending.len(),
                ownership: self.cx.ownership.clone(),
                erased_use_ok: self.cx.erased.use_ok,
                erased_match_arm: self.cx.erased.match_arm,
                region_names: self.cx.region_names.len(),
                region_binders: self.cx.region_binders.len(),
                holds: self.cx.regions.holds.len(),
                scopes: self.cx.regions.scopes.len(),
                provides: self.cx.regions.provides.len(),
                provided: self.cx.regions.provided.len(),
                provided_late: self.cx.regions.provided_late.len(),
                passed_provided: self.cx.regions.passed_provided,
                late_owners: self.cx.regions.late_owners.len(),
                uses: self.cx.regions.uses.len(),
                outlives: self.cx.regions.outlives.len(),
                raised: self.cx.regions.raised.len(),
                tail_calls: self.cx.regions.tail_calls.len(),
                needs: self.cx.regions.needs.len(),
                lent: self.cx.regions.lent.len(),
                rigid_kinds: self.cx.regions.rigid_kinds.len(),
                storage_blocks: self.cx.regions.storage_blocks.len(),
                storage_origins: self.cx.regions.storage_origins.len(),
                signed: self.cx.regions.signed.len(),
                error_elements: self.cx.regions.error_elements.len(),
                deferred: self.cx.regions.deferred.len(),
                held: self.cx.regions.held.len(),
            }),
        }
    }

    pub(super) fn rollback_rec_trial(&mut self, mark: RecTrialMark, ranges: &[Range]) {
        self.diagnostics.truncate(mark.diagnostics);
        self.sites.truncate(mark.sites);
        self.literals.truncate(mark.literals);
        self.signatures.truncate(mark.signatures);
        self.equalities.truncate(mark.equalities);
        self.sugar.truncate(mark.sugar);
        self.recs.truncate(mark.recs);
        self.calls.truncate(mark.calls);
        self.func_refs.truncate(mark.func_refs);
        self.holes.truncate(mark.holes);
        self.top.edges.truncate(mark.edges);
        self.classes.wanted.truncate(mark.wanted);
        self.classes.given_names.truncate(mark.given_names);
        self.classes.evidence.truncate(mark.evidence);
        self.classes.steps = mark.steps;
        self.indices.pending.truncate(mark.pending_indices);
        self.rollback_proof_trial(mark.proofs);
        self.typing.rollback(mark.typing, ranges);
        if let Some(cx) = mark.local_cx {
            self.cx.locals.truncate(cx.locals);
            self.cx.hole_locals.truncate(cx.hole_locals);
            self.cx.tyvars.truncate(cx.tyvars);
            self.cx.runtime = cx.runtime;
            self.cx.performed.truncate(cx.performed);
            self.cx.stage = cx.stage;
            self.cx.subrows.truncate(cx.subrows);
            self.cx.widened_rows.truncate(cx.widened_rows);
            self.cx.forced_runtime.truncate(cx.forced_runtime);
            self.cx.widened_links.truncate(cx.widened_links);
            self.cx.operators.truncate(cx.operators);
            self.cx.trusted = cx.trusted;
            self.cx.assumed_pure.truncate(cx.assumed_pure);
            self.cx.kept_operands.truncate(cx.kept_operands);
            self.cx.facts.truncate(cx.facts);
            self.cx.index.pending.truncate(cx.index_pending);
            self.cx.ownership = cx.ownership;
            self.cx.erased.use_ok = cx.erased_use_ok;
            self.cx.erased.match_arm = cx.erased_match_arm;
            self.cx.region_names.truncate(cx.region_names);
            self.cx.region_binders.truncate(cx.region_binders);
            self.cx.regions.holds.truncate(cx.holds);
            self.cx.regions.scopes.truncate(cx.scopes);
            self.cx.regions.provides.truncate(cx.provides);
            self.cx.regions.provided.truncate(cx.provided);
            self.cx.regions.provided_late.truncate(cx.provided_late);
            self.cx.regions.passed_provided = cx.passed_provided;
            self.cx.regions.late_owners.truncate(cx.late_owners);
            self.cx.regions.uses.truncate(cx.uses);
            self.cx.regions.outlives.truncate(cx.outlives);
            self.cx.regions.raised.truncate(cx.raised);
            self.cx.regions.tail_calls.truncate(cx.tail_calls);
            self.cx.regions.needs.truncate(cx.needs);
            self.cx.regions.lent.truncate(cx.lent);
            self.cx.regions.rigid_kinds.truncate(cx.rigid_kinds);
            self.cx.regions.storage_blocks.truncate(cx.storage_blocks);
            self.cx.regions.storage_origins.truncate(cx.storage_origins);
            self.cx.regions.storage_values.retain(|r, _| {
                !ranges
                    .iter()
                    .any(|&(start, end)| r.0 >= start && r.1 <= end)
            });
            self.cx.regions.signed.truncate(cx.signed);
            self.cx.regions.error_elements.truncate(cx.error_elements);
            self.cx.regions.deferred.truncate(cx.deferred);
            self.cx.regions.held.truncate(cx.held);
        }
    }
}
