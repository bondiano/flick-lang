//! Rollback checkpoints for speculative checking passes (such as stage
//! discovery for unsigned recursive functions). Taking a mark is O(1) with no
//! allocations; rollback only runs when a recursive function's inferred stage
//! promotes beyond `Pure`.

use super::{Range, StageKey, Typing};

#[derive(Debug, Clone, Copy)]
pub(in crate::types) struct TypingMark {
    certified: usize,
    wildcards: usize,
    call_sites: usize,
    pending_wire: usize,
    pending_types: usize,
    pending_values: usize,
    #[cfg(not(target_arch = "wasm32"))]
    pending_ir_values: usize,
    #[cfg(not(target_arch = "wasm32"))]
    pending_coercion_targets: usize,
    #[cfg(not(target_arch = "wasm32"))]
    pending_data_lift_targets: usize,
    #[cfg(not(target_arch = "wasm32"))]
    pending_type_args: usize,
    #[cfg(not(target_arch = "wasm32"))]
    pending_con_uses: usize,
    #[cfg(not(target_arch = "wasm32"))]
    pending_ir_local_schemes: usize,
    #[cfg(feature = "ide")]
    pending_fields: usize,
    #[cfg(feature = "ide")]
    pending_refined: usize,
    #[cfg(feature = "ide")]
    pending_result_services: usize,
    pending_labels: usize,
    pending_lifts: usize,
    pending_widened_calls: usize,
    pending_widened_stages: usize,
    pending_widened_at_once: usize,
    pending_pure_impls: usize,
    pending_forced_runtime: usize,
    widened_links: usize,
    pending_owners: usize,
    owner_stack: usize,
    pending_dicts: usize,
    #[cfg(not(target_arch = "wasm32"))]
    pending_local_schemes: usize,
}

fn in_ranges(range: Range, ranges: &[Range]) -> bool {
    ranges
        .iter()
        .any(|&(start, end)| range.0 >= start && range.1 <= end)
}

fn stage_range(key: StageKey) -> Range {
    match key {
        StageKey::Arrow { node, .. } | StageKey::Task { node } => node,
    }
}

impl Typing {
    pub(in crate::types) fn mark(&self) -> TypingMark {
        TypingMark {
            certified: self.certified.len(),
            wildcards: self.wildcards.len(),
            call_sites: self.call_sites.len(),
            pending_wire: self.pending_wire.len(),
            pending_types: self.pending_types.len(),
            pending_values: self.pending_values.len(),
            #[cfg(not(target_arch = "wasm32"))]
            pending_ir_values: self.pending_ir_values.len(),
            #[cfg(not(target_arch = "wasm32"))]
            pending_coercion_targets: self.pending_coercion_targets.len(),
            #[cfg(not(target_arch = "wasm32"))]
            pending_data_lift_targets: self.pending_data_lift_targets.len(),
            #[cfg(not(target_arch = "wasm32"))]
            pending_type_args: self.pending_type_args.len(),
            #[cfg(not(target_arch = "wasm32"))]
            pending_con_uses: self.pending_con_uses.len(),
            #[cfg(not(target_arch = "wasm32"))]
            pending_ir_local_schemes: self.pending_ir_local_schemes.len(),
            #[cfg(feature = "ide")]
            pending_fields: self.pending_fields.len(),
            #[cfg(feature = "ide")]
            pending_refined: self.pending_refined.len(),
            #[cfg(feature = "ide")]
            pending_result_services: self.pending_result_services.len(),
            pending_labels: self.pending_labels.len(),
            pending_lifts: self.pending_lifts.len(),
            pending_widened_calls: self.pending_widened_calls.len(),
            pending_widened_stages: self.pending_widened_stages.len(),
            pending_widened_at_once: self.pending_widened_at_once.len(),
            pending_pure_impls: self.pending_pure_impls.len(),
            pending_forced_runtime: self.pending_forced_runtime.len(),
            widened_links: self.widened_links.len(),
            pending_owners: self.pending_owners.len(),
            owner_stack: self.owner_stack.len(),
            pending_dicts: self.pending_dicts.len(),
            #[cfg(not(target_arch = "wasm32"))]
            pending_local_schemes: self.pending_local_schemes.len(),
        }
    }

    /// Reverts entries appended since `mark` and any `Range`-keyed tables
    /// recorded within `ranges`.
    #[allow(clippy::too_many_lines)]
    pub(in crate::types) fn rollback(&mut self, mark: TypingMark, ranges: &[Range]) {
        self.certified.truncate(mark.certified);
        self.wildcards.truncate(mark.wildcards);
        self.call_sites.truncate(mark.call_sites);
        self.pending_wire.truncate(mark.pending_wire);
        self.pending_types.truncate(mark.pending_types);
        self.pending_values.truncate(mark.pending_values);
        #[cfg(not(target_arch = "wasm32"))]
        {
            self.pending_ir_values.truncate(mark.pending_ir_values);
            self.pending_coercion_targets
                .truncate(mark.pending_coercion_targets);
            self.pending_data_lift_targets
                .truncate(mark.pending_data_lift_targets);
            self.pending_type_args.truncate(mark.pending_type_args);
            self.pending_con_uses.truncate(mark.pending_con_uses);
            self.pending_ir_local_schemes
                .truncate(mark.pending_ir_local_schemes);
            self.pending_local_schemes
                .truncate(mark.pending_local_schemes);
        }
        #[cfg(feature = "ide")]
        {
            self.pending_fields.truncate(mark.pending_fields);
            self.pending_refined.truncate(mark.pending_refined);
            self.pending_result_services
                .truncate(mark.pending_result_services);
        }
        self.pending_labels.truncate(mark.pending_labels);
        self.pending_lifts.truncate(mark.pending_lifts);
        self.pending_widened_calls
            .truncate(mark.pending_widened_calls);
        self.pending_widened_stages
            .truncate(mark.pending_widened_stages);
        self.pending_widened_at_once
            .truncate(mark.pending_widened_at_once);
        self.pending_pure_impls.truncate(mark.pending_pure_impls);
        self.pending_pure_impl_chain
            .retain(|_, idx| *idx < mark.pending_pure_impls);
        self.pending_forced_runtime
            .truncate(mark.pending_forced_runtime);
        self.widened_links.truncate(mark.widened_links);
        self.pending_owners.truncate(mark.pending_owners);
        self.owner_stack.truncate(mark.owner_stack);
        self.pending_dicts.truncate(mark.pending_dicts);

        let drop_range = |r: &Range| !in_ranges(*r, ranges);
        self.names.retain(|r, _| drop_range(r));
        #[cfg(feature = "ide")]
        self.method_dispatch.retain(|r, _| drop_range(r));
        self.mutable_reads.retain(drop_range);
        self.storage_accesses.retain(|r, _| drop_range(r));
        self.storage_spreads.retain(|r, _| drop_range(r));
        self.braced_records.retain(drop_range);
        self.omitted_optional_fields.retain(|r, _| drop_range(r));
        self.storage_blocks.retain(|r, _| drop_range(r));
        self.storage_helpers.retain(|r, _| drop_range(r));
        self.storage_at_once.retain(drop_range);
        self.storage_borrows.retain(|r, _| drop_range(r));
        self.stack_buffers.retain(|r, _| drop_range(r));
        self.packs.retain(|r, _| drop_range(r));
        self.binders.retain(|r, _| drop_range(r));
        self.runtime.retain(drop_range);
        self.sync.retain(drop_range);
        self.gathered.retain(|r, _| drop_range(r));
        self.siblings.retain(|r, _| drop_range(r));
        self.through.retain(|r, _| drop_range(r));
        self.applicative.retain(drop_range);
        self.questions.retain(|r, _| drop_range(r));
        self.builtin_awaits.retain(|r, _| drop_range(r));
        self.builtin_index.retain(|r, _| drop_range(r));
        self.suspends.retain(drop_range);
        self.erased.params.retain(drop_range);
        self.erased.calls.retain(drop_range);
        self.erased.matches.retain(drop_range);
        self.read_lazy.retain(drop_range);
        self.lazy_lets.retain(drop_range);
        self.lazy_sets.retain(drop_range);
        self.sync_generators.retain(drop_range);
        self.stages.retain(|r, _| drop_range(r));
        self.lifts.retain(|r, _| drop_range(r));
        self.data_lifts.retain(|r, _| drop_range(r));
        self.coercions.retain(|r, _| drop_range(r));
        self.hole_body_lifts.retain(|r, _| drop_range(r));
        self.hole_body_data_lifts.retain(|r, _| drop_range(r));
        self.hole_body_coercions.retain(|r, _| drop_range(r));
        self.numeric.retain(|r, _| drop_range(r));
        self.generic_numeric.retain(drop_range);
        self.generic_ordered.retain(drop_range);
        self.generic_eq.retain(drop_range);
        self.list_concat.retain(drop_range);
        self.dead_arms.retain(drop_range);
        self.handled.retain(|r, _| drop_range(r));
        self.provided_ops.retain(|r, _| drop_range(r));
        self.identity_eq.retain(|r, _| drop_range(r));
        self.dicts.retain(|r, _| drop_range(r));
        self.dictionary_constructors.retain(|r, _| drop_range(r));
        self.existential_unpacks.retain(drop_range);
        self.existential_opens.retain(drop_range);
        self.givens.retain(|r, _| drop_range(r));
        self.labels.retain(|r, _| drop_range(r));
        self.wire_codecs.retain(|r, _| drop_range(r));
        #[cfg(feature = "ide")]
        {
            self.types.retain(drop_range);
            self.signature_types.retain(|r, _| drop_range(r));
            self.fields.retain(drop_range);
            self.refined.retain(|r, _| drop_range(r));
            self.result_services.retain(|r, _| drop_range(r));
            self.defers.retain(|r, _| drop_range(r));
        }
        self.type_names.retain(|r, _| drop_range(r));
        self.values.retain(|r, _| drop_range(r));
        self.owners.retain(|r, _| drop_range(r));
        #[cfg(not(target_arch = "wasm32"))]
        self.local_schemes.retain(|r, _| drop_range(r));
        self.owner_entries
            .retain(|k| !in_ranges(stage_range(*k), ranges));
        self.owner_stages
            .retain(|k, _| !in_ranges(stage_range(*k), ranges));
    }
}
