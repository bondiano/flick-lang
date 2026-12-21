//! Core [`KernelHeap`] abstraction implemented by Reference [`Heap`] and
//! Engine [`FlatHeap`].

use std::fmt;

use flick_vm_core::{DefectSpec, Error, Stats};

use crate::evidence::OwnerEvidence;
use crate::value::{KernelCause, KernelLazyStep, KernelValue};

pub type HVal<H> = <H as KernelHeap>::Val;
pub type HId<H> = <H as KernelHeap>::Id;
pub type HCause<H> = <H as KernelHeap>::Cause;

/// Borrowed cause reason independent of Reference `Value` or Engine `FlatVal`.
#[derive(Clone, Copy, Debug)]
pub enum KernelReason<'a, V> {
    Fail(&'a V),
    Die(&'a V),
    Interrupt { fiber_id: Option<usize> },
}

/// Core heap operations: values, RC, causes, cells, arenas, and lazy thunks.
pub trait KernelHeap: Sized {
    type Id: Copy + Eq + Ord + fmt::Debug;
    type Val: KernelValue<Id = Self::Id>;
    type Cause: KernelCause<Id = Self::Id>;

    fn k_identity(&self) -> usize;
    fn k_stats(&self) -> Stats;
    fn k_byte_limit(&self) -> Option<usize>;
    fn k_set_byte_limit(&mut self, limit: Option<usize>);
    fn k_is_byte_limit_exceeded(&self) -> bool;
    fn k_clear_byte_limit_exceeded(&mut self);
    fn k_dup(&mut self, val: &Self::Val) -> Result<Self::Val, Error>;
    fn k_dup_id(&mut self, id: Self::Id) -> Result<Self::Val, Error>;
    fn k_drop(&mut self, val: Self::Val) -> Result<(), Error>;
    fn k_drop_values(&mut self, values: Vec<Self::Val>) -> Result<(), Error>;

    fn k_from_float(&mut self, f: f64) -> Self::Val;
    fn k_as_float(&self, val: &Self::Val) -> Result<f64, Error>;
    fn k_alloc_string(&mut self, text: String) -> Self::Val;

    fn k_construct(&mut self, tag: &str, fields: Vec<Self::Val>) -> Result<Self::Val, Error>;
    fn k_construct_tuple(&mut self, fields: Vec<Self::Val>) -> Result<Self::Val, Error>;
    fn k_construct_option(&mut self, val: Option<Self::Val>) -> Result<Self::Val, Error>;
    fn k_extract_opt(&mut self, opt: Self::Val) -> Result<Option<Self::Val>, Error>;
    fn k_peek_option(&mut self, val: &Self::Val) -> Result<Option<Self::Val>, Error>;
    fn k_unpack_result(&mut self, val: &Self::Val) -> Result<Result<Self::Val, Self::Val>, Error>;
    fn k_project(&mut self, val: &Self::Val, index: usize) -> Result<Self::Val, Error>;
    fn k_admit_ordinary(&self, val: &Self::Val) -> Result<(), Error>;

    fn k_list_view(&self, val: &Self::Val) -> Result<(Self::Id, usize, usize), Error>;
    fn k_alloc_list_slice(
        &mut self,
        backing: Self::Id,
        offset: usize,
        len: usize,
    ) -> Result<Self::Val, Error>;
    fn k_clone_list(&mut self, list: &Self::Val) -> Result<Vec<Self::Val>, Error>;
    fn k_record_bool_field(&self, val: &Self::Val, name: &str) -> bool;
    fn k_decode_fiber_float(&self, val: &Self::Val) -> Result<u64, Error>;

    fn k_pack_owner(&mut self, execution: usize, index: usize) -> Self::Val;
    fn k_verify_owner(
        &self,
        execution: usize,
        owner_count: usize,
        val: &Self::Val,
    ) -> Result<usize, Error>;
    fn k_decode_owner_evidence(&self, val: &Self::Val) -> Result<Option<OwnerEvidence>, Error>;
    fn k_owner_evidence_value(&mut self, ev: OwnerEvidence) -> Self::Val;

    // Causes & Defects
    fn k_alloc_defect(&mut self, spec: DefectSpec) -> Self::Val;
    fn k_cause(
        &mut self,
        reasons: &[KernelReason<'_, Self::Val>],
        fuel: &mut u64,
    ) -> Result<Self::Cause, Error>;
    fn k_dup_cause(&mut self, cause: &Self::Cause) -> Result<Self::Cause, Error>;
    fn k_dup_cause_id(&mut self, id: Self::Id) -> Result<Self::Cause, Error>;
    fn k_drop_cause(&mut self, cause: Self::Cause) -> Result<(), Error>;
    fn k_cause_to_val(&self, cause: Self::Cause) -> Self::Val;
    fn k_dup_cause_as_val(&mut self, cause: &Self::Cause) -> Result<Self::Val, Error>;
    fn k_val_to_cause(&self, val: Self::Val) -> Result<Self::Cause, Error>;
    fn k_cause_has_die(&self, cause: &Self::Cause) -> Result<bool, Error>;
    fn k_cause_has_interrupt(&self, cause: &Self::Cause) -> Result<bool, Error>;
    fn k_cause_has_interrupts_only(&self, cause: &Self::Cause) -> Result<bool, Error>;
    fn k_cause_single_fail(&mut self, cause: &Self::Cause) -> Result<Option<Self::Val>, Error>;
    fn k_cause_first_fail(
        &mut self,
        cause: &Self::Cause,
        fuel: &mut u64,
    ) -> Result<Option<Self::Val>, Error>;
    fn k_cause_error(&self, cause: &Self::Cause) -> Result<Error, Error>;
    fn k_elect_failure(
        &mut self,
        cause: &Self::Cause,
        fuel: &mut u64,
    ) -> Result<Option<Self::Cause>, Error>;
    fn k_join_causes(
        &mut self,
        left: &Self::Cause,
        right: &Self::Cause,
        fuel: &mut u64,
    ) -> Result<Self::Cause, Error>;
    fn k_concat_causes(
        &mut self,
        left: &Self::Cause,
        right: &Self::Cause,
        fuel: &mut u64,
    ) -> Result<Self::Cause, Error>;
    fn k_fails_to_dies_cause(
        &mut self,
        cause: &Self::Cause,
        fuel: &mut u64,
    ) -> Result<Self::Cause, Error>;
    fn k_without_interrupts_cause(
        &mut self,
        cause: &Self::Cause,
        fuel: &mut u64,
    ) -> Result<Option<Self::Cause>, Error>;
    fn k_strip_fail_and_add_interrupt(
        &mut self,
        prev: Option<&Self::Cause>,
        fiber_id: Option<usize>,
        fuel: &mut u64,
    ) -> Result<Self::Cause, Error>;
    fn k_first_defect_message(&self, cause_id: Self::Id) -> Result<Option<String>, Error>;
    fn k_raised_defect(&self, cause: &Self::Cause) -> Result<Option<bool>, Error>;

    // Cells & Arenas
    fn k_alloc_arena(&mut self, execution: usize) -> (Self::Id, Self::Val, Self::Val);
    fn k_arena_push(
        &mut self,
        execution: usize,
        arena_val: &Self::Val,
        item: Self::Val,
    ) -> Result<Self::Val, Result<DefectSpec, Error>>;
    fn k_arena_get(
        &mut self,
        execution: usize,
        view_val: &Self::Val,
    ) -> Result<Self::Val, Result<DefectSpec, Error>>;
    fn k_arena_close(
        &mut self,
        arena_root: &Self::Val,
        detached: &mut Vec<Self::Val>,
    ) -> Result<(), Error>;
    /// Returns the slots `owner` holds in the pool whose first slot is `slot`.
    fn k_pool_reclaim(&mut self, slot: &Self::Val, owner: usize) -> Result<(), Error>;
    fn k_alloc_cell(&mut self, execution: usize, contents: Self::Val) -> (Self::Val, Self::Val);
    fn k_cell_read(&mut self, execution: usize, val: &Self::Val) -> Result<Self::Val, Error>;
    fn k_cell_write(
        &mut self,
        execution: usize,
        val: &Self::Val,
        replacement: Self::Val,
    ) -> Result<Self::Val, Error>;
    fn k_cell_same(&self, execution: usize, l: &Self::Val, r: &Self::Val) -> Result<bool, Error>;
    fn k_apply_modify_pair(
        &mut self,
        execution: usize,
        cell_id: Self::Id,
        pair_val: Self::Val,
    ) -> Result<Self::Val, Error>;
    fn k_detach_cell(
        &mut self,
        root: &Self::Val,
        detached: &mut Vec<Self::Val>,
    ) -> Result<bool, Error>;
    fn k_detach_var(
        &mut self,
        root: &Self::Val,
        detached: &mut Vec<Self::Val>,
    ) -> Result<(), Error>;

    // Lazy thunks
    fn k_alloc_lazy(
        &mut self,
        execution: usize,
        local_owner: Option<usize>,
        task: Self::Val,
    ) -> (Self::Val, Self::Val);
    fn k_force_lazy_step(
        &mut self,
        execution: usize,
        handle_val: &Self::Val,
        active_fiber: usize,
        has_reset_frame: bool,
    ) -> Result<(Self::Id, usize, KernelLazyStep<Self::Val, Self::Cause>), Error>;
    fn k_complete_lazy_ok(
        &mut self,
        execution: usize,
        lazy_id: Self::Id,
        cached: Self::Val,
    ) -> Result<Option<Self::Val>, Error>;
    fn k_complete_lazy_cause(
        &mut self,
        execution: usize,
        lazy_id: Self::Id,
        cause: Self::Cause,
    ) -> Result<Option<Self::Val>, Error>;
    fn k_handoff_lazy(
        &mut self,
        execution: usize,
        lazy_id: Self::Id,
        next_fiber: usize,
    ) -> Result<Option<(usize, Self::Val)>, Error>;
    fn k_reset_lazy_pending(&mut self, execution: usize, lazy_id: Self::Id) -> Result<(), Error>;
    fn k_detach_lazy(
        &mut self,
        root: &Self::Val,
        detached: &mut Vec<Self::Val>,
    ) -> Result<(), Error>;
}
