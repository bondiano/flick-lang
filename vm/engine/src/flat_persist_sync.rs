//! Incremental synchronization between a stepped Engine [`FlatHeap`] and
//! caller-owned persistent state on a cold [`Heap`].

use std::collections::HashMap;
use std::mem;
use std::sync::Arc;

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use flick_vm_core::ClosureParts;
use flick_vm_core::flat::OBJ_SERVICE_TAG;
use flick_vm_core::flat::cold::{ColdObject, FlatLazyState};
use flick_vm_core::flat::{
    FlatCause, FlatHeap, FlatVal, MarshalInState, MarshalOutState, OBJ_ARENA, OBJ_CELL, OBJ_LAZY,
    export_value, import_value, word0_kind, word1_aux_id,
};
use flick_vm_core::ref_collection::RefSchedule;
use flick_vm_core::{ArenaHandle, CauseToken, Data, Error, Heap, LazyState, ObjectId, Value};
use flick_vm_kernel::value::KernelOutcome;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use flick_vm_stdlib::HostServices;
use flick_vm_stdlib::session_types::SessionPersistentState;

use super::machine::{GlobalState, Machine};
use super::opcode::Prepared;

#[derive(Debug, Clone, PartialEq, Eq)]
enum ColdSig {
    Scalar(u64),
    Obj(ObjectId, usize),
    Other,
}

fn cold_sig(v: &Value) -> ColdSig {
    match v {
        Value::Unit => ColdSig::Scalar(0),
        Value::Bool(b) => ColdSig::Scalar(1 + u64::from(*b)),
        Value::Int(n) => ColdSig::Scalar(u64::from((*n).cast_unsigned())),
        Value::Int64(n) => ColdSig::Scalar((*n).cast_unsigned()),
        Value::Object(_) => ColdSig::Obj(v.object_id().expect("object id"), 0),
        Value::Cell(handle) => ColdSig::Obj(handle.id(), handle.execution()),
        Value::Lazy(handle) => ColdSig::Obj(handle.id(), handle.execution()),
        _ => ColdSig::Other,
    }
}

/// Keep identity mappings for callbacks retained by the host. Mutable
/// objects have a private cold owner until their last host alias disappears.
pub(super) fn remember_host_roots(
    flat: &FlatHeap,
    out_st: &mut MarshalOutState,
    host_cold_owned: &mut Vec<Value>,
    host_cold_reverse: &mut HashMap<ObjectId, (u8, FlatVal)>,
) {
    for (oid, fv) in out_st.reverse_seen.drain() {
        if let Ok(ptr) = flat.check_ptr(fv) {
            let kind = word0_kind(flat.word0(ptr));
            if matches!(kind, OBJ_CELL | OBJ_ARENA | OBJ_LAZY | OBJ_SERVICE_TAG) {
                host_cold_reverse.insert(oid, (kind, fv));
            }
        }
    }
    host_cold_owned.extend(out_st.owned_slots.drain().map(|(_, v)| v));
}

pub(crate) fn drop_flat_persistent_roots(machine: &mut Machine<'_, '_>) {
    let mut vals = Vec::new();
    for state in mem::take(&mut machine.globals) {
        if let GlobalState::Ready(fv) = state {
            vals.push(fv);
        }
    }
    machine.heap.detach_exported_refs(&machine.cells, &mut vals);
    vals.extend(mem::take(&mut machine.cells));
    vals.extend(mem::take(&mut machine.lazies));
    let _ = machine.heap.drop_values(vals);
}

pub(crate) fn drop_flat_outcome(heap: &mut FlatHeap, outcome: KernelOutcome<FlatVal, FlatCause>) {
    match outcome {
        KernelOutcome::Returned(v) | KernelOutcome::Raised(v) => {
            let _ = heap.drop_val(v);
        }
        KernelOutcome::Failed(c) => {
            let _ = heap.drop_cause(c);
        }
        KernelOutcome::Fault(_) => {}
    }
}

/// Synchronizes persistent globals, cells, and lazies between a stepped
/// Engine [`FlatHeap`] and caller-owned cold [`Heap`].
#[derive(Default)]
pub(crate) struct PersistSync {
    cold_to_flat: HashMap<ObjectId, FlatVal>,
    flat_to_cold_rep: HashMap<u32, Value>,
    global_sigs: flick_vm_core::IdMap<ColdSig>,
    global_flat_bits: flick_vm_core::IdMap<u64>,
    synced_cells: usize,
    ref_schedule: RefSchedule,
    suspended_refs: Vec<Arc<()>>,
    synced_lazies: usize,
}

mod refs;

impl PersistSync {
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    pub(crate) fn build_in_state(&self, flat: &FlatHeap) -> MarshalInState {
        let mut st = MarshalInState::default();
        for (&oid, &fv) in &self.cold_to_flat {
            if !fv.is_ptr() || flat.check_ptr(fv).is_ok() {
                st.seen.insert(oid, fv);
            }
        }
        st
    }

    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    #[expect(
        clippy::too_many_arguments,
        reason = "cross-heap HTTP handler relinking between session, flat, and host cold heaps"
    )]
    pub(crate) fn relink_host_handlers(
        &self,
        session_heap: &Heap,
        flat: &mut FlatHeap,
        host_services: &mut HostServices,
        host_cold_heap: Option<&mut Heap>,
        host_cold_owned: &mut Vec<Value>,
        host_cold_reverse: &mut HashMap<ObjectId, (u8, FlatVal)>,
        relinks: &[(ClosureParts, Value)],
    ) -> Result<(), Error> {
        let Some(cold) = host_cold_heap else {
            let mut empty = Heap::new();
            return host_services.relink_http_handlers(&mut empty, &[]);
        };
        if relinks.is_empty() {
            return host_services.relink_http_handlers(cold, &[]);
        }
        let mut in_st = self.build_in_state(flat);
        let mut out_st = MarshalOutState::default();
        let mut cold_relinks = Vec::with_capacity(relinks.len());
        for ((old_code, old_caps), new_val) in relinks {
            let mut cold_caps = Vec::with_capacity(old_caps.len());
            for cap in old_caps {
                let fv = import_value(session_heap, flat, cap, &mut in_st)?;
                let cv = export_value(flat, cold, fv, &mut out_st);
                let _ = flat.drop_val(fv);
                cold_caps.push(cv?);
            }
            let flat_new = import_value(session_heap, flat, new_val, &mut in_st)?;
            let cold_new = export_value(flat, cold, flat_new, &mut out_st);
            let _ = flat.drop_val(flat_new);
            cold_relinks.push(((*old_code, cold_caps), cold_new?));
        }
        remember_host_roots(flat, &mut out_st, host_cold_owned, host_cold_reverse);
        let res = host_services.relink_http_handlers(cold, &cold_relinks);
        for ((_, caps), new_cv) in cold_relinks {
            let _ = cold.drop_values(caps);
            let _ = cold.drop_value(new_cv);
        }
        res
    }

    pub(crate) fn sync_in_machine(
        &mut self,
        cold: &Heap,
        machine: &mut Machine<'_, '_>,
        persistent: &SessionPersistentState,
    ) -> Result<(), Error> {
        self.resume_refs(machine, persistent)?;
        self.sync_in(
            cold,
            machine.heap,
            machine.image,
            &mut machine.globals,
            &mut machine.cells,
            &mut machine.lazies,
            persistent,
        )?;
        machine.shared_cells = self.synced_cells;
        Ok(())
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "syncs persistent state onto flat heap"
    )]
    pub(crate) fn sync_in(
        &mut self,
        cold: &Heap,
        flat: &mut FlatHeap,
        image: &Prepared,
        globals: &mut Vec<GlobalState>,
        cells: &mut Vec<FlatVal>,
        lazies: &mut Vec<FlatVal>,
        persistent: &SessionPersistentState,
    ) -> Result<(), Error> {
        globals.resize_with(image.globals.len(), || GlobalState::Empty);
        let mut in_st = MarshalInState::default();
        // Imported payloads can disappear between slices, even when their
        // containing cell survives. Discard stale generations before reuse.
        self.cold_to_flat.retain(|&id, _| cold.object(id).is_ok());
        for (&cid, &fv) in &self.cold_to_flat {
            in_st.seen.insert(cid, fv);
        }
        // a view holds no count, so the arena of a static area comes before it
        while self.synced_cells < persistent.cells.len() {
            let cold_val = &persistent.cells[self.synced_cells];
            let fv = import_value(cold, flat, cold_val, &mut in_st)?;
            if fv.is_ptr()
                && let Ok(ptr) = flat.check_ptr(fv)
            {
                self.flat_to_cold_rep
                    .entry(ptr)
                    .or_insert_with(|| cold_val.representation());
            }
            cells.push(fv);
            self.synced_cells += 1;
        }
        for (idx, name) in image.global_names.iter().enumerate() {
            match persistent.globals.get(name) {
                Some(cold_val) => {
                    let sig = cold_sig(cold_val);
                    if self.global_sigs.get(&idx) != Some(&sig) {
                        let fv = import_value(cold, flat, cold_val, &mut in_st)?;
                        let bits = fv.raw();
                        let prev = mem::replace(&mut globals[idx], GlobalState::Ready(fv));
                        if let GlobalState::Ready(old_fv) = prev {
                            flat.drop_val(old_fv)?;
                        }
                        self.global_sigs.insert(idx, sig);
                        self.global_flat_bits.insert(idx, bits);
                    }
                }
                None => {
                    if self.global_sigs.remove(&idx).is_some()
                        && let GlobalState::Ready(old_fv) =
                            mem::replace(&mut globals[idx], GlobalState::Empty)
                    {
                        self.global_flat_bits.remove(&idx);
                        flat.drop_val(old_fv)?;
                    }
                }
            }
        }
        while self.synced_lazies < persistent.lazies.len() {
            let cold_val = &persistent.lazies[self.synced_lazies];
            let fv = import_value(cold, flat, cold_val, &mut in_st)?;
            if fv.is_ptr()
                && let Ok(ptr) = flat.check_ptr(fv)
            {
                self.flat_to_cold_rep
                    .entry(ptr)
                    .or_insert_with(|| cold_val.representation());
            }
            lazies.push(fv);
            self.synced_lazies += 1;
        }
        for (cid, fv) in in_st.seen {
            self.cold_to_flat.entry(cid).or_insert(fv);
        }
        Ok(())
    }

    pub(crate) fn sync_out_machine(
        &mut self,
        cold: &mut Heap,
        machine: &mut Machine<'_, '_>,
        persistent: &mut SessionPersistentState,
    ) -> Result<(), Error> {
        let res = self.sync_out(
            machine.heap,
            cold,
            machine.image,
            &machine.globals,
            &machine.cells,
            &machine.lazies,
            persistent,
        );
        persistent.native_ffi.extend(&machine.native_ffi);
        res?;
        self.collect_synced_refs(cold, machine, persistent)
    }

    pub(crate) fn build_out_state(&self, cold: &Heap) -> MarshalOutState {
        let mut out_st = MarshalOutState::default();
        for (&ptr, cold_rep) in &self.flat_to_cold_rep {
            if let Some(cid) = cold_rep.object_id()
                && let Ok(obj) = cold.object(cid)
            {
                match obj.data {
                    Data::Cell { execution, .. } => {
                        out_st.seen.insert(ptr, cold.ref_alias(cid, execution));
                        continue;
                    }
                    Data::Lazy { execution, .. } => {
                        out_st.seen.insert(ptr, Heap::lazy_handle(cid, execution));
                        continue;
                    }
                    Data::Arena { execution, .. } => {
                        let handle = ArenaHandle::from_raw(cid, execution);
                        out_st.seen.insert(ptr, Value::Arena(handle));
                        continue;
                    }
                    _ => {}
                }
            }
            out_st.seen.insert(ptr, cold_rep.representation());
        }
        out_st
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "syncs persistent state to cold heap"
    )]
    pub(crate) fn sync_out(
        &mut self,
        flat: &FlatHeap,
        cold: &mut Heap,
        image: &Prepared,
        globals: &[GlobalState],
        cells: &[FlatVal],
        lazies: &[FlatVal],
        persistent: &mut SessionPersistentState,
    ) -> Result<(), Error> {
        let mut out_st = self.build_out_state(cold);
        for &fv in cells.get(self.synced_cells..).unwrap_or(&[]) {
            let exported = export_value(flat, cold, fv, &mut out_st)?;
            let cold_val = fv
                .ptr_word_idx()
                .and_then(|ptr| out_st.owned_slots.remove(&ptr))
                .unwrap_or(exported);
            if fv.is_ptr()
                && let Ok(ptr) = flat.check_ptr(fv)
            {
                self.flat_to_cold_rep
                    .entry(ptr)
                    .or_insert_with(|| cold_val.representation());
                if let Some(cid) = cold_val.object_id() {
                    self.cold_to_flat.entry(cid).or_insert(fv);
                }
            }
            persistent.cells.push(cold_val);
            self.synced_cells += 1;
        }
        for &fv in lazies.get(self.synced_lazies..).unwrap_or(&[]) {
            let exported = export_value(flat, cold, fv, &mut out_st)?;
            let cold_val = fv
                .ptr_word_idx()
                .and_then(|ptr| out_st.owned_slots.remove(&ptr))
                .unwrap_or(exported);
            if fv.is_ptr()
                && let Ok(ptr) = flat.check_ptr(fv)
            {
                self.flat_to_cold_rep
                    .entry(ptr)
                    .or_insert_with(|| cold_val.representation());
                if let Some(cid) = cold_val.object_id() {
                    self.cold_to_flat.entry(cid).or_insert(fv);
                }
            }
            persistent.lazies.push(cold_val);
            self.synced_lazies += 1;
        }
        for (&ptr, cold_rep) in &self.flat_to_cold_rep {
            let Some(cid) = cold_rep.object_id() else {
                continue;
            };
            if !matches!(word0_kind(flat.word0(ptr)), OBJ_CELL | OBJ_LAZY | OBJ_ARENA) {
                continue;
            }
            match flat.cold_get(word1_aux_id(flat.word1(ptr))) {
                Some(ColdObject::Cell { contents, .. }) => {
                    let new_c = contents
                        .map(|fv| export_value(flat, cold, fv, &mut out_st))
                        .transpose()?;
                    if let Ok(obj) = cold.object_mut(cid)
                        && let Data::Cell { contents: dst, .. } = &mut obj.data
                    {
                        if let Some(old) = mem::replace(dst, new_c) {
                            cold.drop_value(old)?;
                        }
                    } else if let Some(unused) = new_c {
                        cold.drop_value(unused)?;
                    }
                }
                // the storage of a static area; it holds no other values
                Some(ColdObject::Arena { block, .. }) => {
                    if let Data::Arena { block: dst, .. } = &mut cold.object_mut(cid)?.data {
                        dst.clone_from(block);
                    }
                }
                Some(ColdObject::Lazy { state, .. }) => {
                    let new_st = export_lazy_state(flat, cold, state.as_ref(), &mut out_st)?;
                    if let Ok(obj) = cold.object_mut(cid)
                        && let Data::Lazy { state: dst, .. } = &mut obj.data
                    {
                        let old = mem::replace(dst, new_st);
                        drop_cold_lazy_state(cold, old)?;
                    } else {
                        drop_cold_lazy_state(cold, new_st)?;
                    }
                }
                _ => {}
            }
        }
        for (idx, state) in globals.iter().enumerate() {
            if let GlobalState::Ready(fv) = state {
                let bits = fv.raw();
                if self.global_flat_bits.get(&idx) != Some(&bits) {
                    let cold_val = export_value(flat, cold, *fv, &mut out_st)?;
                    let sig = cold_sig(&cold_val);
                    let name = image.global_names[idx].clone();
                    if let Some(old) = persistent.globals.insert(name, cold_val) {
                        cold.drop_value(old)?;
                    }
                    self.global_flat_bits.insert(idx, bits);
                    self.global_sigs.insert(idx, sig);
                }
            }
        }
        out_st.drain_owned(cold)?;
        Ok(())
    }
}

fn export_lazy_state(
    flat: &FlatHeap,
    cold: &mut Heap,
    st: Option<&FlatLazyState>,
    out_st: &mut MarshalOutState,
) -> Result<Option<LazyState>, Error> {
    let Some(st) = st else {
        return Ok(None);
    };
    Ok(Some(match st {
        FlatLazyState::Pending(v) => LazyState::Pending(export_value(flat, cold, *v, out_st)?),
        FlatLazyState::DoneOk(v) => LazyState::DoneOk(export_value(flat, cold, *v, out_st)?),
        FlatLazyState::DoneCause(v) => {
            let cv = export_value(flat, cold, *v, out_st)?;
            LazyState::DoneCause(CauseToken::from_cause_value(cold, cv)?)
        }
        FlatLazyState::Running { task, owner } => LazyState::Running {
            task: export_value(flat, cold, *task, out_st)?,
            owner: *owner,
        },
        FlatLazyState::RunningLocal { task } => LazyState::RunningLocal {
            task: task
                .map(|t| export_value(flat, cold, t, out_st))
                .transpose()?,
        },
    }))
}

fn drop_cold_lazy_state(cold: &mut Heap, st: Option<LazyState>) -> Result<(), Error> {
    match st {
        None | Some(LazyState::RunningLocal { task: None }) => Ok(()),
        Some(
            LazyState::Pending(v)
            | LazyState::DoneOk(v)
            | LazyState::Running { task: v, .. }
            | LazyState::RunningLocal { task: Some(v) },
        ) => cold.drop_value(v),
        Some(LazyState::DoneCause(c)) => cold.drop_cause(c),
    }
}
