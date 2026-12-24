//! Boundary marshaling helpers between Engine [`FlatHeap`]/[`FlatVal`] and
//! external/cold [`Heap`]/[`Value`]/[`ProgramOutcome`].

use std::collections::BTreeSet;
use std::mem;

use flick_core::ir::memory::Name;
use flick_vm_core::flat::{
    FlatCause, FlatHeap, FlatVal, MarshalInState, MarshalOutState, export_cause, export_value,
    import_value,
};
use flick_vm_core::{CauseToken, Error, Heap, ProgramOutcome, Value};
use flick_vm_kernel::value::KernelOutcome;
use flick_vm_stdlib::session_types::SessionPersistentState;

use super::machine::GlobalState;
use super::opcode::Prepared;

#[must_use]
pub(crate) fn new_flat_heap_like(cold: &Heap) -> FlatHeap {
    let mut flat = FlatHeap::new();
    flat.set_byte_limit(cold.byte_limit());
    flat.set_reuse_enabled(cold.is_reuse_enabled());
    flat.set_record_shape_config(cold.record_shape_config());
    flat.set_drop_budget(cold.drop_budget());
    flat
}

pub(crate) fn import_value_consuming(
    cold: &mut Heap,
    flat: &mut FlatHeap,
    val: Value,
) -> Result<FlatVal, Error> {
    let mut state = MarshalInState::default();
    let res = import_value(cold, flat, &val, &mut state);
    let drop_res = cold.drop_value(val);
    let fv = res?;
    if let Err(err) = drop_res {
        let _ = flat.drop_val(fv);
        return Err(err);
    }
    Ok(fv)
}

pub(crate) fn import_values_consuming(
    cold: &mut Heap,
    flat: &mut FlatHeap,
    values: Vec<Value>,
) -> Result<Vec<FlatVal>, Error> {
    let mut state = MarshalInState::default();
    let mut out = Vec::with_capacity(values.len());
    for v in &values {
        match import_value(cold, flat, v, &mut state) {
            Ok(fv) => out.push(fv),
            Err(err) => {
                let _ = flat.drop_values(out);
                let _ = cold.drop_values(values);
                return Err(err);
            }
        }
    }
    cold.drop_values(values)?;
    Ok(out)
}

pub(crate) fn export_outcome_preserving_error(
    flat: &mut FlatHeap,
    cold: &mut Heap,
    outcome: KernelOutcome<FlatVal, FlatCause>,
) -> ProgramOutcome {
    export_outcome_with_seen(flat, cold, outcome, MarshalOutState::default())
}

pub(crate) fn export_outcome_with_seen(
    flat: &mut FlatHeap,
    cold: &mut Heap,
    outcome: KernelOutcome<FlatVal, FlatCause>,
    mut st: MarshalOutState,
) -> ProgramOutcome {
    let res = match outcome {
        KernelOutcome::Returned(v) => {
            let exported = export_value(flat, cold, v, &mut st);
            let _ = flat.drop_val(v);
            match exported {
                Ok(val) => ProgramOutcome::Returned(val),
                Err(err) => ProgramOutcome::Fault(err),
            }
        }
        KernelOutcome::Raised(v) => {
            let exported = export_value(flat, cold, v, &mut st);
            let _ = flat.drop_val(v);
            match exported {
                Ok(val) => ProgramOutcome::Raised(val),
                Err(err) => ProgramOutcome::Fault(err),
            }
        }
        KernelOutcome::Failed(c) => {
            let exported = export_cause(flat, cold, &c, &mut st);
            let _ = flat.drop_cause(c);
            match exported {
                Ok(cause) => ProgramOutcome::Failed(cause),
                Err(err) => ProgramOutcome::Fault(err),
            }
        }
        KernelOutcome::Fault(e) => ProgramOutcome::Fault(e),
    };
    let _ = st.drain_owned(cold);
    let _ = flat.drain_all_drops();
    res
}

pub(crate) fn flat_eval_cold<T>(
    flat: &mut FlatHeap,
    args: &[FlatVal],
    f: impl FnOnce(&mut Heap, &[Value]) -> Result<T, Error>,
) -> Result<T, Error> {
    let mut cold = Heap::new();
    let mut out_st = MarshalOutState::default();
    let mut cold_args = Vec::with_capacity(args.len());
    for &a in args {
        match export_value(flat, &mut cold, a, &mut out_st) {
            Ok(v) => cold_args.push(v),
            Err(err) => {
                let _ = cold.drop_values(cold_args);
                return Err(err);
            }
        }
    }
    let res = f(&mut cold, &cold_args);
    let _ = cold.drop_values(cold_args);
    let _ = out_st.drain_owned(&mut cold);
    cold.finish()?;
    res
}

pub(crate) fn flat_eval_cold_cause<T>(
    flat: &FlatHeap,
    cause: &FlatCause,
    f: impl FnOnce(&Heap, &CauseToken) -> Result<T, Error>,
) -> Result<T, Error> {
    let mut cold = Heap::new();
    let mut out_st = MarshalOutState::default();
    let cold_cause = export_cause(flat, &mut cold, cause, &mut out_st)?;
    let res = f(&cold, &cold_cause);
    let _ = cold.drop_cause(cold_cause);
    let _ = out_st.drain_owned(&mut cold);
    cold.finish()?;
    res
}

pub(crate) fn flat_eval_cold_to_val(
    flat: &mut FlatHeap,
    args: &[FlatVal],
    f: impl FnOnce(&mut Heap, &[Value]) -> Result<Value, Error>,
) -> Result<FlatVal, Error> {
    let mut cold = Heap::new();
    let mut out_st = MarshalOutState::default();
    // numbers go there and back without memory
    let mut few = [const { Value::Unit }; 4];
    let mut many = Vec::new();
    let cold_args = if let Some(few) = few.get_mut(..args.len()) {
        few
    } else {
        many.resize_with(args.len(), || Value::Unit);
        &mut many
    };
    let exported = (cold_args.iter_mut().zip(args)).try_for_each(|(slot, &arg)| {
        *slot = export_value(flat, &mut cold, arg, &mut out_st)?;
        Ok(())
    });
    let res = exported.and_then(|()| f(&mut cold, cold_args));
    for arg in cold_args {
        let _ = cold.drop_value(mem::replace(arg, Value::Unit));
    }
    let cold_out = match res {
        Ok(v) => v,
        Err(err) => {
            let _ = out_st.drain_owned(&mut cold);
            let _ = cold.finish();
            return Err(err);
        }
    };
    let mut in_st = MarshalInState {
        seen: mem::take(&mut out_st.reverse_seen),
    };
    let flat_res = match cold_out {
        Value::Float(x) if x.is_nan() => Ok(flat.from_float(f64::NAN)),
        _ => import_value(&cold, flat, &cold_out, &mut in_st),
    };
    let _ = cold.drop_value(cold_out);
    let _ = out_st.drain_owned(&mut cold);
    cold.finish()?;
    flat_res
}

type ImportedPersistent = (Vec<GlobalState>, Vec<FlatVal>, Vec<FlatVal>);

pub(crate) fn import_persistent_consuming(
    cold: &mut Heap,
    flat: &mut FlatHeap,
    image: &Prepared,
    persistent: &mut SessionPersistentState,
) -> Result<ImportedPersistent, Error> {
    let mut globals = Vec::with_capacity(image.globals.len());
    let mut in_st = MarshalInState::default();
    let mut to_drop = Vec::new();
    for name in &image.global_names {
        if let Some(val) = persistent.globals.remove(name) {
            let fv = match import_value(cold, flat, &val, &mut in_st) {
                Ok(fv) => fv,
                Err(err) => {
                    let _ = cold.drop_value(val);
                    let _ = cold.drop_values(to_drop);
                    for g in globals {
                        if let GlobalState::Ready(v) = g {
                            let _ = flat.drop_val(v);
                        }
                    }
                    return Err(err);
                }
            };
            globals.push(GlobalState::Ready(fv));
            to_drop.push(val);
        } else {
            globals.push(GlobalState::Empty);
        }
    }
    let old_cells = mem::take(&mut persistent.cells);
    let mut cells = Vec::with_capacity(old_cells.len());
    for v in &old_cells {
        match import_value(cold, flat, v, &mut in_st) {
            Ok(fv) => cells.push(fv),
            Err(err) => {
                let _ = cold.drop_values(old_cells);
                let _ = cold.drop_values(to_drop);
                let _ = flat.drop_values(cells);
                for g in globals {
                    if let GlobalState::Ready(v) = g {
                        let _ = flat.drop_val(v);
                    }
                }
                return Err(err);
            }
        }
    }
    let old_lazies = mem::take(&mut persistent.lazies);
    let mut lazies = Vec::with_capacity(old_lazies.len());
    for v in &old_lazies {
        match import_value(cold, flat, v, &mut in_st) {
            Ok(fv) => lazies.push(fv),
            Err(err) => {
                let _ = cold.drop_values(old_lazies);
                let _ = cold.drop_values(old_cells);
                let _ = cold.drop_values(to_drop);
                let _ = flat.drop_values(lazies);
                let _ = flat.drop_values(cells);
                for g in globals {
                    if let GlobalState::Ready(v) = g {
                        let _ = flat.drop_val(v);
                    }
                }
                return Err(err);
            }
        }
    }
    to_drop.extend(old_cells);
    to_drop.extend(old_lazies);
    cold.drop_values(to_drop)?;
    Ok((globals, cells, lazies))
}

#[expect(
    clippy::too_many_arguments,
    reason = "exports persistent state to cold heap"
)]
pub(crate) fn export_persistent_filtered(
    flat: &mut FlatHeap,
    cold: &mut Heap,
    image: &Prepared,
    globals: Vec<GlobalState>,
    cells: Vec<FlatVal>,
    lazies: Vec<FlatVal>,
    keep_globals: Option<&BTreeSet<Name>>,
    keep_cells: Option<usize>,
    keep_lazies: Option<usize>,
    persistent: &mut SessionPersistentState,
) -> (
    Vec<GlobalState>,
    Vec<FlatVal>,
    Vec<FlatVal>,
    MarshalOutState,
) {
    let mut out_st = MarshalOutState::default();
    let mut remaining_globals = Vec::with_capacity(globals.len());
    for (idx, state) in globals.into_iter().enumerate() {
        match state {
            GlobalState::Ready(fv) => {
                let name = &image.global_names[idx];
                let should_keep = keep_globals.is_none_or(|k| k.contains(name));
                if should_keep {
                    if let Ok(val) = export_value(flat, cold, fv, &mut out_st) {
                        persistent.globals.insert(name.clone(), val);
                    }
                    let _ = flat.drop_val(fv);
                    remaining_globals.push(GlobalState::Empty);
                } else {
                    remaining_globals.push(GlobalState::Ready(fv));
                }
            }
            other => remaining_globals.push(other),
        }
    }
    let cell_keep = keep_cells.unwrap_or(cells.len()).min(cells.len());
    let mut cells = cells;
    let extra_cells = cells.split_off(cell_keep);
    persistent.cells.clear();
    for fv in cells {
        if export_value(flat, cold, fv, &mut out_st).is_ok()
            && let Some(ptr) = fv.ptr_word_idx()
            && let Some(owned) = out_st.owned_slots.remove(&ptr)
        {
            persistent.cells.push(owned);
        }
        let _ = flat.drop_val(fv);
    }
    let lazy_keep = keep_lazies.unwrap_or(lazies.len()).min(lazies.len());
    let mut lazies = lazies;
    let extra_lazies = lazies.split_off(lazy_keep);
    persistent.lazies.clear();
    for fv in lazies {
        if export_value(flat, cold, fv, &mut out_st).is_ok()
            && let Some(ptr) = fv.ptr_word_idx()
            && let Some(owned) = out_st.owned_slots.remove(&ptr)
        {
            persistent.lazies.push(owned);
        }
        let _ = flat.drop_val(fv);
    }
    (remaining_globals, extra_cells, extra_lazies, out_st)
}
