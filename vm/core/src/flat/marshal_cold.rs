//! Cold-object import helpers for [`super::marshal`].

use crate::causes::{DefectSpec, StoredReason};
use crate::heap::{
    Data, Error, Heap, IteratorState, LayerData, LazyState, ObjectId, SeqData, Value,
};

use super::cold::{
    ColdObject, FlatCauseData, FlatGraphData, FlatGraphEdge, FlatGraphNode, FlatGraphWalkerData,
    FlatLayerData, FlatLazyState, FlatSeqData, FlatStoredReason,
};
use super::heap::{FlatHeap, FlatId};
use super::layout::{
    OBJ_CAUSE, OBJ_COLD, OBJ_LAYER, OBJ_LOCAL_ARRAY, OBJ_REUSE_TOKEN, OBJ_SEQ, word1_aux_id,
};
use super::marshal::{MarshalInState, import_object_id, import_val_slice, import_value};
use super::marshal_export_cold::{clone_leaf_data, import_cli_spec, import_exit, import_queue};
use super::val::FlatVal;

/// Imports an object that has no layout of its own in the flat heap. Those a
/// cycle can pass through stay empty until [`fill_import`].
#[inline(never)]
pub(super) fn import_cold_object(
    cold: &Heap,
    flat: &mut FlatHeap,
    id: ObjectId,
    data: &Data,
    state: &mut MarshalInState,
) -> Result<FlatVal, Error> {
    let copy = match data {
        Data::Cell { execution, .. } => flat.alloc_cell(*execution, FlatVal::UNIT).1,
        Data::Var { execution, .. } => flat.alloc_var(*execution, FlatVal::UNIT),
        Data::Arena {
            execution, block, ..
        } => flat.alloc_placed_arena(*execution, block.clone()).1,
        Data::LocalArray { execution, .. } => {
            let array = ColdObject::LocalArray {
                execution: *execution,
                fields: Vec::new(),
            };
            flat.alloc_cold(OBJ_LOCAL_ARRAY, 0, array)
        }
        Data::Lazy {
            execution,
            local_owner,
            ..
        } => flat.alloc_lazy(*execution, *local_owner, FlatVal::UNIT).1,
        _ => return import_full(cold, flat, id, data, state),
    };
    state.seen.insert(id, copy);
    state.empty.push((id, copy));
    Ok(copy)
}

/// Gives `copy`, imported empty, the contents of the object `id`.
pub(super) fn fill_import(
    cold: &Heap,
    flat: &mut FlatHeap,
    id: ObjectId,
    copy: FlatVal,
    state: &mut MarshalInState,
) -> Result<(), Error> {
    // an arena that only views name is gone already
    let Ok(ptr) = flat.check_ptr(copy) else {
        return Ok(());
    };
    let idx = word1_aux_id(flat.word1(ptr));
    match &cold.object(id)?.data {
        Data::Cell {
            execution,
            contents: Some(value),
        } => {
            let value = import_value(cold, flat, &value.representation(), state)?;
            let cell = FlatId::from_ptr_val(copy).ok_or(Error::ExpectedCell)?;
            flat.cell_write(*execution, cell, value)
        }
        Data::Var {
            execution,
            contents: Some(value),
        } => {
            let value = import_value(cold, flat, &value.representation(), state)?;
            flat.var_set(copy, *execution, value)
        }
        Data::Arena {
            contents: fields, ..
        }
        | Data::LocalArray { fields, .. } => {
            let items = import_val_slice(cold, flat, fields, state)?;
            if let Some(
                ColdObject::Arena {
                    contents: fields, ..
                }
                | ColdObject::LocalArray { fields, .. },
            ) = flat.cold_get_mut(idx)
            {
                *fields = items;
            }
            Ok(())
        }
        Data::Lazy { state: lazy, .. } => {
            let lazy = (lazy.as_ref())
                .map(|lazy| import_lazy_state(cold, flat, lazy, state))
                .transpose()?;
            if let Some(ColdObject::Lazy { state, .. }) = flat.cold_get_mut(idx) {
                *state = lazy;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn import_lazy_state(
    cold: &Heap,
    flat: &mut FlatHeap,
    lazy: &LazyState,
    state: &mut MarshalInState,
) -> Result<FlatLazyState, Error> {
    let mut import = |value: &Value| import_value(cold, flat, &value.representation(), state);
    Ok(match lazy {
        LazyState::Pending(value) => FlatLazyState::Pending(import(value)?),
        LazyState::DoneOk(value) => FlatLazyState::DoneOk(import(value)?),
        LazyState::DoneCause(cause) => {
            FlatLazyState::DoneCause(import_object_id(cold, flat, cause.object_id(), state)?)
        }
        LazyState::Running { task, owner } => FlatLazyState::Running {
            task: import(task)?,
            owner: *owner,
        },
        LazyState::RunningLocal { task } => FlatLazyState::RunningLocal {
            task: task.as_ref().map(import).transpose()?,
        },
    })
}

#[inline(never)]
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive Data cold-object import dispatch"
)]
fn import_full(
    cold: &Heap,
    flat: &mut FlatHeap,
    id: ObjectId,
    data: &Data,
    state: &mut MarshalInState,
) -> Result<FlatVal, Error> {
    let out = match data {
        Data::ReuseToken {
            kind,
            capacity,
            layout,
        } => flat.alloc_cold(
            OBJ_REUSE_TOKEN,
            0,
            ColdObject::ReuseToken {
                kind: *kind,
                capacity: *capacity,
                layout: layout.clone(),
            },
        ),
        Data::RecoveryResult {
            execution,
            recovery_id,
            selected,
        } => {
            let sel = selected
                .as_ref()
                .map(|v| import_value(cold, flat, &v.representation(), state))
                .transpose()?;
            flat.alloc_recovery_result(*execution, *recovery_id, sel)
        }
        Data::Cause(c) => {
            let mut reasons = Vec::with_capacity(c.reasons.len());
            for r in &c.reasons {
                reasons.push(import_stored_reason(cold, flat, r, state)?);
            }
            let trace = c
                .trace
                .as_ref()
                .map(|v| import_value(cold, flat, &v.representation(), state))
                .transpose()?;
            flat.alloc_cold(
                OBJ_CAUSE,
                0,
                ColdObject::Cause(FlatCauseData { reasons, trace }),
            )
        }
        Data::CauseReason(r) => {
            let sr = import_stored_reason(cold, flat, r, state)?;
            flat.alloc_cold(OBJ_COLD, 0, ColdObject::CauseReason(sr))
        }
        Data::HandlerSignal { handler, cause } => {
            let cause = import_value(cold, flat, &cause.representation(), state)?;
            let handler = *handler;
            flat.alloc_cold(OBJ_COLD, 0, ColdObject::HandlerSignal { handler, cause })
        }
        Data::ServiceTag { key } => flat.alloc_service_tag(key.clone()),
        Data::Context(map) => {
            let mut out = crate::StringMap::new();
            for (k, v) in map {
                out.insert(
                    k.clone(),
                    import_value(cold, flat, &v.representation(), state)?,
                );
            }
            flat.alloc_context(out)
        }
        Data::ContextRef { key, default_fn } => {
            let df = import_value(cold, flat, &default_fn.representation(), state)?;
            flat.alloc_cold(
                OBJ_COLD,
                0,
                ColdObject::ContextRef {
                    key: key.clone(),
                    default_fn: df,
                },
            )
        }
        Data::Layer(ld) => {
            let fl = match ld {
                LayerData::Succeed {
                    tag,
                    implementation,
                } => FlatLayerData::Succeed {
                    tag: import_value(cold, flat, &tag.representation(), state)?,
                    implementation: import_value(
                        cold,
                        flat,
                        &implementation.representation(),
                        state,
                    )?,
                },
                LayerData::Merge { left, right } => FlatLayerData::Merge {
                    left: import_value(cold, flat, &left.representation(), state)?,
                    right: import_value(cold, flat, &right.representation(), state)?,
                },
                LayerData::Empty => FlatLayerData::Empty,
                LayerData::Context(c) => {
                    FlatLayerData::Context(import_value(cold, flat, &c.representation(), state)?)
                }
                LayerData::Dynamic { memo, build } => FlatLayerData::Dynamic {
                    memo: *memo,
                    build: import_value(cold, flat, &build.representation(), state)?,
                },
                LayerData::Fresh(v) => {
                    FlatLayerData::Fresh(import_value(cold, flat, &v.representation(), state)?)
                }
                LayerData::MergeAll(items) => {
                    FlatLayerData::MergeAll(import_val_slice(cold, flat, items, state)?)
                }
                LayerData::OrDie(v) => {
                    FlatLayerData::OrDie(import_value(cold, flat, &v.representation(), state)?)
                }
            };
            flat.alloc_cold(OBJ_LAYER, 0, ColdObject::Layer(fl))
        }
        Data::Exit(ex) => {
            let fx = import_exit(cold, flat, ex, state)?;
            flat.alloc_exit(fx)
        }
        Data::ExitTask(ex) => {
            let fx = import_exit(cold, flat, ex, state)?;
            flat.alloc_cold(OBJ_COLD, 0, ColdObject::ExitTask(fx))
        }
        Data::Seq(seq) => {
            let fs = match seq {
                SeqData::FromList(v) => {
                    FlatSeqData::FromList(import_value(cold, flat, &v.representation(), state)?)
                }
                SeqData::Generator {
                    execution,
                    code,
                    captures,
                    limit,
                } => {
                    let caps = import_val_slice(cold, flat, captures, state)?;
                    FlatSeqData::Generator {
                        execution: *execution,
                        code: *code,
                        captures: caps,
                        limit: *limit,
                    }
                }
            };
            flat.alloc_cold(OBJ_SEQ, 0, ColdObject::Seq(fs))
        }
        Data::Iterator {
            execution,
            state: ist,
        } => match ist {
            IteratorState::List { backing, next, end } => {
                let items = import_value(cold, flat, &backing.representation(), state)?;
                flat.alloc_list_iter(*execution, items, *next, *end).1
            }
            IteratorState::Generator { id } => flat.alloc_generator_iter(*execution, Some(*id)),
            IteratorState::Exhausted => flat.alloc_generator_iter(*execution, None),
        },
        Data::Task {
            execution,
            code,
            captures,
        } => {
            let caps = import_val_slice(cold, flat, captures, state)?;
            flat.alloc_cold(
                OBJ_COLD,
                0,
                ColdObject::Task {
                    execution: *execution,
                    code: *code,
                    captures: caps,
                },
            )
        }
        Data::MaskedTask { target_mask, task } => {
            let t = import_value(cold, flat, &task.representation(), state)?;
            flat.alloc_cold(
                OBJ_COLD,
                0,
                ColdObject::MaskedTask {
                    target_mask: *target_mask,
                    task: t,
                },
            )
        }
        Data::CapturedEnv { services, refs } => {
            let sv = import_val_slice(cold, flat, services, state)?;
            let mut rv = crate::StringMap::new();
            for (k, v) in refs {
                rv.insert(
                    k.clone(),
                    import_value(cold, flat, &v.representation(), state)?,
                );
            }
            flat.alloc_cold(
                OBJ_COLD,
                0,
                ColdObject::CapturedEnv {
                    services: sv,
                    refs: rv,
                },
            )
        }
        Data::HamtLeaf {
            hash,
            edit_token,
            entries,
        } => {
            let mut out = Vec::with_capacity(entries.len());
            for (k, v) in entries {
                out.push((
                    import_value(cold, flat, &k.representation(), state)?,
                    import_value(cold, flat, &v.representation(), state)?,
                ));
            }
            flat.alloc_cold(
                OBJ_COLD,
                0,
                ColdObject::HamtLeaf {
                    hash: *hash,
                    edit_token: *edit_token,
                    entries: out,
                },
            )
        }
        Data::HamtBranch {
            bitmap,
            edit_token,
            children,
        } => {
            let out = import_val_slice(cold, flat, children, state)?;
            flat.alloc_cold(
                OBJ_COLD,
                0,
                ColdObject::HamtBranch {
                    bitmap: *bitmap,
                    edit_token: *edit_token,
                    children: out,
                },
            )
        }
        Data::TransientSession(_) => {
            return Err(Error::UnsupportedPrimitive(
                "cannot marshal live transient collection session".into(),
            ));
        }
        Data::Queue(q) => {
            let fq = import_queue(cold, flat, q, state)?;
            flat.alloc_cold(OBJ_COLD, 0, ColdObject::Queue(Box::new(fq)))
        }
        Data::CliSpec(spec) => {
            let fs = import_cli_spec(cold, flat, spec, state)?;
            flat.alloc_cold(OBJ_COLD, 0, ColdObject::CliSpec(Box::new(fs)))
        }
        Data::Graph(g) => {
            let mut nodes = Vec::with_capacity(g.nodes.len());
            for n in &g.nodes {
                nodes.push(FlatGraphNode {
                    index: n.index,
                    data: import_value(cold, flat, &n.data.representation(), state)?,
                });
            }
            let mut edges = Vec::with_capacity(g.edges.len());
            for e in &g.edges {
                edges.push(FlatGraphEdge {
                    index: e.index,
                    source: e.source,
                    target: e.target,
                    data: import_value(cold, flat, &e.data.representation(), state)?,
                });
            }
            flat.alloc_cold(
                OBJ_COLD,
                0,
                ColdObject::Graph(Box::new(FlatGraphData {
                    directed: g.directed,
                    nodes,
                    edges,
                    adj: g.adj.clone(),
                    radj: g.radj.clone(),
                    next_node: g.next_node,
                    next_edge: g.next_edge,
                })),
            )
        }
        Data::GraphWalker(w) => {
            let indices = import_val_slice(cold, flat, &w.indices, state)?;
            let values = import_val_slice(cold, flat, &w.values, state)?;
            flat.alloc_cold(
                OBJ_COLD,
                0,
                ColdObject::GraphWalker(FlatGraphWalkerData { indices, values }),
            )
        }
        Data::Defect(spec) => flat.alloc_defect(
            DefectSpec::from_code(spec.code().clone()).with_span(spec.span()),
            spec.span(),
        ),
        other => {
            let cloned = clone_leaf_data(other)?;
            flat.alloc_cold(OBJ_COLD, 0, ColdObject::Leaf(Box::new(cloned)))
        }
    };
    state.seen.insert(id, out);
    Ok(out)
}

fn import_stored_reason(
    cold: &Heap,
    flat: &mut FlatHeap,
    reason: &StoredReason,
    state: &mut MarshalInState,
) -> Result<FlatStoredReason, Error> {
    Ok(match reason {
        StoredReason::Fail(v) => {
            FlatStoredReason::Fail(import_value(cold, flat, &v.representation(), state)?)
        }
        StoredReason::Die(v) => {
            FlatStoredReason::Die(import_value(cold, flat, &v.representation(), state)?)
        }
        StoredReason::Interrupt { fiber_id } => FlatStoredReason::Interrupt {
            fiber_id: *fiber_id,
        },
    })
}
