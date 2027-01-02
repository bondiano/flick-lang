//! Export path converting [`ColdObject`] entries on [`super::FlatHeap`] back to
//! Reference [`Heap`]/[`Value`]/[`Data`].

use crate::causes::{CauseData, CauseToken, DefectSpec, StoredReason};
use crate::heap::{
    ArenaHandle, Data, Error, GraphData, GraphEdge, GraphNode, GraphWalkerData, Heap,
    IteratorState, LayerData, LazyState, ObjectId, RecordFields, SeqData, Value,
};

use super::cold::{ColdObject, FlatLayerData, FlatLazyState, FlatSeqData, FlatStoredReason};
use super::heap::FlatHeap;
use super::layout::{OBJ_CELL, word0_kind};
use super::marshal::{MarshalOutState, alloc_cold_tagged, export_val_slice, export_value};
use super::marshal_export_cold::{clone_leaf_data, export_cli_spec, export_exit, export_queue};

pub(super) fn export_cell(
    flat: &FlatHeap,
    cold: &mut Heap,
    ptr: u32,
    state: &mut MarshalOutState,
) -> Value {
    let open = flat.cell_contents(ptr);
    let (handle, allocated) = cold.allocate_ref(open.map_or(usize::MAX, |(owner, _)| owner), None);
    fill_later(flat, ptr, &allocated, &handle, state);
    state.owned_slots.insert(ptr, allocated);
    handle
}

/// Remembers `copy`, which values name by `handle`, and that it is empty.
pub(super) fn fill_later(
    flat: &FlatHeap,
    ptr: u32,
    copy: &Value,
    handle: &Value,
    state: &mut MarshalOutState,
) {
    let id = copy.object_id().expect("an owned object");
    state.seen.insert(ptr, handle.representation());
    state.reverse_seen.insert(id, flat.ptr_val_at(ptr));
    state.empty.push((ptr, id));
}

/// Gives the copy `id` of the object at `ptr`, exported empty, its contents.
pub(super) fn fill_export(
    flat: &FlatHeap,
    cold: &mut Heap,
    ptr: u32,
    id: ObjectId,
    state: &mut MarshalOutState,
) -> Result<(), Error> {
    let (w0, w1) = (flat.word0(ptr), flat.word1(ptr));
    let Some(obj) = FlatHeap::cold_idx_of_header(w0, w1).and_then(|idx| flat.cold_get(idx)) else {
        if word0_kind(w0) == OBJ_CELL && flat.cell_contents(ptr).is_none() {
            return Ok(());
        }
        let inner = export_value(flat, cold, flat.slot(ptr, 0), state)?;
        if let Data::Cell { contents, .. } | Data::Var { contents, .. } =
            &mut cold.object_mut(id)?.data
        {
            *contents = Some(inner);
        }
        return Ok(());
    };
    match obj {
        ColdObject::LocalArray { fields, .. }
        | ColdObject::Arena {
            contents: fields, ..
        } => {
            let out = export_val_slice(flat, cold, fields, state)?;
            if let Data::LocalArray { fields, .. }
            | Data::Arena {
                contents: fields, ..
            } = &mut cold.object_mut(id)?.data
            {
                *fields = out;
            }
        }
        ColdObject::Lazy {
            state: Some(lazy), ..
        } => {
            let out = export_lazy_state(flat, cold, lazy, state)?;
            if let Data::Lazy { state, .. } = &mut cold.object_mut(id)?.data {
                *state = Some(out);
            }
        }
        _ => {}
    }
    Ok(())
}

fn export_lazy_state(
    flat: &FlatHeap,
    cold: &mut Heap,
    lazy: &FlatLazyState,
    state: &mut MarshalOutState,
) -> Result<LazyState, Error> {
    Ok(match lazy {
        FlatLazyState::Pending(v) => LazyState::Pending(export_value(flat, cold, *v, state)?),
        FlatLazyState::DoneOk(v) => LazyState::DoneOk(export_value(flat, cold, *v, state)?),
        FlatLazyState::DoneCause(v) => {
            let cause = export_value(flat, cold, *v, state)?;
            LazyState::DoneCause(CauseToken::from_cause_value(cold, cause)?)
        }
        FlatLazyState::Running { task, owner } => LazyState::Running {
            task: export_value(flat, cold, *task, state)?,
            owner: *owner,
        },
        FlatLazyState::RunningLocal { task } => LazyState::RunningLocal {
            task: task
                .map(|t| export_value(flat, cold, t, state))
                .transpose()?,
        },
    })
}

#[inline(never)]
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive ColdObject export dispatch"
)]
pub(crate) fn export_cold(
    flat: &FlatHeap,
    cold: &mut Heap,
    ptr: u32,
    obj: &ColdObject,
    state: &mut MarshalOutState,
) -> Result<Value, Error> {
    Ok(match obj {
        ColdObject::String { text, ascii, .. } => {
            cold.allocate_with_ascii_state(Data::String(text.clone()), *ascii)
        }
        ColdObject::Utf16(u) => cold.allocate(Data::Utf16(u.clone())),
        ColdObject::Bytes(b) => cold.allocate(Data::Bytes(b.bytes()?.clone())),
        ColdObject::BigInt(s) => cold.allocate(Data::BigInt(s.clone())),
        ColdObject::LocalArray { execution, .. } => {
            let allocated = cold.allocate(Data::LocalArray {
                execution: *execution,
                fields: Vec::new(),
            });
            fill_later(flat, ptr, &allocated, &allocated, state);
            return Ok(allocated);
        }
        ColdObject::Arena {
            execution, block, ..
        } => {
            let allocated = cold.allocate(Data::Arena {
                execution: *execution,
                contents: Vec::new(),
                block: block.clone(),
            });
            let id = allocated.object_id().expect("arena object id");
            let handle = Value::Arena(ArenaHandle::from_raw(id, *execution));
            fill_later(flat, ptr, &allocated, &handle, state);
            state.owned_slots.insert(ptr, allocated);
            return Ok(handle);
        }
        ColdObject::Lazy {
            execution,
            local_owner,
            ..
        } => {
            let allocated = cold.allocate(Data::Lazy {
                execution: *execution,
                local_owner: *local_owner,
                state: None,
            });
            let id = allocated.object_id().expect("lazy object id");
            let handle = Heap::lazy_handle(id, *execution);
            fill_later(flat, ptr, &allocated, &handle, state);
            state.owned_slots.insert(ptr, allocated);
            return Ok(handle);
        }
        ColdObject::Iterator { execution, id } => {
            let out = cold.allocate(Data::Iterator {
                execution: *execution,
                state: id.map_or(IteratorState::Exhausted, |id| IteratorState::Generator {
                    id,
                }),
            });
            if let Some(id) = out.object_id() {
                state.reverse_seen.insert(id, flat.ptr_val_at(ptr));
            }
            out
        }
        ColdObject::Seq(seq) => {
            let es = match seq {
                FlatSeqData::FromList(v) => SeqData::FromList(export_value(flat, cold, *v, state)?),
                FlatSeqData::Generator {
                    execution,
                    code,
                    captures,
                    limit,
                } => {
                    let caps = export_val_slice(flat, cold, captures, state)?;
                    SeqData::Generator {
                        execution: *execution,
                        code: *code,
                        captures: caps,
                        limit: *limit,
                    }
                }
            };
            cold.allocate(Data::Seq(es))
        }
        ColdObject::Exit(ex) => {
            let ex_out = export_exit(flat, cold, *ex, state)?;
            cold.allocate(Data::Exit(ex_out))
        }
        ColdObject::ExitTask(ex) => {
            let ex_out = export_exit(flat, cold, *ex, state)?;
            cold.allocate(Data::ExitTask(ex_out))
        }
        ColdObject::Cause(c) => {
            let mut reasons = Vec::with_capacity(c.reasons.len());
            for r in &c.reasons {
                reasons.push(export_stored_reason(flat, cold, r, state)?);
            }
            let trace = c
                .trace
                .map(|t| export_value(flat, cold, t, state))
                .transpose()?;
            cold.allocate(Data::Cause(CauseData { reasons, trace }))
        }
        ColdObject::CauseReason(r) => {
            let er = export_stored_reason(flat, cold, r, state)?;
            cold.allocate(Data::CauseReason(er))
        }
        ColdObject::RecoveryResult {
            execution,
            recovery_id,
            selected,
        } => {
            let sel = selected
                .map(|v| export_value(flat, cold, v, state))
                .transpose()?;
            cold.allocate(Data::RecoveryResult {
                execution: *execution,
                recovery_id: *recovery_id,
                selected: sel,
            })
        }
        ColdObject::ReuseToken {
            kind,
            capacity,
            layout,
        } => cold.allocate(Data::ReuseToken {
            kind: *kind,
            capacity: *capacity,
            layout: layout.clone(),
        }),
        ColdObject::HandlerSignal { handler, cause } => {
            let cause = export_value(flat, cold, *cause, state)?;
            let handler = *handler;
            cold.allocate(Data::HandlerSignal { handler, cause })
        }
        ColdObject::ServiceTag { key } => {
            let out = cold.allocate(Data::ServiceTag { key: key.clone() });
            if let Some(id) = out.object_id() {
                state.reverse_seen.insert(id, flat.ptr_val_at(ptr));
            }
            out
        }
        ColdObject::Context(map) => {
            let mut out = crate::StringMap::new();
            for (k, &v) in map {
                out.insert(k.clone(), export_value(flat, cold, v, state)?);
            }
            cold.allocate(Data::Context(out))
        }
        ColdObject::ContextRef { key, default_fn } => {
            let df = export_value(flat, cold, *default_fn, state)?;
            cold.allocate(Data::ContextRef {
                key: key.clone(),
                default_fn: df,
            })
        }
        ColdObject::Layer(l) => {
            let el = match l {
                FlatLayerData::Succeed {
                    tag,
                    implementation,
                } => LayerData::Succeed {
                    tag: export_value(flat, cold, *tag, state)?,
                    implementation: export_value(flat, cold, *implementation, state)?,
                },
                FlatLayerData::Merge { left, right } => LayerData::Merge {
                    left: export_value(flat, cold, *left, state)?,
                    right: export_value(flat, cold, *right, state)?,
                },
                FlatLayerData::Empty => LayerData::Empty,
                FlatLayerData::Context(c) => {
                    LayerData::Context(export_value(flat, cold, *c, state)?)
                }
                FlatLayerData::Dynamic { memo, build } => LayerData::Dynamic {
                    memo: *memo,
                    build: export_value(flat, cold, *build, state)?,
                },
                FlatLayerData::Fresh(v) => LayerData::Fresh(export_value(flat, cold, *v, state)?),
                FlatLayerData::MergeAll(items) => {
                    LayerData::MergeAll(export_val_slice(flat, cold, items, state)?)
                }
                FlatLayerData::OrDie(v) => LayerData::OrDie(export_value(flat, cold, *v, state)?),
            };
            cold.allocate(Data::Layer(el))
        }
        ColdObject::Task {
            execution,
            code,
            captures,
        } => {
            let caps = export_val_slice(flat, cold, captures, state)?;
            cold.allocate(Data::Task {
                execution: *execution,
                code: *code,
                captures: caps,
            })
        }
        ColdObject::MaskedTask { target_mask, task } => {
            let t = export_value(flat, cold, *task, state)?;
            cold.allocate(Data::MaskedTask {
                target_mask: *target_mask,
                task: t,
            })
        }
        ColdObject::CapturedEnv { services, refs } => {
            let sv = export_val_slice(flat, cold, services, state)?;
            let mut rv = crate::StringMap::new();
            for (k, &v) in refs {
                rv.insert(k.clone(), export_value(flat, cold, v, state)?);
            }
            cold.allocate(Data::CapturedEnv {
                services: sv,
                refs: rv,
            })
        }
        ColdObject::BoxedAgg { layout, value } => {
            let v = export_value(flat, cold, *value, state)?;
            cold.allocate(Data::BoxedAggregate {
                layout: layout.clone(),
                value: Box::new(v),
            })
        }
        ColdObject::LargeAggregate {
            tag,
            ordinary_fields,
            fields,
        } => {
            let out = export_val_slice(flat, cold, fields, state)?;
            Value::Aggregate {
                tag: tag.as_str().to_owned(),
                ordinary_fields: *ordinary_fields,
                fields: out,
            }
        }
        ColdObject::CStruct(data) => {
            let fields = data.fields().ok_or(Error::ExpectedObject)?;
            let out = export_val_slice(flat, cold, &fields, state)?;
            match (data.tag(), data.shape()) {
                (Some(tag), _) => alloc_cold_tagged(cold, tag.as_str(), out.len(), out),
                (None, Some(shape)) => {
                    let labels = shape.fields().iter().map(|fid| fid.as_str().to_owned());
                    cold.allocate(Data::Record(RecordFields::Named(labels.zip(out).collect())))
                }
                (None, None) => return Err(Error::ExpectedObject),
            }
        }
        ColdObject::LargeRecord { shape, fields } => {
            let mut pairs = Vec::with_capacity(fields.len());
            for (fid, &fv) in shape.fields().iter().zip(fields.iter()) {
                pairs.push((
                    fid.as_str().to_owned(),
                    export_value(flat, cold, fv, state)?,
                ));
            }
            cold.allocate(Data::Record(RecordFields::Named(pairs)))
        }
        ColdObject::LargeClosure {
            execution,
            code,
            captures,
        } => {
            let caps = export_val_slice(flat, cold, captures, state)?;
            cold.allocate(Data::Closure {
                execution: *execution,
                code: *code,
                captures: caps,
            })
        }
        ColdObject::HamtLeaf {
            hash,
            edit_token,
            entries,
        } => {
            let mut out = Vec::with_capacity(entries.len());
            for &(k, v) in entries {
                out.push((
                    export_value(flat, cold, k, state)?,
                    export_value(flat, cold, v, state)?,
                ));
            }
            cold.allocate(Data::HamtLeaf {
                hash: *hash,
                edit_token: *edit_token,
                entries: out,
            })
        }
        ColdObject::HamtBranch {
            bitmap,
            edit_token,
            children,
        } => {
            let out = export_val_slice(flat, cold, children, state)?;
            cold.allocate(Data::HamtBranch {
                bitmap: *bitmap,
                edit_token: *edit_token,
                children: out,
            })
        }
        ColdObject::TransientSession(_) => {
            return Err(Error::UnsupportedPrimitive(
                "cannot export live transient collection session".into(),
            ));
        }
        ColdObject::Queue(q) => {
            let eq = export_queue(flat, cold, q, state)?;
            let out = cold.allocate(Data::Queue(Box::new(eq)));
            if let Some(id) = out.object_id() {
                state.reverse_seen.insert(id, flat.ptr_val_at(ptr));
            }
            out
        }
        ColdObject::CliSpec(spec) => {
            let es = export_cli_spec(flat, cold, spec, state)?;
            cold.allocate(Data::CliSpec(Box::new(es)))
        }
        ColdObject::Graph(g) => {
            let mut nodes = Vec::with_capacity(g.nodes.len());
            for n in &g.nodes {
                nodes.push(GraphNode {
                    index: n.index,
                    data: export_value(flat, cold, n.data, state)?,
                });
            }
            let mut edges = Vec::with_capacity(g.edges.len());
            for e in &g.edges {
                edges.push(GraphEdge {
                    index: e.index,
                    source: e.source,
                    target: e.target,
                    data: export_value(flat, cold, e.data, state)?,
                });
            }
            cold.allocate(Data::Graph(Box::new(GraphData {
                directed: g.directed,
                nodes,
                edges,
                adj: g.adj.clone(),
                radj: g.radj.clone(),
                next_node: g.next_node,
                next_edge: g.next_edge,
            })))
        }
        ColdObject::GraphWalker(w) => {
            let indices = export_val_slice(flat, cold, &w.indices, state)?;
            let values = export_val_slice(flat, cold, &w.values, state)?;
            cold.allocate(Data::GraphWalker(GraphWalkerData { indices, values }))
        }
        ColdObject::SpanDefect { spec, .. } => cold.allocate(Data::Defect(
            DefectSpec::from_code(spec.code().clone()).with_span(spec.span()),
        )),
        ColdObject::Leaf(d) => cold.allocate(clone_leaf_data(d)?),
    })
}

fn export_stored_reason(
    flat: &FlatHeap,
    cold: &mut Heap,
    reason: &FlatStoredReason,
    state: &mut MarshalOutState,
) -> Result<StoredReason, Error> {
    Ok(match reason {
        FlatStoredReason::Fail(v) => StoredReason::Fail(export_value(flat, cold, *v, state)?),
        FlatStoredReason::Die(v) => StoredReason::Die(export_value(flat, cold, *v, state)?),
        FlatStoredReason::Interrupt { fiber_id } => StoredReason::Interrupt {
            fiber_id: *fiber_id,
        },
    })
}
