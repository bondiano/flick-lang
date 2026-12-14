//! Cold-object import helpers for [`super::marshal`].

use std::collections::BTreeMap;

use crate::causes::{DefectSpec, StoredReason};
use crate::heap::{Data, Error, Heap, IteratorState, LayerData, LazyState, ObjectId, SeqData};

use super::cold::{
    ColdObject, FlatCauseData, FlatGraphData, FlatGraphEdge, FlatGraphNode, FlatGraphWalkerData,
    FlatIteratorState, FlatLayerData, FlatLazyState, FlatSeqData, FlatStoredReason,
};
use super::heap::FlatHeap;
use super::layout::{
    OBJ_CAUSE, OBJ_COLD, OBJ_LAYER, OBJ_LOCAL_ARRAY, OBJ_REUSE_TOKEN, OBJ_SEQ, word1_aux_id,
};
use super::marshal::{MarshalInState, import_object_id, import_value};
use super::marshal_export_cold::{clone_leaf_data, import_cli_spec, import_exit, import_queue};
use super::val::FlatVal;

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive Data cold-object import dispatch"
)]
pub(crate) fn import_cold_object(
    cold: &Heap,
    flat: &mut FlatHeap,
    id: ObjectId,
    data: &Data,
    state: &mut MarshalInState,
) -> Result<FlatVal, Error> {
    let out = match data {
        Data::Cell {
            execution,
            contents,
        } => {
            let (cid, flat_cell) = flat.alloc_cell(*execution, FlatVal::UNIT);
            state.seen.insert(id, flat_cell);
            if let Some(c) = contents {
                let fv = import_value(cold, flat, &c.representation(), state)?;
                flat.cell_write(*execution, cid, fv)?;
            }
            return Ok(flat_cell);
        }
        Data::Arena {
            execution,
            contents,
        } => {
            let (aid, flat_arena) = flat.alloc_arena(*execution);
            state.seen.insert(id, flat_arena);
            let mut items = Vec::with_capacity(contents.len());
            for c in contents {
                items.push(import_value(cold, flat, &c.representation(), state)?);
            }
            let ptr = flat.check_id(aid)?;
            let cold_idx = word1_aux_id(flat.word1(ptr));
            if let Some(ColdObject::Arena { contents: dst, .. }) = flat.cold_get_mut(cold_idx) {
                *dst = items;
            }
            return Ok(flat_arena);
        }
        Data::LocalArray { execution, fields } => {
            let arr = flat.alloc_cold(
                OBJ_LOCAL_ARRAY,
                0,
                ColdObject::LocalArray {
                    execution: *execution,
                    fields: Vec::new(),
                },
            );
            state.seen.insert(id, arr);
            let mut items = Vec::with_capacity(fields.len());
            for f in fields {
                items.push(import_value(cold, flat, &f.representation(), state)?);
            }
            let ptr = flat.check_ptr(arr)?;
            let cold_idx = word1_aux_id(flat.word1(ptr));
            if let Some(ColdObject::LocalArray { fields: dst, .. }) = flat.cold_get_mut(cold_idx) {
                *dst = items;
            }
            return Ok(arr);
        }
        Data::Lazy {
            execution,
            local_owner,
            state: lst,
        } => {
            let (lid, flat_lazy) = flat.alloc_lazy(*execution, *local_owner, FlatVal::UNIT);
            state.seen.insert(id, flat_lazy);
            let fst =
                match lst {
                    Some(LazyState::Pending(v)) => Some(FlatLazyState::Pending(import_value(
                        cold,
                        flat,
                        &v.representation(),
                        state,
                    )?)),
                    Some(LazyState::DoneOk(v)) => Some(FlatLazyState::DoneOk(import_value(
                        cold,
                        flat,
                        &v.representation(),
                        state,
                    )?)),
                    Some(LazyState::DoneCause(c)) => Some(FlatLazyState::DoneCause(
                        import_object_id(cold, flat, c.object_id(), state)?,
                    )),
                    Some(LazyState::Running { task, owner }) => Some(FlatLazyState::Running {
                        task: import_value(cold, flat, &task.representation(), state)?,
                        owner: *owner,
                    }),
                    Some(LazyState::RunningLocal { task }) => Some(FlatLazyState::RunningLocal {
                        task: task
                            .as_ref()
                            .map(|t| import_value(cold, flat, &t.representation(), state))
                            .transpose()?,
                    }),
                    None => None,
                };
            let ptr = flat.check_id(lid)?;
            let cold_idx = word1_aux_id(flat.word1(ptr));
            if let Some(ColdObject::Lazy { state: dst, .. }) = flat.cold_get_mut(cold_idx) {
                *dst = fst;
            }
            return Ok(flat_lazy);
        }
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
        Data::ServiceTag { key } => flat.alloc_service_tag(key.clone()),
        Data::Context(map) => {
            let mut out = BTreeMap::new();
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
                    let mut out = Vec::with_capacity(items.len());
                    for v in items {
                        out.push(import_value(cold, flat, &v.representation(), state)?);
                    }
                    FlatLayerData::MergeAll(out)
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
                    let mut caps = Vec::with_capacity(captures.len());
                    for c in captures {
                        caps.push(import_value(cold, flat, &c.representation(), state)?);
                    }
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
        } => {
            let fi = match ist {
                IteratorState::List { backing, next, end } => FlatIteratorState::List {
                    backing: import_value(cold, flat, &backing.representation(), state)?,
                    next: *next,
                    end: *end,
                },
                IteratorState::Generator { id } => FlatIteratorState::Generator { id: *id },
                IteratorState::Exhausted => FlatIteratorState::Exhausted,
            };
            flat.alloc_iter(*execution, fi).1
        }
        Data::Task {
            execution,
            code,
            captures,
        } => {
            let mut caps = Vec::with_capacity(captures.len());
            for c in captures {
                caps.push(import_value(cold, flat, &c.representation(), state)?);
            }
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
            let mut sv = Vec::with_capacity(services.len());
            for s in services {
                sv.push(import_value(cold, flat, &s.representation(), state)?);
            }
            let mut rv = BTreeMap::new();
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
        Data::HamtLeaf { hash, entries } => {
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
                    entries: out,
                },
            )
        }
        Data::HamtBranch { bitmap, children } => {
            let mut out = Vec::with_capacity(children.len());
            for c in children {
                out.push(import_value(cold, flat, &c.representation(), state)?);
            }
            flat.alloc_cold(
                OBJ_COLD,
                0,
                ColdObject::HamtBranch {
                    bitmap: *bitmap,
                    children: out,
                },
            )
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
            let mut indices = Vec::with_capacity(w.indices.len());
            for idx in &w.indices {
                indices.push(import_value(cold, flat, &idx.representation(), state)?);
            }
            let mut values = Vec::with_capacity(w.values.len());
            for val in &w.values {
                values.push(import_value(cold, flat, &val.representation(), state)?);
            }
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
