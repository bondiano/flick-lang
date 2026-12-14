//! Export path converting [`ColdObject`] entries on [`super::FlatHeap`] back to
//! Reference [`Heap`]/[`Value`]/[`Data`].

use std::collections::BTreeMap;

use crate::causes::{CauseData, DefectSpec, StoredReason};
use crate::heap::{
    ArenaHandle, Data, DictionaryValue, Error, GraphData, GraphEdge, GraphNode, GraphWalkerData,
    Heap, IteratorState, LayerData, LazyState, RecordFields, SeqData, Value,
};

use super::cold::{
    ColdObject, FlatDictVal, FlatIteratorState, FlatLayerData, FlatLazyState, FlatSeqData,
    FlatStoredReason,
};
use super::heap::FlatHeap;
use super::marshal::{MarshalOutState, alloc_cold_tagged, export_value};
use super::marshal_export_cold::{clone_leaf_data, export_cli_spec, export_exit, export_queue};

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
    let val = match obj {
        ColdObject::String { text, ascii, .. } => {
            cold.allocate_with_ascii_state(Data::String(text.clone()), *ascii)
        }
        ColdObject::Utf16(u) => cold.allocate(Data::Utf16(u.clone())),
        ColdObject::Bytes(b) => cold.allocate(Data::Bytes(b.clone())),
        ColdObject::BigInt(s) => cold.allocate(Data::BigInt(s.clone())),
        ColdObject::LocalArray { execution, fields } => {
            let allocated = cold.allocate(Data::LocalArray {
                execution: *execution,
                fields: Vec::new(),
            });
            let Value::Object(tok) = &allocated else {
                unreachable!()
            };
            let id = tok.id;
            let flat_self = flat.ptr_val_at(ptr);
            state.seen.insert(ptr, allocated.representation());
            state.reverse_seen.insert(id, flat_self);
            let mut out = Vec::with_capacity(fields.len());
            for &f in fields {
                out.push(export_value(flat, cold, f, state)?);
            }
            if let Data::LocalArray { fields: dst, .. } = &mut cold.object_mut(id)?.data {
                *dst = out;
            }
            return Ok(allocated);
        }
        ColdObject::Cell {
            execution,
            contents,
        } => {
            let allocated = cold.allocate(Data::Cell {
                execution: *execution,
                contents: None,
            });
            let id = allocated.object_id().expect("cell object id");
            let handle = Heap::cell_handle(id, *execution);
            state.seen.insert(ptr, handle.representation());
            state.reverse_seen.insert(id, flat.ptr_val_at(ptr));
            state.owned_slots.insert(ptr, allocated);
            if let Some(c) = contents {
                let cv = export_value(flat, cold, *c, state)?;
                if let Data::Cell { contents: dst, .. } = &mut cold.object_mut(id)?.data {
                    *dst = Some(cv);
                }
            }
            return Ok(handle);
        }
        ColdObject::Arena {
            execution,
            contents,
        } => {
            let allocated = cold.allocate(Data::Arena {
                execution: *execution,
                contents: Vec::new(),
            });
            let id = allocated.object_id().expect("arena object id");
            let handle = Value::Arena(ArenaHandle::from_raw(id, *execution));
            state.seen.insert(ptr, handle.representation());
            state.reverse_seen.insert(id, flat.ptr_val_at(ptr));
            state.owned_slots.insert(ptr, allocated);
            let mut out = Vec::with_capacity(contents.len());
            for &c in contents {
                out.push(export_value(flat, cold, c, state)?);
            }
            if let Data::Arena { contents: dst, .. } = &mut cold.object_mut(id)?.data {
                *dst = out;
            }
            return Ok(handle);
        }
        ColdObject::Lazy {
            execution,
            local_owner,
            state: lst,
        } => {
            let allocated = cold.allocate(Data::Lazy {
                execution: *execution,
                local_owner: *local_owner,
                state: None,
            });
            let id = allocated.object_id().expect("lazy object id");
            let handle = Heap::lazy_handle(id, *execution);
            state.seen.insert(ptr, handle.representation());
            state.reverse_seen.insert(id, flat.ptr_val_at(ptr));
            state.owned_slots.insert(ptr, allocated);
            let est = match lst {
                Some(FlatLazyState::Pending(v)) => {
                    Some(LazyState::Pending(export_value(flat, cold, *v, state)?))
                }
                Some(FlatLazyState::DoneOk(v)) => {
                    Some(LazyState::DoneOk(export_value(flat, cold, *v, state)?))
                }
                Some(FlatLazyState::DoneCause(v)) => {
                    let cv = export_value(flat, cold, *v, state)?;
                    Some(LazyState::DoneCause(crate::CauseToken::from_cause_value(
                        cold, cv,
                    )?))
                }
                Some(FlatLazyState::Running { task, owner }) => Some(LazyState::Running {
                    task: export_value(flat, cold, *task, state)?,
                    owner: *owner,
                }),
                Some(FlatLazyState::RunningLocal { task }) => Some(LazyState::RunningLocal {
                    task: task
                        .map(|t| export_value(flat, cold, t, state))
                        .transpose()?,
                }),
                None => None,
            };
            if let Data::Lazy { state: dst, .. } = &mut cold.object_mut(id)?.data {
                *dst = est;
            }
            return Ok(handle);
        }
        ColdObject::Iterator {
            execution,
            state: ist,
        } => {
            let ei = match ist {
                FlatIteratorState::List { backing, next, end } => IteratorState::List {
                    backing: export_value(flat, cold, *backing, state)?,
                    next: *next,
                    end: *end,
                },
                FlatIteratorState::Generator { id } => IteratorState::Generator { id: *id },
                FlatIteratorState::Exhausted => IteratorState::Exhausted,
            };
            let out = cold.allocate(Data::Iterator {
                execution: *execution,
                state: ei,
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
                    let mut caps = Vec::with_capacity(captures.len());
                    for &c in captures {
                        caps.push(export_value(flat, cold, c, state)?);
                    }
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
        ColdObject::ServiceTag { key } => {
            let out = cold.allocate(Data::ServiceTag { key: key.clone() });
            if let Some(id) = out.object_id() {
                state.reverse_seen.insert(id, flat.ptr_val_at(ptr));
            }
            out
        }
        ColdObject::Context(map) => {
            let mut out = BTreeMap::new();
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
                    let mut out = Vec::with_capacity(items.len());
                    for &v in items {
                        out.push(export_value(flat, cold, v, state)?);
                    }
                    LayerData::MergeAll(out)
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
            let mut caps = Vec::with_capacity(captures.len());
            for &c in captures {
                caps.push(export_value(flat, cold, c, state)?);
            }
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
            let mut sv = Vec::with_capacity(services.len());
            for &s in services {
                sv.push(export_value(flat, cold, s, state)?);
            }
            let mut rv = BTreeMap::new();
            for (k, &v) in refs {
                rv.insert(k.clone(), export_value(flat, cold, v, state)?);
            }
            cold.allocate(Data::CapturedEnv {
                services: sv,
                refs: rv,
            })
        }
        ColdObject::Dictionary { entries } => {
            let mut out = Vec::with_capacity(entries.len());
            for (lbl, fdv) in entries {
                let dv = match fdv {
                    FlatDictVal::Value(v) => {
                        DictionaryValue::Value(export_value(flat, cold, *v, state)?)
                    }
                    FlatDictVal::Getter(v) => {
                        DictionaryValue::Getter(export_value(flat, cold, *v, state)?)
                    }
                };
                out.push((*lbl, dv));
            }
            cold.allocate(Data::Dictionary(out))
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
            let mut out = Vec::with_capacity(fields.len());
            for &f in fields {
                out.push(export_value(flat, cold, f, state)?);
            }
            Value::Aggregate {
                tag: tag.as_str().to_owned(),
                ordinary_fields: *ordinary_fields,
                fields: out,
            }
        }
        ColdObject::LargeTagged {
            tag,
            ordinary_fields,
            fields,
        } => {
            let mut out = Vec::with_capacity(fields.len());
            for &f in fields {
                out.push(export_value(flat, cold, f, state)?);
            }
            alloc_cold_tagged(cold, tag.as_str(), *ordinary_fields, out)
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
            let mut caps = Vec::with_capacity(captures.len());
            for &c in captures {
                caps.push(export_value(flat, cold, c, state)?);
            }
            cold.allocate(Data::Closure {
                execution: *execution,
                code: *code,
                captures: caps,
            })
        }
        ColdObject::HamtLeaf { hash, entries } => {
            let mut out = Vec::with_capacity(entries.len());
            for &(k, v) in entries {
                out.push((
                    export_value(flat, cold, k, state)?,
                    export_value(flat, cold, v, state)?,
                ));
            }
            cold.allocate(Data::HamtLeaf {
                hash: *hash,
                entries: out,
            })
        }
        ColdObject::HamtBranch { bitmap, children } => {
            let mut out = Vec::with_capacity(children.len());
            for &c in children {
                out.push(export_value(flat, cold, c, state)?);
            }
            cold.allocate(Data::HamtBranch {
                bitmap: *bitmap,
                children: out,
            })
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
            let mut indices = Vec::with_capacity(w.indices.len());
            for &idx in &w.indices {
                indices.push(export_value(flat, cold, idx, state)?);
            }
            let mut values = Vec::with_capacity(w.values.len());
            for &val in &w.values {
                values.push(export_value(flat, cold, val, state)?);
            }
            cold.allocate(Data::GraphWalker(GraphWalkerData { indices, values }))
        }
        ColdObject::SpanDefect { spec, .. } => cold.allocate(Data::Defect(
            DefectSpec::from_code(spec.code().clone()).with_span(spec.span()),
        )),
        ColdObject::Leaf(d) => cold.allocate(clone_leaf_data(d)?),
    };
    state.seen.insert(ptr, val.representation());
    Ok(val)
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
