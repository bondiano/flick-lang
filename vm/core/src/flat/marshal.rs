//! Safe bidirectional marshaling between Reference [`Heap`]/[`Value`]/[`Data`]
//! and Engine [`FlatHeap`]/[`FlatVal`].

use std::collections::HashMap;

use std::mem;

use crate::causes::CauseToken;
use crate::heap::{
    ArenaView, Data, DictionaryValue, Error, Heap, IteratorState, ObjectId, OwnerHandle,
    RecordFields, Value,
};

use super::cold::ColdObject;
use super::dictionaries::DictShapeId;
use super::heap::{FlatCause, FlatHeap, FlatId};
use super::interners::{FieldId, ShapeId, TAG_LIST, TagId};
use super::layout::{
    OBJ_AGGREGATE, OBJ_BOXED_F64, OBJ_CELL, OBJ_CLOSURE, OBJ_DICT, OBJ_FLAG_COLD_PAYLOAD, OBJ_I64,
    OBJ_LIST, OBJ_LIST_ITER, OBJ_LIST_SLICE, OBJ_RECORD, OBJ_TAGGED, OBJ_U64, OBJ_UTF16,
    OBJ_VAR_CELL, object_slots, word0_flags, word0_kind, word0_slot_count, word1_aux_id,
    word1_meta,
};
use super::marshal_cold::import_cold_object;
use super::marshal_export::{export_cell, export_cold};
use super::val::FlatVal;

#[derive(Default)]
pub struct MarshalInState {
    pub seen: HashMap<ObjectId, FlatVal>,
}

#[derive(Default)]
pub struct MarshalOutState {
    pub seen: HashMap<u32, Value>,
    pub owned_slots: HashMap<u32, Value>,
    pub reverse_seen: HashMap<ObjectId, FlatVal>,
}

impl MarshalOutState {
    pub fn drain_owned(&mut self, cold: &mut Heap) -> Result<(), Error> {
        if self.owned_slots.is_empty() {
            return Ok(());
        }
        let values: Vec<Value> = mem::take(&mut self.owned_slots).into_values().collect();
        cold.drop_values(values)
    }
}

pub(crate) fn import_val_slice(
    cold: &Heap,
    flat: &mut FlatHeap,
    vals: &[Value],
    state: &mut MarshalInState,
) -> Result<Vec<FlatVal>, Error> {
    let mut out = Vec::with_capacity(vals.len());
    for v in vals {
        out.push(import_value(cold, flat, &v.representation(), state)?);
    }
    Ok(out)
}

pub(crate) fn export_val_slice(
    flat: &FlatHeap,
    cold: &mut Heap,
    vals: &[FlatVal],
    state: &mut MarshalOutState,
) -> Result<Vec<Value>, Error> {
    let mut out = Vec::with_capacity(vals.len());
    for &v in vals {
        out.push(export_value(flat, cold, v, state)?);
    }
    Ok(out)
}

fn export_ptr_slots(
    flat: &FlatHeap,
    cold: &mut Heap,
    ptr: u32,
    count: usize,
    state: &mut MarshalOutState,
) -> Result<Vec<Value>, Error> {
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        out.push(export_value(flat, cold, flat.slot(ptr, i), state)?);
    }
    Ok(out)
}

pub fn import_value(
    cold: &Heap,
    flat: &mut FlatHeap,
    val: &Value,
    state: &mut MarshalInState,
) -> Result<FlatVal, Error> {
    match val {
        Value::Unit => Ok(FlatVal::UNIT),
        Value::Bool(b) => Ok(FlatVal::from_bool(*b)),
        Value::Int(n) => Ok(FlatVal::from_int(*n)),
        Value::Int8(n) => Ok(FlatVal::from_int8(*n)),
        Value::Int16(n) => Ok(FlatVal::from_int16(*n)),
        Value::Int64(n) => Ok(flat.from_int64(*n)),
        Value::UInt8(n) => Ok(FlatVal::from_uint8(*n)),
        Value::UInt16(n) => Ok(FlatVal::from_uint16(*n)),
        Value::UInt32(n) => Ok(FlatVal::from_uint32(*n)),
        Value::UInt64(n) => Ok(flat.from_uint64(*n)),
        Value::Float(x) => Ok(flat.from_float(*x)),
        Value::Float32(x) => Ok(FlatVal::from_float32(*x)),
        Value::ReuseNull => Ok(FlatVal::REUSE_NULL),
        Value::Owner(owner) => {
            let heap_id = if owner.heap() == cold.identity {
                flat.identity()
            } else {
                let raw = u64::try_from(owner.heap()).unwrap_or(u64::MAX);
                if raw == flat.identity() {
                    u64::MAX
                } else {
                    raw
                }
            };
            Ok(flat.pack_owner_for(heap_id, owner.execution(), owner.index()))
        }
        Value::ArenaView(view) => {
            let arena_val = import_object_id(cold, flat, view.arena().id(), state)?;
            let arena_id = FlatId::from_ptr_val(arena_val).ok_or(Error::ExpectedArena)?;
            let view_val = flat.alloc_arena_view(arena_id, view.arena().execution(), view.index());
            flat.drop_val(arena_val)?;
            Ok(view_val)
        }
        Value::Aggregate {
            tag,
            ordinary_fields,
            fields,
        } => {
            let fvals = import_val_slice(cold, flat, fields, state)?;
            Ok(flat.alloc_aggregate(TagId::intern(tag), *ordinary_fields, &fvals))
        }
        Value::Object(t) => import_object_id(cold, flat, t.id, state),
        Value::Cell(c) => {
            if cold.object(c.id()).is_ok() {
                import_object_id(cold, flat, c.id(), state)
            } else {
                Ok(flat.alloc_closed_cell())
            }
        }
        Value::Arena(a) => import_object_id(cold, flat, a.id(), state),
        Value::Var(v) => import_object_id(cold, flat, v.id(), state),
        Value::Lazy(l) => import_object_id(cold, flat, l.id(), state),
        Value::Iterator(i) => import_object_id(cold, flat, i.id(), state),
    }
}

pub fn import_cause(
    cold: &Heap,
    flat: &mut FlatHeap,
    cause: &CauseToken,
    state: &mut MarshalInState,
) -> Result<FlatCause, Error> {
    let val = import_object_id(cold, flat, cause.object_id(), state)?;
    Ok(FlatCause::from_val_unchecked(val))
}

pub(crate) fn import_object_id(
    cold: &Heap,
    flat: &mut FlatHeap,
    id: ObjectId,
    state: &mut MarshalInState,
) -> Result<FlatVal, Error> {
    if let Some(&existing) = state.seen.get(&id) {
        return flat.dup(existing);
    }
    let obj = cold.object(id)?;
    let out = match &obj.data {
        Data::Tagged {
            tag,
            ordinary_fields,
            fields,
            ..
        } => {
            let tag_id = TagId::intern(tag);
            let fvals = import_val_slice(cold, flat, fields, state)?;
            flat.construct_tagged(tag_id, *ordinary_fields, &fvals)
        }
        Data::Record(fields) => match fields {
            RecordFields::Named(map) => {
                let mut pairs = Vec::with_capacity(map.len());
                for (k, v) in map {
                    pairs.push((
                        FieldId::intern(k),
                        import_value(cold, flat, &v.representation(), state)?,
                    ));
                }
                flat.alloc_record_named(pairs)
            }
            RecordFields::Shared {
                shape,
                values,
                order,
            } => {
                let fids: Vec<FieldId> =
                    shape.labels().iter().map(|k| FieldId::intern(k)).collect();
                let shape_id = super::intern_shape(&fids);
                let vals = import_val_slice(cold, flat, values, state)?;
                if order.is_empty() {
                    flat.alloc_record_shaped(shape_id, &vals)
                } else {
                    flat.alloc_record_shaped_reordered(shape_id, &vals)
                }
            }
        },
        Data::Closure {
            execution,
            code,
            captures,
        } => {
            let caps = import_val_slice(cold, flat, captures, state)?;
            flat.alloc_closure(*execution, *code, &caps)
        }
        Data::ListSlice {
            backing,
            offset,
            len,
        } => {
            let b = import_value(cold, flat, &backing.representation(), state)?;
            flat.alloc_list_slice(b, *offset, *len)
        }
        Data::String(s) => flat.alloc_string(s.clone()),
        Data::Utf16(u) => flat.alloc_cold(OBJ_UTF16, 0, ColdObject::Utf16(u.clone())),
        Data::Bytes(b) => flat.alloc_bytes(b.clone()),
        Data::BigInt(s) => flat.alloc_bigint(s.clone()),
        Data::BoxedAggregate { layout, value } => {
            let v = import_value(cold, flat, &value.representation(), state)?;
            flat.alloc_boxed_agg(v, layout.clone())
        }
        Data::Dictionary(entries) => {
            let mut labels = Vec::with_capacity(entries.len());
            let mut values = Vec::with_capacity(entries.len());
            for (label, entry) in entries {
                labels.push((*label, matches!(entry, DictionaryValue::Getter(_))));
                let (DictionaryValue::Value(value) | DictionaryValue::Getter(value)) = entry;
                values.push(import_value(cold, flat, &value.representation(), state)?);
            }
            flat.alloc_dict(DictShapeId::intern(&labels), &values)?
        }
        Data::Var {
            execution,
            contents,
        } => {
            let flat_var = flat.alloc_var(*execution, FlatVal::UNIT);
            state.seen.insert(id, flat_var);
            if let Some(c) = contents {
                let fv = import_value(cold, flat, &c.representation(), state)?;
                flat.var_set(flat_var, *execution, fv)?;
            }
            return Ok(flat_var);
        }
        _ => return import_cold_object(cold, flat, id, &obj.data, state),
    };
    state.seen.insert(id, out);
    Ok(out)
}

pub fn export_value(
    flat: &FlatHeap,
    cold: &mut Heap,
    val: FlatVal,
    state: &mut MarshalOutState,
) -> Result<Value, Error> {
    if val.is_unit() {
        return Ok(Value::Unit);
    }
    if let Some(b) = val.as_bool() {
        return Ok(Value::Bool(b));
    }
    if let Some(n) = val.as_int() {
        return Ok(Value::Int(n));
    }
    if let Some(f) = val.as_unboxed_float() {
        return Ok(Value::Float(f));
    }
    if let Some(n) = val.as_int8() {
        return Ok(Value::Int8(n));
    }
    if let Some(n) = val.as_int16() {
        return Ok(Value::Int16(n));
    }
    if let Some(n) = val.as_uint8() {
        return Ok(Value::UInt8(n));
    }
    if let Some(n) = val.as_uint16() {
        return Ok(Value::UInt16(n));
    }
    if let Some(n) = val.as_uint32() {
        return Ok(Value::UInt32(n));
    }
    if let Some(f) = val.as_float32() {
        return Ok(Value::Float32(f));
    }
    if val.is_reuse_null() {
        return Ok(Value::ReuseNull);
    }
    if let Some((code_idx, _)) = val.as_static_closure() {
        return Ok(cold.allocate(Data::Closure {
            execution: flat.execution(),
            code: flat.ir_code_for_idx(code_idx),
            captures: Vec::new(),
        }));
    }
    if let Some(raw_tag) = val.as_nominal_tag_id() {
        return Ok(alloc_cold_tagged(
            cold,
            TagId::from_raw(raw_tag).as_str(),
            0,
            Vec::new(),
        ));
    }
    if let Ok((heap_id, exec, idx)) = flat.owner_parts(val) {
        let out_heap = if heap_id == flat.identity() {
            cold.identity
        } else {
            usize::try_from(heap_id).unwrap_or(0)
        };
        return Ok(Value::Owner(OwnerHandle::from_raw(out_heap, exec, idx)));
    }
    if val.as_arena_view_idx().is_some() {
        let view = flat.get_arena_view(val)?;
        let arena_val = export_ptr(flat, cold, view.arena.word_idx, state)?;
        let Value::Arena(handle) = arena_val else {
            return Err(Error::ExpectedArena);
        };
        return Ok(Value::ArenaView(ArenaView::from_raw(handle, view.index)));
    }
    let ptr = flat.check_ptr(val)?;
    export_ptr(flat, cold, ptr, state)
}

pub fn export_cause(
    flat: &FlatHeap,
    cold: &mut Heap,
    cause: &FlatCause,
    state: &mut MarshalOutState,
) -> Result<CauseToken, Error> {
    let val = export_value(flat, cold, cause.val(), state)?;
    CauseToken::from_cause_value(cold, val)
}

pub(crate) fn alloc_cold_tagged(
    cold: &mut Heap,
    tag: &str,
    ordinary_fields: usize,
    fields: Vec<Value>,
) -> Value {
    cold.allocate(Data::Tagged {
        tag: tag.to_owned(),
        ordinary_fields,
        fields,
        layout: None,
    })
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive FlatHeap pointer export dispatch"
)]
#[expect(
    clippy::cast_possible_wrap,
    reason = "exact 64-bit i64 bitcast from OBJ_I64 payload"
)]
#[expect(
    clippy::cast_possible_truncation,
    reason = "list slice length fits target usize"
)]
pub(crate) fn export_ptr(
    flat: &FlatHeap,
    cold: &mut Heap,
    ptr: u32,
    state: &mut MarshalOutState,
) -> Result<Value, Error> {
    let w0 = flat.word0(ptr);
    let w1 = flat.word1(ptr);
    let kind = word0_kind(w0);
    // a number has no identity to remember
    match kind {
        OBJ_I64 => return Ok(Value::Int64(w1 as i64)),
        OBJ_U64 => return Ok(Value::UInt64(w1)),
        OBJ_BOXED_F64 => return Ok(Value::Float(f64::from_bits(w1))),
        _ => {}
    }
    if let Some(existing) = state.seen.get(&ptr) {
        return cold.dup(&existing.representation());
    }
    let val = match kind {
        OBJ_LIST => {
            let len = object_slots(w0, w1);
            let out = export_ptr_slots(flat, cold, ptr, len, state)?;
            alloc_cold_tagged(cold, TAG_LIST.as_str(), len, out)
        }
        OBJ_TAGGED => {
            if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0 {
                match flat.cold_get(word1_aux_id(w1)) {
                    Some(ColdObject::LargeAggregate {
                        tag,
                        ordinary_fields,
                        fields,
                    }) => {
                        let out = export_val_slice(flat, cold, fields, state)?;
                        alloc_cold_tagged(cold, tag.as_str(), *ordinary_fields, out)
                    }
                    Some(c @ ColdObject::CStruct(_)) => export_cold(flat, cold, ptr, c, state)?,
                    _ => return Err(Error::ExpectedObject),
                }
            } else {
                let tag = TagId::from_raw(word1_aux_id(w1)).as_str();
                let sc = word0_slot_count(w0) as usize;
                let ord = word1_meta(w1) as usize;
                let out = export_ptr_slots(flat, cold, ptr, sc, state)?;
                alloc_cold_tagged(cold, tag, ord, out)
            }
        }
        OBJ_RECORD => {
            if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0 {
                match flat.cold_get(word1_aux_id(w1)) {
                    Some(ColdObject::LargeRecord { shape, fields }) => {
                        let mut pairs = Vec::with_capacity(fields.len());
                        for (fid, &fv) in shape.fields().iter().zip(fields.iter()) {
                            pairs.push((
                                fid.as_str().to_owned(),
                                export_value(flat, cold, fv, state)?,
                            ));
                        }
                        cold.allocate(Data::Record(RecordFields::Named(pairs)))
                    }
                    Some(c @ ColdObject::CStruct(_)) => export_cold(flat, cold, ptr, c, state)?,
                    _ => return Err(Error::ExpectedRecord),
                }
            } else {
                let shape = ShapeId::from_raw(word1_aux_id(w1));
                let sc = word0_slot_count(w0) as usize;
                let mut pairs = Vec::with_capacity(sc);
                for (i, fid) in shape.fields().iter().enumerate().take(sc) {
                    pairs.push((
                        fid.as_str().to_owned(),
                        export_value(flat, cold, flat.slot(ptr, i), state)?,
                    ));
                }
                cold.allocate(Data::Record(RecordFields::Named(pairs)))
            }
        }
        OBJ_CLOSURE => {
            if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0 {
                match flat.cold_get(word1_aux_id(w1)) {
                    Some(ColdObject::LargeClosure {
                        execution,
                        code,
                        captures,
                    }) => {
                        let caps = export_val_slice(flat, cold, captures, state)?;
                        cold.allocate(Data::Closure {
                            execution: *execution,
                            code: *code,
                            captures: caps,
                        })
                    }
                    _ => return Err(Error::ExpectedClosure),
                }
            } else {
                let code = word1_aux_id(w1);
                let execution = word1_meta(w1) as usize;
                let sc = word0_slot_count(w0) as usize;
                let caps = export_ptr_slots(flat, cold, ptr, sc, state)?;
                cold.allocate(Data::Closure {
                    execution,
                    code,
                    captures: caps,
                })
            }
        }
        OBJ_DICT => {
            let entries = DictShapeId::from_raw(word1_aux_id(w1)).entries();
            let values = export_ptr_slots(flat, cold, ptr, entries.len(), state)?;
            let entries = entries.iter().zip(values).map(|(&(label, getter), value)| {
                let entry = if getter {
                    DictionaryValue::Getter(value)
                } else {
                    DictionaryValue::Value(value)
                };
                (label, entry)
            });
            cold.allocate(Data::Dictionary(entries.collect()))
        }
        OBJ_CELL => return export_cell(flat, cold, ptr, state),
        OBJ_VAR_CELL => {
            let exec = word1_aux_id(w1) as usize;
            let allocated = cold.allocate(Data::Var {
                execution: exec,
                contents: None,
            });
            let var_id = allocated.object_id().expect("var object id");
            state.seen.insert(ptr, allocated.representation());
            state.reverse_seen.insert(var_id, flat.ptr_val_at(ptr));
            let inner = export_value(flat, cold, flat.slot(ptr, 0), state)?;
            if let Data::Var { contents, .. } = &mut cold.object_mut(var_id)?.data {
                *contents = Some(inner);
            }
            return Ok(allocated);
        }
        OBJ_LIST_ITER if word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD == 0 => {
            let (items, next, end) = flat.list_iter(ptr);
            let state = if items == FlatVal::UNIT {
                IteratorState::Exhausted
            } else {
                IteratorState::List {
                    backing: export_value(flat, cold, items, state)?,
                    next,
                    end,
                }
            };
            cold.allocate(Data::Iterator {
                execution: word1_aux_id(w1) as usize,
                state,
            })
        }
        OBJ_LIST_SLICE => {
            let bval = export_value(flat, cold, flat.slot(ptr, 0), state)?;
            if !matches!(bval, Value::Object(_)) {
                cold.drop_value(bval)?;
                return Err(Error::PatternKind("list"));
            }
            let offset = word1_aux_id(w1) as usize;
            let len = flat.slot(ptr, 1).raw() as usize;
            cold.allocate(Data::ListSlice {
                backing: bval,
                offset,
                len,
            })
        }
        OBJ_AGGREGATE => {
            let sc = word0_slot_count(w0) as usize;
            let tag = TagId::from_raw(word1_aux_id(w1)).as_str().to_owned();
            let ord = word1_meta(w1) as usize;
            let out = export_ptr_slots(flat, cold, ptr, sc, state)?;
            Value::Aggregate {
                tag,
                ordinary_fields: ord,
                fields: out,
            }
        }
        _ => {
            let cold_idx = word1_aux_id(w1);
            let Some(cobj) = flat.cold_get(cold_idx) else {
                return Err(Error::ExpectedObject);
            };
            export_cold(flat, cold, ptr, cobj, state)?
        }
    };
    state.seen.insert(ptr, val.representation());
    Ok(val)
}
