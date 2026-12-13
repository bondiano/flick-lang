//! Host -> Wasm linear-memory marshaling for native pure regions.

#![cfg(feature = "wasm-region-emit")]

use super::layout::{
    OBJ_BOXED_AGG, OBJ_BOXED_F64, OBJ_CLOSURE, OBJ_DICT, OBJ_FLAG_AGGREGATE, OBJ_FLAG_STRING_ASCII,
    OBJ_LIST_SLICE, OBJ_RECORD, OBJ_STRING, OBJ_TAGGED, OBJ_UTF16, TAG_MASK, TAG_PTR,
    UNKNOWN_TABLE_IDX, is_tagged, val_bool, val_external_cell, val_int, val_payload32, val_ptr,
    val_static_closure, val_tag, val_unit,
};
use crate::machine_state::RegVal;
use crate::native::backend::ArenaHost;
use crate::native::hooks::RegionBailoutKind;
use crate::opcode::Prepared as EnginePrepared;
use flick_vm_core::{AsciiState, CellHandle, Data, DictionaryValue, Heap, Value};

fn intern_tag_host(host: &mut dyn ArenaHost, tag: &str) -> u32 {
    if let Some(&id) = host.host_data().tables.tag_ids.get(tag) {
        return id as u32;
    }
    let base = host.host_data().tables.tags.len();
    if let Some(pos) = host.host_data().extra_tags.iter().position(|t| t == tag) {
        return (base + pos) as u32;
    }
    host.host_data_mut().extra_tags.push(tag.to_owned());
    (base + host.host_data().extra_tags.len() - 1) as u32
}

fn intern_record_field_host(host: &mut dyn ArenaHost, name: &str) -> u32 {
    if let Some(&id) = host.host_data().tables.record_field_ids.get(name) {
        return id as u32;
    }
    let base = host.host_data().tables.record_fields.len();
    if let Some(pos) = host
        .host_data()
        .extra_record_fields
        .iter()
        .position(|f| f == name)
    {
        return (base + pos) as u32;
    }
    host.host_data_mut()
        .extra_record_fields
        .push(name.to_owned());
    (base + host.host_data().extra_record_fields.len() - 1) as u32
}

pub(crate) fn marshal_reg(
    host: &mut dyn ArenaHost,
    heap: &Heap,
    bytecode: &EnginePrepared,
    execution: usize,
    reg: &RegVal,
) -> Result<u64, RegionBailoutKind> {
    match reg {
        RegVal::StaticClosure(code) => {
            let tid = host
                .host_data()
                .tables
                .code_to_table
                .get(*code)
                .copied()
                .unwrap_or(UNKNOWN_TABLE_IDX);
            Ok(val_static_closure(*code as u32, tid))
        }
        other => {
            let val = other
                .value_rep()
                .map_err(|_| RegionBailoutKind::UnrepresentableValue)?;
            marshal_value(host, heap, bytecode, execution, &val)
        }
    }
}

enum MarshalWork<'a> {
    Visit(&'a Value),
    BuildTagged {
        tag: &'a str,
        ord: u32,
        count: usize,
        is_aggregate: bool,
    },
    BuildListSlice {
        offset: u32,
        len: u32,
    },
    BuildRecord {
        fids: Vec<u32>,
    },
    BuildClosure {
        tid: u32,
        code_idx: u32,
        count: usize,
    },
    BuildDict {
        entries: Vec<(u32, bool)>,
    },
    BuildBoxedAgg,
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive iterative Value-to-Val64 marshaler across all heap representations"
)]
fn marshal_value<'a>(
    host: &mut dyn ArenaHost,
    heap: &'a Heap,
    bytecode: &EnginePrepared,
    execution: usize,
    root: &'a Value,
) -> Result<u64, RegionBailoutKind> {
    let mut work = vec![MarshalWork::Visit(root)];
    let mut results: Vec<u64> = Vec::new();
    while let Some(task) = work.pop() {
        match task {
            MarshalWork::Visit(val) => {
                let data = host.host_data_mut();
                data.boundary_nodes += 1;
                if let Some(budget) = data.node_budget
                    && data.boundary_nodes > budget
                {
                    return Err(RegionBailoutKind::Guard);
                }
                match val {
                    Value::Unit => results.push(val_unit()),
                    Value::Bool(b) => results.push(val_bool(*b)),
                    Value::Int(i) => results.push(val_int(*i)),
                    Value::Float(f) => {
                        let bits = f.to_bits();
                        if (bits & TAG_MASK) == TAG_MASK {
                            let ptr = host.alloc(16)?;
                            host.write_u32(ptr, OBJ_BOXED_F64);
                            host.write_u32(ptr + 4, 0);
                            host.write_u64(ptr + 8, bits);
                            results.push(val_ptr(ptr));
                        } else {
                            results.push(bits);
                        }
                    }
                    Value::Cell(handle) => {
                        if heap.cell_contents(execution, handle).is_err() {
                            return Err(RegionBailoutKind::CellIdentity);
                        }
                        let key = (handle.id(), handle.execution());
                        if let Some(&pos) = host.host_data().ext_cell_ids.get(&key) {
                            results.push(val_external_cell(pos));
                        } else {
                            let idx = u32::try_from(host.host_data().ext_cells.len())
                                .map_err(|_| RegionBailoutKind::ArenaLimit)?;
                            let data = host.host_data_mut();
                            data.ext_cells
                                .push(CellHandle::from_raw(handle.id(), handle.execution()));
                            data.ext_cell_ids.insert(key, idx);
                            results.push(val_external_cell(idx));
                        }
                    }
                    Value::Aggregate {
                        tag,
                        ordinary_fields,
                        fields,
                    } => {
                        work.push(MarshalWork::BuildTagged {
                            tag: tag.as_str(),
                            ord: *ordinary_fields as u32,
                            count: fields.len(),
                            is_aggregate: true,
                        });
                        for f in fields.iter().rev() {
                            work.push(MarshalWork::Visit(f));
                        }
                    }
                    Value::Object(tok) => {
                        let obj = heap
                            .object(tok.id())
                            .map_err(|_| RegionBailoutKind::UnrepresentableValue)?;
                        match &obj.data {
                            Data::String(s) => {
                                let bytes = s.as_bytes();
                                let size = i32::try_from(8 + bytes.len())
                                    .map_err(|_| RegionBailoutKind::ArenaLimit)?;
                                let ptr = host.alloc(size)?;
                                let hdr = if obj.ascii_state == AsciiState::Ascii {
                                    OBJ_STRING | OBJ_FLAG_STRING_ASCII
                                } else {
                                    OBJ_STRING
                                };
                                host.write_u32(ptr, hdr);
                                host.write_u32(ptr + 4, bytes.len() as u32);
                                host.write_bytes(ptr + 8, bytes);
                                results.push(val_ptr(ptr));
                            }
                            Data::Utf16(units) => {
                                let size = i32::try_from(8 + units.len() * 2)
                                    .map_err(|_| RegionBailoutKind::ArenaLimit)?;
                                let ptr = host.alloc(size)?;
                                host.write_u32(ptr, OBJ_UTF16);
                                host.write_u32(ptr + 4, units.len() as u32);
                                let mut buf = Vec::with_capacity(units.len() * 2);
                                for &u in units {
                                    buf.extend_from_slice(&u.to_le_bytes());
                                }
                                host.write_bytes(ptr + 8, &buf);
                                results.push(val_ptr(ptr));
                            }
                            Data::Tagged {
                                tag,
                                ordinary_fields,
                                fields,
                                ..
                            } => {
                                work.push(MarshalWork::BuildTagged {
                                    tag: tag.as_str(),
                                    ord: *ordinary_fields as u32,
                                    count: fields.len(),
                                    is_aggregate: false,
                                });
                                for f in fields.iter().rev() {
                                    work.push(MarshalWork::Visit(f));
                                }
                            }
                            Data::ListSlice {
                                backing,
                                offset,
                                len,
                            } => {
                                work.push(MarshalWork::BuildListSlice {
                                    offset: *offset as u32,
                                    len: *len as u32,
                                });
                                work.push(MarshalWork::Visit(backing));
                            }
                            Data::Record(fields) => {
                                let mut fids = Vec::with_capacity(fields.len());
                                for (name, _) in fields {
                                    fids.push(intern_record_field_host(host, name));
                                }
                                work.push(MarshalWork::BuildRecord { fids });
                                for (_, fval) in fields.iter().rev() {
                                    work.push(MarshalWork::Visit(fval));
                                }
                            }
                            Data::Closure {
                                execution: owner_exec,
                                code: ir_code,
                                captures,
                            } => {
                                if *owner_exec != execution {
                                    return Err(RegionBailoutKind::UnrepresentableValue);
                                }
                                let Some(&code_idx) = bytecode.code_indices.get(ir_code) else {
                                    return Err(RegionBailoutKind::Guard);
                                };
                                let tid = host
                                    .host_data()
                                    .tables
                                    .code_to_table
                                    .get(code_idx)
                                    .copied()
                                    .unwrap_or(UNKNOWN_TABLE_IDX);
                                work.push(MarshalWork::BuildClosure {
                                    tid,
                                    code_idx: code_idx as u32,
                                    count: captures.len(),
                                });
                                for c in captures.iter().rev() {
                                    work.push(MarshalWork::Visit(c));
                                }
                            }
                            Data::Dictionary(entries) => {
                                let mut meta = Vec::with_capacity(entries.len());
                                for (name, entry) in entries {
                                    let Some(fid) = host
                                        .host_data()
                                        .tables
                                        .dict_fields
                                        .iter()
                                        .position(|f| name == f)
                                    else {
                                        return Err(RegionBailoutKind::UnrepresentableValue);
                                    };
                                    let is_getter = matches!(entry, DictionaryValue::Getter(_));
                                    meta.push((fid as u32, is_getter));
                                }
                                work.push(MarshalWork::BuildDict { entries: meta });
                                for (_, entry) in entries.iter().rev() {
                                    work.push(MarshalWork::Visit(entry.value()));
                                }
                            }
                            Data::BoxedAggregate { value, .. } => {
                                work.push(MarshalWork::BuildBoxedAgg);
                                work.push(MarshalWork::Visit(value));
                            }
                            _ => return Err(RegionBailoutKind::UnrepresentableValue),
                        }
                    }
                    _ => return Err(RegionBailoutKind::UnrepresentableValue),
                }
            }
            MarshalWork::BuildTagged {
                tag,
                ord,
                count,
                is_aggregate,
            } => {
                let start = results.len() - count;
                let tag_id = intern_tag_host(host, tag);
                let out = alloc_tagged_mem(
                    host,
                    tag_id,
                    ord,
                    &results[start..],
                    is_aggregate,
                    tag == "$list",
                )?;
                results.truncate(start);
                results.push(out);
            }
            MarshalWork::BuildListSlice { offset, len } => {
                let mb = results.pop().expect("backing val");
                if !is_tagged(mb) || val_tag(mb) != TAG_PTR {
                    return Err(RegionBailoutKind::UnrepresentableValue);
                }
                let ptr = host.alloc(16)?;
                host.write_u32(ptr, OBJ_LIST_SLICE);
                host.write_u32(ptr + 4, len);
                host.write_u32(ptr + 8, val_payload32(mb));
                host.write_u32(ptr + 12, offset);
                results.push(val_ptr(ptr));
            }
            MarshalWork::BuildRecord { fids } => {
                let start = results.len() - fids.len();
                let size = i32::try_from(8 + fids.len() * 16)
                    .map_err(|_| RegionBailoutKind::ArenaLimit)?;
                let ptr = host.alloc(size)?;
                host.write_u32(ptr, OBJ_RECORD);
                host.write_u32(ptr + 4, fids.len() as u32);
                for (i, (&fid, &mv)) in fids.iter().zip(&results[start..]).enumerate() {
                    let base = ptr + 8 + (i as u32) * 16;
                    host.write_u32(base, fid);
                    host.write_u32(base + 4, 0);
                    host.write_u64(base + 8, mv);
                }
                results.truncate(start);
                results.push(val_ptr(ptr));
            }
            MarshalWork::BuildClosure {
                tid,
                code_idx,
                count,
            } => {
                let start = results.len() - count;
                let size =
                    i32::try_from(16 + count * 8).map_err(|_| RegionBailoutKind::ArenaLimit)?;
                let ptr = host.alloc(size)?;
                host.write_u32(ptr, OBJ_CLOSURE);
                host.write_u32(ptr + 4, count as u32);
                host.write_u32(ptr + 8, tid);
                host.write_u32(ptr + 12, code_idx);
                for (i, &mv) in results[start..].iter().enumerate() {
                    host.write_u64(ptr + 16 + (i as u32) * 8, mv);
                }
                results.truncate(start);
                results.push(val_ptr(ptr));
            }
            MarshalWork::BuildDict { entries } => {
                let start = results.len() - entries.len();
                let size = i32::try_from(8 + entries.len() * 16)
                    .map_err(|_| RegionBailoutKind::ArenaLimit)?;
                let ptr = host.alloc(size)?;
                host.write_u32(ptr, OBJ_DICT);
                host.write_u32(ptr + 4, entries.len() as u32);
                for (i, (&(fid, is_getter), &mv)) in
                    entries.iter().zip(&results[start..]).enumerate()
                {
                    let base = ptr + 8 + (i as u32) * 16;
                    host.write_u32(base, fid);
                    host.write_u32(base + 4, u32::from(is_getter));
                    host.write_u64(base + 8, mv);
                }
                results.truncate(start);
                results.push(val_ptr(ptr));
            }
            MarshalWork::BuildBoxedAgg => {
                let mv = results.pop().expect("boxed inner");
                let ptr = host.alloc(16)?;
                host.write_u32(ptr, OBJ_BOXED_AGG);
                host.write_u32(ptr + 4, 0);
                host.write_u64(ptr + 8, mv);
                results.push(val_ptr(ptr));
            }
        }
    }
    Ok(results.pop().expect("marshaled root value"))
}

fn alloc_tagged_mem(
    host: &mut dyn ArenaHost,
    tag_id: u32,
    ordinary: u32,
    fields: &[u64],
    is_aggregate: bool,
    is_list: bool,
) -> Result<u64, RegionBailoutKind> {
    if !is_aggregate
        && !is_list
        && fields.len() == 1
        && ordinary == 1
        && let Some(packed) = super::layout::try_pack_nominal(tag_id, fields[0])
    {
        return Ok(packed);
    }
    let size = i32::try_from(16 + fields.len() * 8).map_err(|_| RegionBailoutKind::ArenaLimit)?;
    let ptr = host.alloc(size)?;
    let hdr0 = OBJ_TAGGED | if is_aggregate { OBJ_FLAG_AGGREGATE } else { 0 };
    host.write_u32(ptr, hdr0);
    host.write_u32(ptr + 4, tag_id);
    host.write_u32(ptr + 8, ordinary);
    host.write_u32(ptr + 12, fields.len() as u32);
    for (i, &v) in fields.iter().enumerate() {
        host.write_u64(ptr + 16 + (i as u32) * 8, v);
    }
    Ok(val_ptr(ptr))
}
