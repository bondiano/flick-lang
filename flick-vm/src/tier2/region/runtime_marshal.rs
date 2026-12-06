//! Host -> Wasm linear-memory marshaling for Tier-2 pure regions.

#![cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]

use wasmtime::Store;

use super::layout::{
    OBJ_BOXED_AGG, OBJ_BOXED_F64, OBJ_CLOSURE, OBJ_DICT, OBJ_FLAG_AGGREGATE, OBJ_LIST_SLICE,
    OBJ_RECORD, OBJ_STRING, OBJ_TAGGED, OBJ_UTF16, TAG_MASK, TAG_PTR, UNKNOWN_TABLE_IDX, is_tagged,
    val_bool, val_external_cell, val_int, val_payload32, val_ptr, val_static_closure, val_tag,
    val_unit,
};
use super::runtime::{HostState, write_u32_mem, write_u64_mem};
use crate::tier0::{CellHandle, Data, DictionaryValue, Heap, Value};
use crate::tier1::machine_state::RegVal;
use crate::tier1::opcode::Prepared as Tier1Prepared;
use crate::tier2::hooks::RegionBailoutKind;

fn arena_alloc_host(store: &mut Store<HostState>, size: i32) -> Result<u32, RegionBailoutKind> {
    let Some(alloc) = store.data().alloc_fn.clone() else {
        return Err(RegionBailoutKind::Trap);
    };
    let ptr = alloc
        .call(&mut *store, size)
        .map_err(|_| RegionBailoutKind::Trap)?;
    if ptr <= 0 {
        return Err(RegionBailoutKind::ArenaLimit);
    }
    Ok(ptr as u32)
}

fn intern_tag_host(store: &mut Store<HostState>, tag: &str) -> u32 {
    if let Some(&id) = store.data().tables.tag_ids.get(tag) {
        return id as u32;
    }
    let base = store.data().tables.tags.len();
    if let Some(pos) = store.data().extra_tags.iter().position(|t| t == tag) {
        return (base + pos) as u32;
    }
    store.data_mut().extra_tags.push(tag.to_owned());
    (base + store.data().extra_tags.len() - 1) as u32
}

fn intern_record_field_host(store: &mut Store<HostState>, name: &str) -> u32 {
    if let Some(&id) = store.data().tables.record_field_ids.get(name) {
        return id as u32;
    }
    let base = store.data().tables.record_fields.len();
    if let Some(pos) = store
        .data()
        .extra_record_fields
        .iter()
        .position(|f| f == name)
    {
        return (base + pos) as u32;
    }
    store.data_mut().extra_record_fields.push(name.to_owned());
    (base + store.data().extra_record_fields.len() - 1) as u32
}

pub(crate) fn marshal_reg(
    store: &mut Store<HostState>,
    mem: wasmtime::Memory,
    heap: &Heap,
    bytecode: &Tier1Prepared,
    execution: usize,
    reg: &RegVal,
) -> Result<u64, RegionBailoutKind> {
    match reg {
        RegVal::StaticClosure(code) => {
            let tid = store
                .data()
                .tables
                .code_to_table
                .get(*code)
                .copied()
                .unwrap_or(UNKNOWN_TABLE_IDX);
            Ok(val_static_closure(*code as u32, tid))
        }
        RegVal::Value(val) => marshal_value(store, mem, heap, bytecode, execution, val),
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
    store: &mut Store<HostState>,
    mem: wasmtime::Memory,
    heap: &'a Heap,
    bytecode: &Tier1Prepared,
    execution: usize,
    root: &'a Value,
) -> Result<u64, RegionBailoutKind> {
    let mut work = vec![MarshalWork::Visit(root)];
    let mut results: Vec<u64> = Vec::new();
    while let Some(task) = work.pop() {
        match task {
            MarshalWork::Visit(val) => {
                store.data_mut().boundary_nodes += 1;
                match val {
                    Value::Unit => results.push(val_unit()),
                    Value::Bool(b) => results.push(val_bool(*b)),
                    Value::Int(i) => results.push(val_int(*i)),
                    Value::Float(f) => {
                        let bits = f.to_bits();
                        if (bits & TAG_MASK) == TAG_MASK {
                            let ptr = arena_alloc_host(store, 16)?;
                            write_u32_mem(mem, store, ptr, OBJ_BOXED_F64);
                            write_u32_mem(mem, store, ptr + 4, 0);
                            write_u64_mem(mem, store, ptr + 8, bits);
                            results.push(val_ptr(ptr));
                        } else {
                            results.push(bits);
                        }
                    }
                    Value::Cell(handle) => {
                        if heap.cell_contents(execution, handle).is_err() {
                            return Err(RegionBailoutKind::CellIdentity);
                        }
                        if let Some(pos) = store
                            .data()
                            .ext_cells
                            .iter()
                            .position(|c| c.id == handle.id && c.execution == handle.execution)
                        {
                            results.push(val_external_cell(pos as u32));
                        } else {
                            let idx = store.data().ext_cells.len() as u32;
                            store.data_mut().ext_cells.push(CellHandle {
                                id: handle.id,
                                execution: handle.execution,
                            });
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
                            .object(tok.id)
                            .map_err(|_| RegionBailoutKind::UnrepresentableValue)?;
                        match &obj.data {
                            Data::String(s) => {
                                let bytes = s.as_bytes();
                                let size = i32::try_from(8 + bytes.len())
                                    .map_err(|_| RegionBailoutKind::ArenaLimit)?;
                                let ptr = arena_alloc_host(store, size)?;
                                write_u32_mem(mem, store, ptr, OBJ_STRING);
                                write_u32_mem(mem, store, ptr + 4, bytes.len() as u32);
                                mem.data_mut(&mut *store)
                                    [(ptr + 8) as usize..(ptr + 8) as usize + bytes.len()]
                                    .copy_from_slice(bytes);
                                results.push(val_ptr(ptr));
                            }
                            Data::Utf16(units) => {
                                let size = i32::try_from(8 + units.len() * 2)
                                    .map_err(|_| RegionBailoutKind::ArenaLimit)?;
                                let ptr = arena_alloc_host(store, size)?;
                                write_u32_mem(mem, store, ptr, OBJ_UTF16);
                                write_u32_mem(mem, store, ptr + 4, units.len() as u32);
                                let dst = &mut mem.data_mut(&mut *store)
                                    [(ptr + 8) as usize..(ptr + 8) as usize + units.len() * 2];
                                for (i, &u) in units.iter().enumerate() {
                                    dst[i * 2..i * 2 + 2].copy_from_slice(&u.to_le_bytes());
                                }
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
                                    fids.push(intern_record_field_host(store, name));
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
                                let tid = store
                                    .data()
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
                                    let Some(fid) = store
                                        .data()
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
                let tag_id = intern_tag_host(store, tag);
                let out = alloc_tagged_mem(
                    store,
                    mem,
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
                let ptr = arena_alloc_host(store, 16)?;
                write_u32_mem(mem, store, ptr, OBJ_LIST_SLICE);
                write_u32_mem(mem, store, ptr + 4, len);
                write_u32_mem(mem, store, ptr + 8, val_payload32(mb));
                write_u32_mem(mem, store, ptr + 12, offset);
                results.push(val_ptr(ptr));
            }
            MarshalWork::BuildRecord { fids } => {
                let start = results.len() - fids.len();
                let size = i32::try_from(8 + fids.len() * 16)
                    .map_err(|_| RegionBailoutKind::ArenaLimit)?;
                let ptr = arena_alloc_host(store, size)?;
                write_u32_mem(mem, store, ptr, OBJ_RECORD);
                write_u32_mem(mem, store, ptr + 4, fids.len() as u32);
                for (i, (&fid, &mv)) in fids.iter().zip(&results[start..]).enumerate() {
                    let base = ptr + 8 + (i as u32) * 16;
                    write_u32_mem(mem, store, base, fid);
                    write_u32_mem(mem, store, base + 4, 0);
                    write_u64_mem(mem, store, base + 8, mv);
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
                let ptr = arena_alloc_host(store, size)?;
                write_u32_mem(mem, store, ptr, OBJ_CLOSURE);
                write_u32_mem(mem, store, ptr + 4, count as u32);
                write_u32_mem(mem, store, ptr + 8, tid);
                write_u32_mem(mem, store, ptr + 12, code_idx);
                for (i, &mv) in results[start..].iter().enumerate() {
                    write_u64_mem(mem, store, ptr + 16 + (i as u32) * 8, mv);
                }
                results.truncate(start);
                results.push(val_ptr(ptr));
            }
            MarshalWork::BuildDict { entries } => {
                let start = results.len() - entries.len();
                let size = i32::try_from(8 + entries.len() * 16)
                    .map_err(|_| RegionBailoutKind::ArenaLimit)?;
                let ptr = arena_alloc_host(store, size)?;
                write_u32_mem(mem, store, ptr, OBJ_DICT);
                write_u32_mem(mem, store, ptr + 4, entries.len() as u32);
                for (i, (&(fid, is_getter), &mv)) in
                    entries.iter().zip(&results[start..]).enumerate()
                {
                    let base = ptr + 8 + (i as u32) * 16;
                    write_u32_mem(mem, store, base, fid);
                    write_u32_mem(mem, store, base + 4, u32::from(is_getter));
                    write_u64_mem(mem, store, base + 8, mv);
                }
                results.truncate(start);
                results.push(val_ptr(ptr));
            }
            MarshalWork::BuildBoxedAgg => {
                let mv = results.pop().expect("boxed inner");
                let ptr = arena_alloc_host(store, 16)?;
                write_u32_mem(mem, store, ptr, OBJ_BOXED_AGG);
                write_u32_mem(mem, store, ptr + 4, 0);
                write_u64_mem(mem, store, ptr + 8, mv);
                results.push(val_ptr(ptr));
            }
        }
    }
    Ok(results.pop().expect("marshaled root value"))
}

fn alloc_tagged_mem(
    store: &mut Store<HostState>,
    mem: wasmtime::Memory,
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
    let ptr = arena_alloc_host(store, size)?;
    let hdr0 = OBJ_TAGGED | if is_aggregate { OBJ_FLAG_AGGREGATE } else { 0 };
    write_u32_mem(mem, store, ptr, hdr0);
    write_u32_mem(mem, store, ptr + 4, tag_id);
    write_u32_mem(mem, store, ptr + 8, ordinary);
    write_u32_mem(mem, store, ptr + 12, fields.len() as u32);
    for (i, &v) in fields.iter().enumerate() {
        write_u64_mem(mem, store, ptr + 16 + (i as u32) * 8, v);
    }
    Ok(val_ptr(ptr))
}
