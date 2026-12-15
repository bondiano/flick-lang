//! Host -> Wasm linear-memory marshaling for native pure regions.

#![cfg(feature = "wasm-region-emit")]

use super::layout::{
    OBJ_BOXED_AGG, OBJ_CLOSURE, OBJ_DICT, OBJ_FLAG_AGGREGATE, OBJ_LIST_SLICE, OBJ_RECORD,
    OBJ_TAGGED, TAG_PTR, UNKNOWN_TABLE_IDX, is_tagged, val_bool, val_int, val_payload32, val_ptr,
    val_static_closure, val_tag, val_unit,
};
use super::runtime_marshal_ptr::marshal_ptr;
use crate::machine_state::RegVal;
use crate::native::backend::ArenaHost;
use crate::native::hooks::RegionBailoutKind;
use crate::opcode::Prepared as EnginePrepared;
use flick_vm_core::flat::{FlatHeap, FlatVal, TagId};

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

pub(super) fn intern_record_field_host(host: &mut dyn ArenaHost, name: &str) -> u32 {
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
    heap: &FlatHeap,
    bytecode: &EnginePrepared,
    execution: usize,
    reg: RegVal,
) -> Result<u64, RegionBailoutKind> {
    if let Some((code, _)) = reg.as_static_closure() {
        let tid = host
            .host_data()
            .tables
            .code_to_table
            .get(code as usize)
            .copied()
            .unwrap_or(UNKNOWN_TABLE_IDX);
        return Ok(val_static_closure(code, tid));
    }
    marshal_flat(host, heap, bytecode, execution, reg)
}

pub(super) enum MarshalWork {
    Visit(FlatVal),
    BuildTagged {
        tag: &'static str,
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
    reason = "exhaustive iterative FlatVal-to-Val64 marshaler across all heap representations"
)]
fn marshal_flat(
    host: &mut dyn ArenaHost,
    heap: &FlatHeap,
    bytecode: &EnginePrepared,
    execution: usize,
    root: FlatVal,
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
                if val.is_unit() {
                    results.push(val_unit());
                } else if let Some(b) = val.as_bool() {
                    results.push(val_bool(b));
                } else if let Some(i) = val.as_int() {
                    results.push(val_int(i));
                } else if let Some(f) = val.as_unboxed_float() {
                    results.push(f.to_bits());
                } else if let Some((code, _)) = val.as_static_closure() {
                    let code_idx = code as usize;
                    let tid = host
                        .host_data()
                        .tables
                        .code_to_table
                        .get(code_idx)
                        .copied()
                        .unwrap_or(UNKNOWN_TABLE_IDX);
                    results.push(val_static_closure(code, tid));
                } else if let Some(raw_tag) = val.as_nominal_tag_id() {
                    let tag_str = TagId::from_raw(raw_tag).as_str();
                    let tag_id = intern_tag_host(host, tag_str);
                    let out = alloc_tagged_mem(host, tag_id, 0, &[], false, false)?;
                    results.push(out);
                } else {
                    marshal_ptr(
                        host,
                        heap,
                        bytecode,
                        execution,
                        val,
                        &mut work,
                        &mut results,
                    )?;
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
