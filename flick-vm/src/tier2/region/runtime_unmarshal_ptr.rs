//! Pointer object decoding for iterative Wasm -> `tier0::Heap` unmarshaling.

#![cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]

use std::str;

use wasmtime::Store;

use super::layout::{
    OBJ_BOXED_AGG, OBJ_BOXED_F64, OBJ_CLOSURE, OBJ_DICT, OBJ_FLAG_AGGREGATE, OBJ_I64,
    OBJ_KIND_MASK, OBJ_LIST_SLICE, OBJ_RECORD, OBJ_STRING, OBJ_TAGGED, OBJ_U64, OBJ_UTF16, val_ptr,
};
use super::runtime::{HostState, read_u32_mem, read_u64_mem};
use super::runtime_unmarshal::UnmarshalWork;
use crate::tier0::{Data, Heap, Value};
use crate::tier1::opcode::Prepared as Tier1Prepared;
use crate::tier2::hooks::RegionBailoutKind;

#[expect(
    clippy::too_many_lines,
    reason = "iterative pointer object decoder pushes work items without Rust stack recursion"
)]
pub(super) fn visit_ptr(
    store: &Store<HostState>,
    mem: wasmtime::Memory,
    heap: &mut Heap,
    bytecode: &Tier1Prepared,
    ptr: u32,
    work: &mut Vec<UnmarshalWork>,
    results: &mut Vec<Value>,
) -> Result<(), RegionBailoutKind> {
    let hdr0 = read_u32_mem(mem, store, ptr).ok_or(RegionBailoutKind::Trap)?;
    let kind = hdr0 & OBJ_KIND_MASK;
    let aux = read_u32_mem(mem, store, ptr + 4).ok_or(RegionBailoutKind::Trap)?;
    match kind {
        OBJ_STRING => {
            let start = (ptr + 8) as usize;
            let end = start + aux as usize;
            let bytes = mem
                .data(store)
                .get(start..end)
                .ok_or(RegionBailoutKind::Trap)?;
            let s = str::from_utf8(bytes)
                .map_err(|_| RegionBailoutKind::UnrepresentableValue)?
                .to_owned();
            let val = heap
                .try_allocate(Data::String(s))
                .map_err(|_| RegionBailoutKind::Guard)?;
            results.push(val);
        }
        OBJ_UTF16 => {
            let start = (ptr + 8) as usize;
            let len = aux as usize;
            let raw = mem
                .data(store)
                .get(start..start + len * 2)
                .ok_or(RegionBailoutKind::Trap)?;
            let mut units = Vec::with_capacity(len);
            for i in 0..len {
                units.push(u16::from_le_bytes([raw[i * 2], raw[i * 2 + 1]]));
            }
            let val = heap
                .try_allocate(Data::Utf16(units))
                .map_err(|_| RegionBailoutKind::Guard)?;
            results.push(val);
        }
        OBJ_BOXED_F64 => {
            let bits = read_u64_mem(mem, store, ptr + 8).ok_or(RegionBailoutKind::Trap)?;
            results.push(Value::Float(f64::from_bits(bits)));
        }
        OBJ_I64 => {
            let bits = read_u64_mem(mem, store, ptr + 8).ok_or(RegionBailoutKind::Trap)?;
            results.push(Value::Int64(bits as i64));
        }
        OBJ_U64 => {
            let bits = read_u64_mem(mem, store, ptr + 8).ok_or(RegionBailoutKind::Trap)?;
            results.push(Value::UInt64(bits));
        }
        OBJ_TAGGED => {
            let tag = resolve_tag(store, aux)?;
            let ord = read_u32_mem(mem, store, ptr + 8).ok_or(RegionBailoutKind::Trap)?;
            let tot = read_u32_mem(mem, store, ptr + 12).ok_or(RegionBailoutKind::Trap)?;
            work.push(UnmarshalWork::BuildTagged {
                tag,
                ord: ord as usize,
                tot: tot as usize,
                is_aggregate: (hdr0 & OBJ_FLAG_AGGREGATE) != 0,
            });
            for i in (0..tot).rev() {
                let fv =
                    read_u64_mem(mem, store, ptr + 16 + i * 8).ok_or(RegionBailoutKind::Trap)?;
                work.push(UnmarshalWork::Visit(fv));
            }
        }
        OBJ_RECORD => {
            let mut names = Vec::with_capacity(aux as usize);
            let mut vals = Vec::with_capacity(aux as usize);
            for i in 0..aux {
                let base = ptr + 8 + i * 16;
                let fid = read_u32_mem(mem, store, base).ok_or(RegionBailoutKind::Trap)?;
                let fv = read_u64_mem(mem, store, base + 8).ok_or(RegionBailoutKind::Trap)?;
                names.push(resolve_record_field(store, fid)?);
                vals.push(fv);
            }
            work.push(UnmarshalWork::BuildRecord { names });
            for fv in vals.into_iter().rev() {
                work.push(UnmarshalWork::Visit(fv));
            }
        }
        OBJ_CLOSURE => {
            let code_idx = read_u32_mem(mem, store, ptr + 12).ok_or(RegionBailoutKind::Trap)?;
            let code_idx = code_idx as usize;
            if code_idx >= bytecode.ir_codes.len() {
                return Err(RegionBailoutKind::UnrepresentableValue);
            }
            work.push(UnmarshalWork::BuildClosure {
                code_idx,
                count: aux as usize,
            });
            for i in (0..aux).rev() {
                let cv =
                    read_u64_mem(mem, store, ptr + 16 + i * 8).ok_or(RegionBailoutKind::Trap)?;
                work.push(UnmarshalWork::Visit(cv));
            }
        }
        OBJ_DICT => {
            let mut meta = Vec::with_capacity(aux as usize);
            let mut vals = Vec::with_capacity(aux as usize);
            for i in 0..aux {
                let base = ptr + 8 + i * 16;
                let fid = read_u32_mem(mem, store, base).ok_or(RegionBailoutKind::Trap)?;
                let is_getter_raw =
                    read_u32_mem(mem, store, base + 4).ok_or(RegionBailoutKind::Trap)?;
                let fv = read_u64_mem(mem, store, base + 8).ok_or(RegionBailoutKind::Trap)?;
                let name = store
                    .data()
                    .tables
                    .dict_fields
                    .get(fid as usize)
                    .cloned()
                    .ok_or(RegionBailoutKind::UnrepresentableValue)?;
                meta.push((name, is_getter_raw != 0));
                vals.push(fv);
            }
            work.push(UnmarshalWork::BuildDict { entries: meta });
            for fv in vals.into_iter().rev() {
                work.push(UnmarshalWork::Visit(fv));
            }
        }
        OBJ_LIST_SLICE => {
            let backing_ptr = read_u32_mem(mem, store, ptr + 8).ok_or(RegionBailoutKind::Trap)?;
            let off = read_u32_mem(mem, store, ptr + 12).ok_or(RegionBailoutKind::Trap)?;
            work.push(UnmarshalWork::BuildListSlice {
                offset: off as usize,
                len: aux as usize,
            });
            work.push(UnmarshalWork::Visit(val_ptr(backing_ptr)));
        }
        OBJ_BOXED_AGG => {
            let fv = read_u64_mem(mem, store, ptr + 8).ok_or(RegionBailoutKind::Trap)?;
            work.push(UnmarshalWork::BuildBoxedAgg);
            work.push(UnmarshalWork::Visit(fv));
        }
        _ => return Err(RegionBailoutKind::UnrepresentableValue),
    }
    Ok(())
}

pub(super) fn resolve_tag(
    store: &Store<HostState>,
    tag_id: u32,
) -> Result<String, RegionBailoutKind> {
    let idx = tag_id as usize;
    if let Some(s) = store.data().tables.tags.get(idx) {
        return Ok(s.clone());
    }
    let base = store.data().tables.tags.len();
    store
        .data()
        .extra_tags
        .get(idx - base)
        .cloned()
        .ok_or(RegionBailoutKind::UnrepresentableValue)
}

fn resolve_record_field(store: &Store<HostState>, fid: u32) -> Result<String, RegionBailoutKind> {
    let idx = fid as usize;
    if let Some(s) = store.data().tables.record_fields.get(idx) {
        return Ok(s.clone());
    }
    let base = store.data().tables.record_fields.len();
    store
        .data()
        .extra_record_fields
        .get(idx - base)
        .cloned()
        .ok_or(RegionBailoutKind::UnrepresentableValue)
}
