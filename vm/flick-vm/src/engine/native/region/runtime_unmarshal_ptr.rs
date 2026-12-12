//! Pointer object decoding for iterative Wasm -> `reference::Heap` unmarshaling.

#![cfg(feature = "wasm-region-emit")]

use std::str;

use super::layout::{
    OBJ_BOXED_AGG, OBJ_BOXED_F64, OBJ_CLOSURE, OBJ_DICT, OBJ_FLAG_AGGREGATE, OBJ_FLAG_STRING_ASCII,
    OBJ_I64, OBJ_KIND_MASK, OBJ_LIST_SLICE, OBJ_RECORD, OBJ_STRING, OBJ_TAGGED, OBJ_U64, OBJ_UTF16,
    val_ptr,
};
use super::runtime_unmarshal::UnmarshalWork;
use crate::engine::native::backend::ArenaHost;
use crate::engine::native::hooks::RegionBailoutKind;
use crate::engine::opcode::Prepared as EnginePrepared;
use crate::reference::{AsciiState, Data, Heap, Value};

#[expect(
    clippy::too_many_lines,
    reason = "iterative pointer object decoder pushes work items without Rust stack recursion"
)]
pub(super) fn visit_ptr(
    host: &dyn ArenaHost,
    heap: &mut Heap,
    bytecode: &EnginePrepared,
    ptr: u32,
    work: &mut Vec<UnmarshalWork>,
    results: &mut Vec<Value>,
) -> Result<(), RegionBailoutKind> {
    let hdr0 = host.read_u32(ptr).ok_or(RegionBailoutKind::Trap)?;
    let kind = hdr0 & OBJ_KIND_MASK;
    let aux = host.read_u32(ptr + 4).ok_or(RegionBailoutKind::Trap)?;
    match kind {
        OBJ_STRING => {
            let bytes = host
                .read_bytes(ptr + 8, aux as usize)
                .ok_or(RegionBailoutKind::Trap)?;
            let s = str::from_utf8(&bytes)
                .map_err(|_| RegionBailoutKind::UnrepresentableValue)?
                .to_owned();
            let ascii_state = if (hdr0 & OBJ_FLAG_STRING_ASCII) != 0 {
                AsciiState::Ascii
            } else {
                AsciiState::Unknown
            };
            let val = heap
                .try_alloc_string(s, ascii_state)
                .map_err(|_| RegionBailoutKind::Guard)?;
            results.push(val);
        }
        OBJ_UTF16 => {
            let len = aux as usize;
            let raw = host
                .read_bytes(ptr + 8, len * 2)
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
            let bits = host.read_u64(ptr + 8).ok_or(RegionBailoutKind::Trap)?;
            results.push(Value::Float(f64::from_bits(bits)));
        }
        OBJ_I64 => {
            let bits = host.read_u64(ptr + 8).ok_or(RegionBailoutKind::Trap)?;
            results.push(Value::Int64(bits as i64));
        }
        OBJ_U64 => {
            let bits = host.read_u64(ptr + 8).ok_or(RegionBailoutKind::Trap)?;
            results.push(Value::UInt64(bits));
        }
        OBJ_TAGGED => {
            let tag = resolve_tag(host, aux)?;
            let ord = host.read_u32(ptr + 8).ok_or(RegionBailoutKind::Trap)?;
            let tot = host.read_u32(ptr + 12).ok_or(RegionBailoutKind::Trap)?;
            work.push(UnmarshalWork::BuildTagged {
                tag,
                ord: ord as usize,
                tot: tot as usize,
                is_aggregate: (hdr0 & OBJ_FLAG_AGGREGATE) != 0,
            });
            for i in (0..tot).rev() {
                let fv = host
                    .read_u64(ptr + 16 + i * 8)
                    .ok_or(RegionBailoutKind::Trap)?;
                work.push(UnmarshalWork::Visit(fv));
            }
        }
        OBJ_RECORD => {
            let mut names = Vec::with_capacity(aux as usize);
            let mut vals = Vec::with_capacity(aux as usize);
            for i in 0..aux {
                let base = ptr + 8 + i * 16;
                let fid = host.read_u32(base).ok_or(RegionBailoutKind::Trap)?;
                let fv = host.read_u64(base + 8).ok_or(RegionBailoutKind::Trap)?;
                names.push(resolve_record_field(host, fid)?);
                vals.push(fv);
            }
            work.push(UnmarshalWork::BuildRecord { names });
            for fv in vals.into_iter().rev() {
                work.push(UnmarshalWork::Visit(fv));
            }
        }
        OBJ_CLOSURE => {
            let code_idx = host.read_u32(ptr + 12).ok_or(RegionBailoutKind::Trap)? as usize;
            if code_idx >= bytecode.ir_codes.len() {
                return Err(RegionBailoutKind::UnrepresentableValue);
            }
            work.push(UnmarshalWork::BuildClosure {
                code_idx,
                count: aux as usize,
            });
            for i in (0..aux).rev() {
                let cv = host
                    .read_u64(ptr + 16 + i * 8)
                    .ok_or(RegionBailoutKind::Trap)?;
                work.push(UnmarshalWork::Visit(cv));
            }
        }
        OBJ_DICT => {
            let mut meta = Vec::with_capacity(aux as usize);
            let mut vals = Vec::with_capacity(aux as usize);
            for i in 0..aux {
                let base = ptr + 8 + i * 16;
                let fid = host.read_u32(base).ok_or(RegionBailoutKind::Trap)?;
                let is_getter_raw = host.read_u32(base + 4).ok_or(RegionBailoutKind::Trap)?;
                let fv = host.read_u64(base + 8).ok_or(RegionBailoutKind::Trap)?;
                let name = host
                    .host_data()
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
            let backing_ptr = host.read_u32(ptr + 8).ok_or(RegionBailoutKind::Trap)?;
            let off = host.read_u32(ptr + 12).ok_or(RegionBailoutKind::Trap)?;
            work.push(UnmarshalWork::BuildListSlice {
                offset: off as usize,
                len: aux as usize,
            });
            work.push(UnmarshalWork::Visit(val_ptr(backing_ptr)));
        }
        OBJ_BOXED_AGG => {
            let fv = host.read_u64(ptr + 8).ok_or(RegionBailoutKind::Trap)?;
            work.push(UnmarshalWork::BuildBoxedAgg);
            work.push(UnmarshalWork::Visit(fv));
        }
        _ => return Err(RegionBailoutKind::UnrepresentableValue),
    }
    Ok(())
}

pub(super) fn resolve_tag(host: &dyn ArenaHost, tag_id: u32) -> Result<String, RegionBailoutKind> {
    let idx = tag_id as usize;
    let data = host.host_data();
    if let Some(s) = data.tables.tags.get(idx) {
        return Ok(s.clone());
    }
    let base = data.tables.tags.len();
    data.extra_tags
        .get(idx - base)
        .cloned()
        .ok_or(RegionBailoutKind::UnrepresentableValue)
}

fn resolve_record_field(host: &dyn ArenaHost, fid: u32) -> Result<String, RegionBailoutKind> {
    let idx = fid as usize;
    let data = host.host_data();
    if let Some(s) = data.tables.record_fields.get(idx) {
        return Ok(s.clone());
    }
    let base = data.tables.record_fields.len();
    data.extra_record_fields
        .get(idx - base)
        .cloned()
        .ok_or(RegionBailoutKind::UnrepresentableValue)
}
