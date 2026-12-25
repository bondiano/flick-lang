//! Pointer-object traversal helper for [`super::runtime_marshal`].

#![cfg(feature = "wasm-region-emit")]

use super::layout::{
    OBJ_BOXED_F64, OBJ_FLAG_STRING_ASCII, OBJ_STRING, OBJ_UTF16, TAG_MASK, UNKNOWN_TABLE_IDX,
    val_external_cell, val_ptr,
};
use super::runtime_marshal::{MarshalWork, intern_record_field_host};
use crate::native::backend::ArenaHost;
use crate::native::hooks::RegionBailoutKind;
use crate::opcode::Prepared as EnginePrepared;
use flick_vm_core::AsciiState;
use flick_vm_core::flat::cold::{ColdObject, FlatDictVal};
use flick_vm_core::flat::{
    FlatHeap, FlatVal, OBJ_AGGREGATE, OBJ_BOXED_AGG as F_BOXED_AGG, OBJ_BOXED_F64 as F_BOXED_F64,
    OBJ_CELL, OBJ_CLOSURE as F_CLOSURE, OBJ_DICT as F_DICT, OBJ_FLAG_COLD_PAYLOAD,
    OBJ_LIST_SLICE as F_LIST_SLICE, OBJ_RECORD as F_RECORD, OBJ_STRING as F_STRING,
    OBJ_TAGGED as F_TAGGED, OBJ_UTF16 as F_UTF16, ShapeId, TagId, word0_flags, word0_kind,
    word0_slot_count, word1_aux_id, word1_meta,
};

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive FlatHeap pointer marshaler into Wasm linear memory"
)]
pub(super) fn marshal_ptr(
    host: &mut dyn ArenaHost,
    heap: &FlatHeap,
    bytecode: &EnginePrepared,
    execution: usize,
    val: FlatVal,
    work: &mut Vec<MarshalWork>,
    results: &mut Vec<u64>,
) -> Result<(), RegionBailoutKind> {
    let ptr = heap
        .check_ptr(val)
        .map_err(|_| RegionBailoutKind::UnrepresentableValue)?;
    let w0 = heap.word0(ptr);
    let w1 = heap.word1(ptr);
    let kind = word0_kind(w0);
    let cold = (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0;
    if kind != OBJ_CELL {
        host.host_data_mut().copies += 1;
    }
    match kind {
        F_BOXED_F64 => {
            if (w1 & TAG_MASK) == TAG_MASK {
                let wptr = host.alloc(16)?;
                host.write_u32(wptr, OBJ_BOXED_F64);
                host.write_u32(wptr + 4, 0);
                host.write_u64(wptr + 8, w1);
                results.push(val_ptr(wptr));
            } else {
                results.push(w1);
            }
        }
        OBJ_CELL => {
            let Some(ColdObject::Cell {
                execution: owner_exec,
                contents,
            }) = heap.cold_get(word1_aux_id(w1))
            else {
                return Err(RegionBailoutKind::UnrepresentableValue);
            };
            if *owner_exec != execution || contents.is_none() {
                return Err(RegionBailoutKind::CellIdentity);
            }
            if let Some(&pos) = host.host_data().ext_cell_ids.get(&ptr) {
                results.push(val_external_cell(pos));
            } else {
                let idx = u32::try_from(host.host_data().ext_cells.len())
                    .map_err(|_| RegionBailoutKind::ArenaLimit)?;
                let data = host.host_data_mut();
                data.ext_cells.push(val);
                data.ext_cell_ids.insert(ptr, idx);
                results.push(val_external_cell(idx));
            }
        }
        F_STRING => {
            let Some(ColdObject::String { text, ascii, .. }) = heap.cold_get(word1_aux_id(w1))
            else {
                return Err(RegionBailoutKind::UnrepresentableValue);
            };
            let bytes = text.as_bytes();
            let size = i32::try_from(8 + bytes.len()).map_err(|_| RegionBailoutKind::ArenaLimit)?;
            let wptr = host.alloc(size)?;
            let hdr = if *ascii == AsciiState::Ascii
                || (*ascii == AsciiState::Unknown && text.is_ascii())
            {
                OBJ_STRING | OBJ_FLAG_STRING_ASCII
            } else {
                OBJ_STRING
            };
            host.write_u32(wptr, hdr);
            host.write_u32(wptr + 4, bytes.len() as u32);
            host.write_bytes(wptr + 8, bytes);
            results.push(val_ptr(wptr));
        }
        F_UTF16 => {
            let Some(ColdObject::Utf16(units)) = heap.cold_get(word1_aux_id(w1)) else {
                return Err(RegionBailoutKind::UnrepresentableValue);
            };
            let size =
                i32::try_from(8 + units.len() * 2).map_err(|_| RegionBailoutKind::ArenaLimit)?;
            let wptr = host.alloc(size)?;
            host.write_u32(wptr, OBJ_UTF16);
            host.write_u32(wptr + 4, units.len() as u32);
            let mut buf = Vec::with_capacity(units.len() * 2);
            for &u in units {
                buf.extend_from_slice(&u.to_le_bytes());
            }
            host.write_bytes(wptr + 8, &buf);
            results.push(val_ptr(wptr));
        }
        F_TAGGED | OBJ_AGGREGATE => {
            let is_agg = kind == OBJ_AGGREGATE;
            if cold {
                match heap.cold_get(word1_aux_id(w1)) {
                    Some(
                        ColdObject::LargeTagged {
                            tag,
                            ordinary_fields,
                            fields,
                        }
                        | ColdObject::LargeAggregate {
                            tag,
                            ordinary_fields,
                            fields,
                        },
                    ) => {
                        work.push(MarshalWork::BuildTagged {
                            tag: tag.as_str(),
                            ord: *ordinary_fields as u32,
                            count: fields.len(),
                            is_aggregate: is_agg,
                        });
                        for &f in fields.iter().rev() {
                            work.push(MarshalWork::Visit(f));
                        }
                    }
                    _ => return Err(RegionBailoutKind::UnrepresentableValue),
                }
            } else {
                let sc = word0_slot_count(w0) as usize;
                let tag = TagId::from_raw(word1_aux_id(w1)).as_str();
                let ord = u32::from(word1_meta(w1));
                work.push(MarshalWork::BuildTagged {
                    tag,
                    ord,
                    count: sc,
                    is_aggregate: is_agg,
                });
                for i in (0..sc).rev() {
                    work.push(MarshalWork::Visit(heap.slot(ptr, i)));
                }
            }
        }
        F_LIST_SLICE => {
            let backing = heap.slot(ptr, 0);
            let offset = word1_aux_id(w1);
            let len = heap.slot(ptr, 1).raw() as u32;
            work.push(MarshalWork::BuildListSlice { offset, len });
            work.push(MarshalWork::Visit(backing));
        }
        F_RECORD => {
            if cold {
                let Some(ColdObject::LargeRecord { shape, fields }) =
                    heap.cold_get(word1_aux_id(w1))
                else {
                    return Err(RegionBailoutKind::UnrepresentableValue);
                };
                let mut fids = Vec::with_capacity(fields.len());
                for fid in shape.fields() {
                    fids.push(intern_record_field_host(host, fid.as_str()));
                }
                work.push(MarshalWork::BuildRecord { fids });
                for &fv in fields.iter().rev() {
                    work.push(MarshalWork::Visit(fv));
                }
            } else {
                let shape = ShapeId::from_raw(word1_aux_id(w1));
                let sc = word0_slot_count(w0) as usize;
                let shape_fields = shape.fields();
                let mut fids = Vec::with_capacity(sc);
                for fid in shape_fields.iter().take(sc) {
                    fids.push(intern_record_field_host(host, fid.as_str()));
                }
                work.push(MarshalWork::BuildRecord { fids });
                for i in (0..sc).rev() {
                    work.push(MarshalWork::Visit(heap.slot(ptr, i)));
                }
            }
        }
        F_CLOSURE => {
            let (owner_exec, ir_code, cap_vals): (usize, u32, Vec<FlatVal>) = if cold {
                let Some(ColdObject::LargeClosure {
                    execution: ex,
                    code,
                    captures,
                }) = heap.cold_get(word1_aux_id(w1))
                else {
                    return Err(RegionBailoutKind::UnrepresentableValue);
                };
                (*ex, *code, captures.clone())
            } else {
                let sc = word0_slot_count(w0) as usize;
                let mut caps = Vec::with_capacity(sc);
                for i in 0..sc {
                    caps.push(heap.slot(ptr, i));
                }
                (word1_meta(w1) as usize, word1_aux_id(w1), caps)
            };
            if owner_exec != execution {
                return Err(RegionBailoutKind::UnrepresentableValue);
            }
            let Some(&code_idx) = bytecode.code_indices.get(&ir_code) else {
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
                count: cap_vals.len(),
            });
            for c in cap_vals.into_iter().rev() {
                work.push(MarshalWork::Visit(c));
            }
        }
        F_DICT => {
            let Some(ColdObject::Dictionary { entries }) = heap.cold_get(word1_aux_id(w1)) else {
                return Err(RegionBailoutKind::UnrepresentableValue);
            };
            let mut meta = Vec::with_capacity(entries.len());
            for (name_id, entry) in entries {
                let name = name_id.as_str();
                let Some(fid) = host
                    .host_data()
                    .tables
                    .dict_fields
                    .iter()
                    .position(|f| name == f)
                else {
                    return Err(RegionBailoutKind::UnrepresentableValue);
                };
                let is_getter = matches!(entry, FlatDictVal::Getter(_));
                meta.push((fid as u32, is_getter));
            }
            work.push(MarshalWork::BuildDict { entries: meta });
            for (_, entry) in entries.iter().rev() {
                work.push(MarshalWork::Visit(*entry.val()));
            }
        }
        F_BOXED_AGG => {
            let Some(ColdObject::BoxedAgg { value, .. }) = heap.cold_get(word1_aux_id(w1)) else {
                return Err(RegionBailoutKind::UnrepresentableValue);
            };
            work.push(MarshalWork::BuildBoxedAgg);
            work.push(MarshalWork::Visit(*value));
        }
        _ => return Err(RegionBailoutKind::UnrepresentableValue),
    }
    Ok(())
}
