//! Wasm linear-memory -> [`FlatHeap`] unmarshaling for native pure regions.

#![cfg(feature = "wasm-region-emit")]

use super::layout::{
    TAG_BOOL, TAG_EXTERNAL_CELL, TAG_INT, TAG_MASK, TAG_NOMINAL, TAG_PTR, TAG_STATIC_CLOSURE,
    TAG_UNIT, UNKNOWN_TABLE_IDX, is_tagged, nominal_inner_tag, nominal_tag_id, val_payload32,
    val_tag,
};
use super::runtime_unmarshal_ptr::{resolve_tag, visit_ptr};
use crate::machine_state::RegVal;
use crate::native::backend::ArenaHost;
use crate::native::hooks::RegionBailoutKind;
use crate::opcode::Prepared as EnginePrepared;
use flick_vm_core::DictLabelId;
use flick_vm_core::flat::cold::FlatDictVal;
use flick_vm_core::flat::{FieldId, FlatHeap, FlatVal, TagId};

pub(crate) fn unmarshal_reg(
    host: &dyn ArenaHost,
    heap: &mut FlatHeap,
    bytecode: &EnginePrepared,
    execution: usize,
    v: u64,
    nodes_visited: &mut usize,
) -> Result<RegVal, RegionBailoutKind> {
    if is_tagged(v) && val_tag(v) == TAG_STATIC_CLOSURE {
        let code_idx = val_payload32(v);
        if (code_idx as usize) < bytecode.functions.len() {
            return Ok(FlatVal::static_closure(code_idx, UNKNOWN_TABLE_IDX));
        }
        return Err(RegionBailoutKind::UnrepresentableValue);
    }
    unmarshal_val(host, heap, bytecode, execution, v, nodes_visited)
}

pub(super) enum UnmarshalWork {
    Visit(u64),
    BuildTagged {
        tag: String,
        ord: usize,
        tot: usize,
        is_aggregate: bool,
    },
    BuildRecord {
        names: Vec<String>,
    },
    BuildClosure {
        code_idx: usize,
        count: usize,
    },
    BuildDict {
        entries: Vec<(String, bool)>,
    },
    BuildListSlice {
        offset: usize,
        len: usize,
    },
    BuildBoxedAgg,
}

#[expect(
    clippy::too_many_lines,
    reason = "iterative Val64-to-FlatVal worklist unmarshaler"
)]
fn unmarshal_val(
    host: &dyn ArenaHost,
    heap: &mut FlatHeap,
    bytecode: &EnginePrepared,
    execution: usize,
    root: u64,
    nodes_visited: &mut usize,
) -> Result<FlatVal, RegionBailoutKind> {
    let mut work = vec![UnmarshalWork::Visit(root)];
    let mut results: Vec<FlatVal> = Vec::new();
    let fail =
        |heap: &mut FlatHeap, results: Vec<FlatVal>, err: RegionBailoutKind| -> RegionBailoutKind {
            let _ = heap.drop_values(results);
            let _ = heap.take_byte_limit_exceeded();
            err
        };

    while let Some(task) = work.pop() {
        if heap.byte_limit_hit() {
            return Err(fail(heap, results, RegionBailoutKind::Guard));
        }
        match task {
            UnmarshalWork::Visit(v) => {
                *nodes_visited += 1;
                if !is_tagged(v) {
                    results.push(heap.from_float(f64::from_bits(v)));
                    continue;
                }
                match val_tag(v) {
                    TAG_UNIT => results.push(FlatVal::UNIT),
                    TAG_BOOL => results.push(FlatVal::from_bool(val_payload32(v) != 0)),
                    TAG_INT => results.push(FlatVal::from_int(val_payload32(v) as i32)),
                    TAG_EXTERNAL_CELL => {
                        let idx = val_payload32(v) as usize;
                        let Some(&cell_val) = host.host_data().ext_cells.get(idx) else {
                            return Err(fail(heap, results, RegionBailoutKind::CellIdentity));
                        };
                        let Ok(dup) = heap.dup(cell_val) else {
                            return Err(fail(heap, results, RegionBailoutKind::CellIdentity));
                        };
                        results.push(dup);
                    }
                    TAG_STATIC_CLOSURE => {
                        let code_idx = val_payload32(v) as usize;
                        let Some(&ir_code) = bytecode.ir_codes.get(code_idx) else {
                            return Err(fail(
                                heap,
                                results,
                                RegionBailoutKind::UnrepresentableValue,
                            ));
                        };
                        results.push(heap.alloc_closure(execution, ir_code, &[]));
                    }
                    TAG_NOMINAL => {
                        let tag_id = nominal_tag_id(v);
                        let tag = match resolve_tag(host, tag_id) {
                            Ok(t) => t,
                            Err(err) => return Err(fail(heap, results, err)),
                        };
                        let itag = nominal_inner_tag(v);
                        let inner_v = TAG_MASK | (itag << 46) | u64::from(val_payload32(v));
                        work.push(UnmarshalWork::BuildTagged {
                            tag,
                            ord: 1,
                            tot: 1,
                            is_aggregate: false,
                        });
                        work.push(UnmarshalWork::Visit(inner_v));
                    }
                    TAG_PTR => {
                        let ptr = val_payload32(v);
                        if let Err(err) =
                            visit_ptr(host, heap, bytecode, ptr, &mut work, &mut results)
                        {
                            return Err(fail(heap, results, err));
                        }
                    }
                    _ => {
                        return Err(fail(heap, results, RegionBailoutKind::UnrepresentableValue));
                    }
                }
            }
            UnmarshalWork::BuildTagged {
                tag,
                ord,
                tot,
                is_aggregate,
            } => {
                let start = results.len() - tot;
                let vals: Vec<FlatVal> = results.drain(start..).collect();
                let tag_id = TagId::intern(&tag);
                if is_aggregate {
                    results.push(heap.alloc_aggregate(tag_id, ord, &vals));
                } else {
                    results.push(heap.construct_tagged(tag_id, ord, &vals));
                }
            }
            UnmarshalWork::BuildRecord { names } => {
                let start = results.len() - names.len();
                let vals: Vec<FlatVal> = results.drain(start..).collect();
                let pairs: Vec<(FieldId, FlatVal)> = names
                    .into_iter()
                    .zip(vals)
                    .map(|(n, v)| (FieldId::intern(&n), v))
                    .collect();
                results.push(heap.alloc_record_named(pairs));
            }
            UnmarshalWork::BuildClosure { code_idx, count } => {
                let start = results.len() - count;
                let caps: Vec<FlatVal> = results.drain(start..).collect();
                let ir_code = bytecode.ir_codes[code_idx];
                results.push(heap.alloc_closure(execution, ir_code, &caps));
            }
            UnmarshalWork::BuildDict { entries } => {
                let start = results.len() - entries.len();
                let vals: Vec<FlatVal> = results.drain(start..).collect();
                let dict_entries: Vec<(DictLabelId, FlatDictVal)> = entries
                    .into_iter()
                    .zip(vals)
                    .map(|((name, is_getter), val)| {
                        let dv = if is_getter {
                            FlatDictVal::Getter(val)
                        } else {
                            FlatDictVal::Value(val)
                        };
                        (DictLabelId::intern(&name), dv)
                    })
                    .collect();
                results.push(heap.alloc_dict(dict_entries));
            }
            UnmarshalWork::BuildListSlice { offset, len } => {
                let backing = results.pop().expect("backing list");
                if !backing.is_ptr() {
                    let _ = heap.drop_val(backing);
                    return Err(fail(heap, results, RegionBailoutKind::Guard));
                }
                results.push(heap.alloc_list_slice(backing, offset, len));
            }
            UnmarshalWork::BuildBoxedAgg => {
                let inner = results.pop().expect("boxed inner");
                results.push(heap.alloc_boxed_agg(inner, None));
            }
        }
    }
    if heap.byte_limit_hit() {
        return Err(fail(heap, results, RegionBailoutKind::Guard));
    }
    Ok(results.pop().expect("unmarshaled root value"))
}
