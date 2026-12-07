//! Wasm linear-memory -> `tier0::Heap` unmarshaling for Tier-2 pure regions.

#![cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]

use wasmtime::Store;

use super::layout::{
    TAG_BOOL, TAG_EXTERNAL_CELL, TAG_INT, TAG_MASK, TAG_NOMINAL, TAG_PTR, TAG_STATIC_CLOSURE,
    TAG_UNIT, is_tagged, nominal_inner_tag, nominal_tag_id, val_payload32, val_tag,
};
use super::runtime::HostState;
use super::runtime_unmarshal_ptr::{resolve_tag, visit_ptr};
use crate::tier0::{CellHandle, Data, DictLabelId, DictionaryValue, Heap, Value};
use crate::tier1::machine_state::RegVal;
use crate::tier1::opcode::Prepared as Tier1Prepared;
use crate::tier2::hooks::RegionBailoutKind;

pub(crate) fn unmarshal_reg(
    store: &Store<HostState>,
    mem: wasmtime::Memory,
    heap: &mut Heap,
    bytecode: &Tier1Prepared,
    execution: usize,
    v: u64,
    nodes_visited: &mut usize,
) -> Result<RegVal, RegionBailoutKind> {
    if is_tagged(v) && val_tag(v) == TAG_STATIC_CLOSURE {
        let code_idx = val_payload32(v) as usize;
        if code_idx < bytecode.functions.len() {
            return Ok(RegVal::StaticClosure(code_idx));
        }
        return Err(RegionBailoutKind::UnrepresentableValue);
    }
    let val = unmarshal_val(store, mem, heap, bytecode, execution, v, nodes_visited)?;
    Ok(RegVal::Value(val))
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
    reason = "iterative Val64-to-Value worklist unmarshaler"
)]
fn unmarshal_val(
    store: &Store<HostState>,
    mem: wasmtime::Memory,
    heap: &mut Heap,
    bytecode: &Tier1Prepared,
    execution: usize,
    root: u64,
    nodes_visited: &mut usize,
) -> Result<Value, RegionBailoutKind> {
    let mut work = vec![UnmarshalWork::Visit(root)];
    let mut results: Vec<Value> = Vec::new();
    let fail =
        |heap: &mut Heap, results: Vec<Value>, err: RegionBailoutKind| -> RegionBailoutKind {
            let _ = heap.drop_values(results);
            err
        };

    while let Some(task) = work.pop() {
        match task {
            UnmarshalWork::Visit(v) => {
                *nodes_visited += 1;
                if !is_tagged(v) {
                    results.push(Value::Float(f64::from_bits(v)));
                    continue;
                }
                match val_tag(v) {
                    TAG_UNIT => results.push(Value::Unit),
                    TAG_BOOL => results.push(Value::Bool(val_payload32(v) != 0)),
                    TAG_INT => results.push(Value::Int(val_payload32(v) as i32)),
                    TAG_EXTERNAL_CELL => {
                        let idx = val_payload32(v) as usize;
                        let Some(cell) = store.data().ext_cells.get(idx) else {
                            return Err(fail(heap, results, RegionBailoutKind::CellIdentity));
                        };
                        results.push(Value::Cell(CellHandle {
                            id: cell.id,
                            execution: cell.execution,
                        }));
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
                        match heap.try_allocate(Data::Closure {
                            execution,
                            code: ir_code,
                            captures: Vec::new(),
                        }) {
                            Ok(val) => results.push(val),
                            Err(_) => return Err(fail(heap, results, RegionBailoutKind::Guard)),
                        }
                    }
                    TAG_NOMINAL => {
                        let tag_id = nominal_tag_id(v);
                        let tag = match resolve_tag(store, tag_id) {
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
                            visit_ptr(store, mem, heap, bytecode, ptr, &mut work, &mut results)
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
                let mut vals: Vec<Value> = results.drain(start..).collect();
                if is_aggregate {
                    results.push(Value::Aggregate {
                        tag,
                        ordinary_fields: ord,
                        fields: vals,
                    });
                } else {
                    let dicts = vals.split_off(ord);
                    match heap.construct_with_dicts(&tag, vals, dicts) {
                        Ok(val) => results.push(val),
                        Err(_) => return Err(fail(heap, results, RegionBailoutKind::Guard)),
                    }
                }
            }
            UnmarshalWork::BuildRecord { names } => {
                let start = results.len() - names.len();
                let vals: Vec<Value> = results.drain(start..).collect();
                let pairs: Vec<(String, Value)> = names.into_iter().zip(vals).collect();
                let data = heap.record_data(pairs);
                match heap.try_allocate(data) {
                    Ok(val) => results.push(val),
                    Err(_) => return Err(fail(heap, results, RegionBailoutKind::Guard)),
                }
            }
            UnmarshalWork::BuildClosure { code_idx, count } => {
                let start = results.len() - count;
                let caps: Vec<Value> = results.drain(start..).collect();
                let ir_code = bytecode.ir_codes[code_idx];
                match heap.try_allocate(Data::Closure {
                    execution,
                    code: ir_code,
                    captures: caps,
                }) {
                    Ok(val) => results.push(val),
                    Err(_) => return Err(fail(heap, results, RegionBailoutKind::Guard)),
                }
            }
            UnmarshalWork::BuildDict { entries } => {
                let start = results.len() - entries.len();
                let vals: Vec<Value> = results.drain(start..).collect();
                let dict_entries: Vec<(DictLabelId, DictionaryValue)> = entries
                    .into_iter()
                    .zip(vals)
                    .map(|((name, is_getter), val)| {
                        let dv = if is_getter {
                            DictionaryValue::Getter(val)
                        } else {
                            DictionaryValue::Value(val)
                        };
                        (DictLabelId::intern(&name), dv)
                    })
                    .collect();
                match heap.try_allocate(Data::Dictionary(dict_entries)) {
                    Ok(val) => results.push(val),
                    Err(_) => return Err(fail(heap, results, RegionBailoutKind::Guard)),
                }
            }
            UnmarshalWork::BuildListSlice { offset, len } => {
                let backing = results.pop().expect("backing list");
                match heap.try_allocate(Data::ListSlice {
                    backing,
                    offset,
                    len,
                }) {
                    Ok(val) => results.push(val),
                    Err(_) => return Err(fail(heap, results, RegionBailoutKind::Guard)),
                }
            }
            UnmarshalWork::BuildBoxedAgg => {
                let inner = results.pop().expect("boxed inner");
                match heap.box_aggregate(inner, None) {
                    Ok(val) => results.push(val),
                    Err(_) => return Err(fail(heap, results, RegionBailoutKind::Guard)),
                }
            }
        }
    }
    Ok(results.pop().expect("unmarshaled root value"))
}
