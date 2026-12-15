//! NaN-boxed `Val64` representation, 1-word `TAG_NOMINAL` packing, linear-memory
//! object headers, and interned region metadata tables.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::Intrinsic;
use flick_core::ir::{BinOp, Pat};
use flick_core::numeric::Num;

use super::select::RegionPlan;
use crate::opcode::{Instr, Prepared as EnginePrepared};

/// Top 14 bits `0xFFFC` (sign=1, exp=all 1s, qNaN=1, tag-space=1) distinguish
/// all tagged `Val64`s from hardware IEEE 754 `f64` NaNs (`0x7FF8` / `0xFFF8`),
/// shared identically with `flick_vm_core::flat::layout`.
pub(crate) use flick_vm_core::flat::layout::{
    self as flat_layout, PAYLOAD32_MASK, TAG_BOOL, TAG_EXTERNAL_CELL, TAG_INITIALIZING, TAG_INT,
    TAG_MASK, TAG_NOMINAL, TAG_PTR, TAG_REUSE_NULL, TAG_SHIFT, TAG_SMALL_NUM, TAG_STATIC_CLOSURE,
    TAG_UNINIT, TAG_UNIT, UNKNOWN_TABLE_IDX,
};

pub(crate) const SMALL_INT8: u32 = flat_layout::SMALL_INT8 as u32;
pub(crate) const SMALL_INT16: u32 = flat_layout::SMALL_INT16 as u32;
pub(crate) const SMALL_UINT8: u32 = flat_layout::SMALL_UINT8 as u32;
pub(crate) const SMALL_UINT16: u32 = flat_layout::SMALL_UINT16 as u32;
pub(crate) const SMALL_UINT32: u32 = flat_layout::SMALL_UINT32 as u32;
pub(crate) const SMALL_FLOAT32: u32 = flat_layout::SMALL_FLOAT32 as u32;

pub(crate) const MAX_NOMINAL_TAG_ID: u32 = 1023;

pub(crate) const OBJ_STRING: u32 = flat_layout::OBJ_STRING as u32;
pub(crate) const OBJ_UTF16: u32 = flat_layout::OBJ_UTF16 as u32;
pub(crate) const OBJ_TAGGED: u32 = flat_layout::OBJ_TAGGED as u32;
pub(crate) const OBJ_RECORD: u32 = flat_layout::OBJ_RECORD as u32;
pub(crate) const OBJ_CLOSURE: u32 = flat_layout::OBJ_CLOSURE as u32;
pub(crate) const OBJ_DICT: u32 = flat_layout::OBJ_DICT as u32;
pub(crate) const OBJ_VAR_CELL: u32 = flat_layout::OBJ_VAR_CELL as u32;
pub(crate) const OBJ_BOXED_AGG: u32 = flat_layout::OBJ_BOXED_AGG as u32;
pub(crate) const OBJ_LIST_SLICE: u32 = flat_layout::OBJ_LIST_SLICE as u32;
pub(crate) const OBJ_I64: u32 = flat_layout::OBJ_I64 as u32;
pub(crate) const OBJ_U64: u32 = flat_layout::OBJ_U64 as u32;
pub(crate) const OBJ_BOXED_F64: u32 = flat_layout::OBJ_BOXED_F64 as u32;
pub(crate) const OBJ_LIST_ITER: u32 = flat_layout::OBJ_LIST_ITER as u32;

pub(crate) const OBJ_KIND_MASK: u32 = 0xFF;
pub(crate) const OBJ_FLAG_AGGREGATE: u32 = 1 << 8;
pub(crate) const OBJ_FLAG_STRING_ASCII: u32 = 1 << 9;
pub(crate) const OBJ_FLAG_FORWARDED: u32 = 1 << 31;

/// Fixed scratch buffer below `ARENA_START` (`0x1000`) for multi-arg `"flick_vm"` calls.
pub(crate) const SCRATCH_ARGS_ADDR: i32 = 0x0000;
/// Arena bump allocation start offset inside linear memory.
pub(crate) const ARENA_START: i32 = 0x1000;
/// Initial linear memory size in 64 KiB Wasm pages (1 MiB).
pub(crate) const ARENA_INITIAL_PAGES: u32 = 16;
/// Hard linear memory cap in 64 KiB Wasm pages (64 MiB).
pub(crate) const ARENA_MAX_PAGES: u32 = 1024;

pub(crate) const BAILOUT_GUARD: i32 = 1;
pub(crate) const BAILOUT_TRAP: i32 = 2;
pub(crate) const BAILOUT_ARENA_LIMIT: i32 = 3;
pub(crate) const BAILOUT_UNREPRESENTABLE: i32 = 4;
pub(crate) const BAILOUT_CELL_IDENTITY: i32 = 5;

pub(crate) const HOOK_FORCE_TRAP: i32 = 1 << 0;
pub(crate) const HOOK_FORCE_ARENA_LIMIT: i32 = 1 << 1;
pub(crate) const HOOK_FORCE_GUARD: i32 = 1 << 2;

#[must_use]
pub(crate) const fn val_unit() -> u64 {
    TAG_MASK | (TAG_UNIT << TAG_SHIFT)
}

#[must_use]
pub(crate) const fn val_initializing() -> u64 {
    TAG_MASK | (TAG_INITIALIZING << TAG_SHIFT)
}

#[must_use]
pub(crate) const fn val_uninit() -> u64 {
    TAG_MASK | (TAG_UNINIT << TAG_SHIFT)
}

#[must_use]
pub(crate) const fn val_reuse_null() -> u64 {
    TAG_MASK | (TAG_REUSE_NULL << TAG_SHIFT)
}

#[must_use]
pub(crate) const fn val_bool(b: bool) -> u64 {
    TAG_MASK | (TAG_BOOL << TAG_SHIFT) | (b as u64)
}

#[must_use]
pub(crate) const fn val_int(v: i32) -> u64 {
    TAG_MASK | (TAG_INT << TAG_SHIFT) | ((v as u32) as u64)
}

#[must_use]
pub(crate) const fn val_ptr(offset: u32) -> u64 {
    TAG_MASK | (TAG_PTR << TAG_SHIFT) | (offset as u64)
}

#[must_use]
pub(crate) const fn val_external_cell(idx: u32) -> u64 {
    TAG_MASK | (TAG_EXTERNAL_CELL << TAG_SHIFT) | (idx as u64)
}

#[must_use]
pub(crate) const fn val_static_closure(code: u32, table_idx: u32) -> u64 {
    let tid = (table_idx as u64) & 0x3FFF;
    TAG_MASK | (TAG_STATIC_CLOSURE << TAG_SHIFT) | (tid << 32) | (code as u64)
}

#[must_use]
pub(crate) const fn val_small_num(subtag: u32, bits32: u32) -> u64 {
    TAG_MASK | (TAG_SMALL_NUM << TAG_SHIFT) | ((subtag as u64) << 32) | (bits32 as u64)
}

#[must_use]
pub(crate) const fn val_nominal(inner_tag: u64, tag_id: u32, payload32: u32) -> u64 {
    TAG_MASK
        | (TAG_NOMINAL << TAG_SHIFT)
        | ((inner_tag & 0xF) << 42)
        | (((tag_id as u64) & 0x3FF) << 32)
        | (payload32 as u64)
}

#[must_use]
pub(crate) const fn is_tagged(v: u64) -> bool {
    (v & TAG_MASK) == TAG_MASK
}

#[must_use]
pub(crate) const fn val_tag(v: u64) -> u64 {
    (v >> TAG_SHIFT) & 0xF
}

#[must_use]
pub(crate) const fn val_payload32(v: u64) -> u32 {
    (v & PAYLOAD32_MASK) as u32
}

#[must_use]
pub(crate) const fn nominal_inner_tag(v: u64) -> u64 {
    (v >> 42) & 0xF
}

#[must_use]
pub(crate) const fn nominal_tag_id(v: u64) -> u32 {
    ((v >> 32) & 0x3FF) as u32
}

#[must_use]
pub(crate) const fn try_pack_nominal(tag_id: u32, inner: u64) -> Option<u64> {
    if tag_id > MAX_NOMINAL_TAG_ID || !is_tagged(inner) {
        return None;
    }
    let itag = val_tag(inner);
    match itag {
        TAG_UNIT | TAG_BOOL | TAG_INT | TAG_PTR | TAG_EXTERNAL_CELL => {
            Some(val_nominal(itag, tag_id, val_payload32(inner)))
        }
        _ => None,
    }
}

/// Canonical UTF-16 code-unit order used by Flick records (`machine_dict.rs:198`).
#[must_use]
pub(crate) fn cmp_utf16(a: &str, b: &str) -> Ordering {
    a.encode_utf16().cmp(b.encode_utf16())
}

/// Interned tables shared between the emitted Wasm module and `"flick_vm"` host helpers.
#[derive(Debug, Default)]
pub struct RegionTables {
    pub(crate) tags: Vec<String>,
    pub(crate) tag_ids: BTreeMap<String, usize>,
    pub(crate) record_fields: Vec<String>,
    pub(crate) record_field_ids: BTreeMap<String, usize>,
    pub(crate) dict_fields: Vec<String>,
    pub(crate) bin_ops: Vec<BinOp>,
    pub(crate) intrinsics: Vec<RegionIntrinsic>,
    pub(crate) patterns: Vec<Pat>,
    pub(crate) record_updates: Vec<Vec<usize>>,
    pub(crate) strings: Vec<String>,
    pub(crate) string_offsets: Vec<u32>,
    pub(crate) closure_table_index: BTreeMap<usize, usize>,
    pub(crate) code_to_table: Vec<u32>,
}

/// Pure host-assisted intrinsic descriptor indexed by `RegionTables::intrinsics`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum RegionIntrinsic {
    Intrinsic(Intrinsic),
    Neg(Num),
    FieldTag,
}

impl RegionTables {
    pub(crate) fn build(bytecode: &EnginePrepared, plan: &RegionPlan) -> Self {
        let mut tables = Self {
            dict_fields: bytecode.dictionary_fields.clone(),
            closure_table_index: plan.closure_table_index.clone(),
            ..Self::default()
        };
        tables.code_to_table = vec![UNKNOWN_TABLE_IDX; bytecode.functions.len()];
        for (&code, &tidx) in &plan.closure_table_index {
            if let Some(slot) = tables.code_to_table.get_mut(code) {
                *slot = u32::try_from(tidx).unwrap_or(UNKNOWN_TABLE_IDX);
            }
        }
        for core_tag in [
            "$list",
            "$tuple",
            "$match",
            "Prelude.Option.Some",
            "Prelude.Option.None",
            "Prelude.Result.Ok",
            "Prelude.Result.Err",
            "Prelude.Ordering.LT",
            "Prelude.Ordering.EQ",
            "Prelude.Ordering.GT",
        ] {
            tables.intern_tag(core_tag);
        }
        for tag in &bytecode.tags {
            tables.intern_tag(tag);
        }

        let mut string_set = BTreeSet::new();
        let mut rec_field_set = BTreeSet::new();
        for &code in &plan.pure_funcs {
            for instr in &bytecode.functions[code].instructions {
                match instr {
                    Instr::String { value, .. } => {
                        string_set.insert(value.clone());
                    }
                    Instr::Record { fields, .. } | Instr::ReuseRecord { fields, .. } => {
                        for (name, _) in fields {
                            rec_field_set.insert(name.clone());
                        }
                    }
                    Instr::Field { field, .. } | Instr::FieldSlot { field, .. } => {
                        rec_field_set.insert(field.clone());
                    }
                    Instr::Update { labels, .. } => {
                        for name in labels {
                            rec_field_set.insert(name.clone());
                        }
                    }
                    Instr::Match { pattern, .. }
                    | Instr::MatchFlag { pattern, .. }
                    | Instr::MatchBranch { pattern, .. } => {
                        collect_pattern_metadata(pattern, &mut tables, &mut rec_field_set);
                    }
                    _ => {}
                }
            }
        }
        let mut sorted_fields: Vec<String> = rec_field_set.into_iter().collect();
        sorted_fields.sort_by(|a, b| cmp_utf16(a, b));
        for field in sorted_fields {
            let id = tables.record_fields.len();
            tables.record_field_ids.insert(field.clone(), id);
            tables.record_fields.push(field);
        }
        tables.strings = string_set.into_iter().collect();
        tables
    }

    pub(crate) fn intern_tag(&mut self, tag: &str) -> usize {
        if let Some(&id) = self.tag_ids.get(tag) {
            return id;
        }
        let id = self.tags.len();
        self.tag_ids.insert(tag.to_owned(), id);
        self.tags.push(tag.to_owned());
        id
    }

    pub(crate) fn intern_bin_op(&mut self, op: BinOp) -> i32 {
        if let Some(pos) = self.bin_ops.iter().position(|&x| x == op) {
            return i32::try_from(pos).expect("bin_op index fits i32");
        }
        let id = self.bin_ops.len();
        self.bin_ops.push(op);
        i32::try_from(id).expect("bin_op index fits i32")
    }

    pub(crate) fn intern_intrinsic(&mut self, op: RegionIntrinsic) -> i32 {
        if let Some(pos) = self.intrinsics.iter().position(|x| x == &op) {
            return i32::try_from(pos).expect("intrinsic index fits i32");
        }
        let id = self.intrinsics.len();
        self.intrinsics.push(op);
        i32::try_from(id).expect("intrinsic index fits i32")
    }

    pub(crate) fn intern_pattern(&mut self, pat: &Pat) -> i32 {
        if let Some(pos) = self.patterns.iter().position(|x| x == pat) {
            return i32::try_from(pos).expect("pattern index fits i32");
        }
        let id = self.patterns.len();
        self.patterns.push(pat.clone());
        i32::try_from(id).expect("pattern index fits i32")
    }

    pub(crate) fn intern_record_update(&mut self, labels: &[String]) -> i32 {
        let ids: Vec<usize> = labels.iter().map(|l| self.record_field_ids[l]).collect();
        if let Some(pos) = self.record_updates.iter().position(|x| x == &ids) {
            return i32::try_from(pos).expect("record_update index fits i32");
        }
        let id = self.record_updates.len();
        self.record_updates.push(ids);
        i32::try_from(id).expect("record_update index fits i32")
    }

    pub(crate) fn string_index(&self, s: &str) -> Option<usize> {
        self.strings
            .binary_search_by(|probe| probe.as_str().cmp(s))
            .ok()
    }
}

fn collect_pattern_metadata(
    pat: &Pat,
    tables: &mut RegionTables,
    rec_fields: &mut BTreeSet<String>,
) {
    match pat {
        Pat::Tuple(items) => {
            for p in items {
                collect_pattern_metadata(p, tables, rec_fields);
            }
        }
        Pat::List(items, rest) => {
            for p in items {
                collect_pattern_metadata(p, tables, rec_fields);
            }
            if let Some(r) = rest {
                collect_pattern_metadata(r, tables, rec_fields);
            }
        }
        Pat::Record(fields) => {
            for (name, p) in fields {
                rec_fields.insert(name.clone());
                collect_pattern_metadata(p, tables, rec_fields);
            }
        }
        Pat::Con(con, items) => {
            tables.intern_tag(&format!("{}.{}.{}", con.module, con.ty, con.name));
            for p in items {
                collect_pattern_metadata(p, tables, rec_fields);
            }
        }
        Pat::Or(alts) => {
            for p in alts {
                collect_pattern_metadata(p, tables, rec_fields);
            }
        }
        Pat::Wild | Pat::Bind(_) | Pat::Lit(_) => {}
    }
}
