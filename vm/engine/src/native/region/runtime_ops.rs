//! Linear-memory `"flick_vm"` host context (`ArenaCtx`) and binary operators.
//! Operates strictly on Wasm linear memory via `__arena_alloc`, never touching `reference::Heap`.

#![cfg(feature = "wasm-region-emit")]

use std::cmp::Ordering;
use std::str;

use flick_core::ir::BinOp;
use flick_core::numeric::{
    Arith, Num, int_arith, int8_arith, int16_arith, int64_arith, uint8_arith, uint16_arith,
    uint32_arith, uint64_arith,
};

use super::layout::{
    BAILOUT_ARENA_LIMIT, BAILOUT_GUARD, BAILOUT_TRAP, OBJ_BOXED_AGG, OBJ_BOXED_F64,
    OBJ_FLAG_AGGREGATE, OBJ_FLAG_STRING_ASCII, OBJ_I64, OBJ_KIND_MASK, OBJ_LIST_SLICE, OBJ_STRING,
    OBJ_TAGGED, OBJ_U64, OBJ_UTF16, RegionTables, SMALL_FLOAT32, SMALL_INT8, SMALL_INT16,
    SMALL_UINT8, SMALL_UINT16, SMALL_UINT32, TAG_BOOL, TAG_INT, TAG_MASK, TAG_NOMINAL, TAG_PTR,
    TAG_SMALL_NUM, is_tagged, nominal_inner_tag, nominal_tag_id, val_bool, val_int, val_payload32,
    val_ptr, val_small_num, val_tag,
};
use super::runtime_cmp::{values_equal, values_order, values_same};
use crate::native::backend::ArenaHost;
use crate::native::hooks::RegionBailoutKind;

pub(crate) struct ArenaCtx<'a> {
    pub(crate) host: &'a mut dyn ArenaHost,
}

impl<'a> ArenaCtx<'a> {
    pub(crate) fn new(host: &'a mut dyn ArenaHost) -> Self {
        Self { host }
    }

    pub(crate) fn tables(&self) -> &RegionTables {
        &self.host.host_data().tables
    }

    pub(crate) fn bail(&mut self, code: i32) {
        if self.host.bailout_code() == 0 {
            self.host.set_bailout(code);
        }
    }

    pub(crate) fn charge_fuel(&mut self, cost: u64) -> bool {
        let cur = self.host.fuel();
        if cur == i64::MAX {
            return true;
        }
        let cost_i64 = i64::try_from(cost).unwrap_or(i64::MAX);
        if cur < cost_i64 {
            self.bail(BAILOUT_GUARD);
            return false;
        }
        self.host.set_fuel(cur - cost_i64);
        true
    }

    pub(crate) fn alloc_bytes(&mut self, size: i32) -> Option<u32> {
        match self.host.alloc(size) {
            Ok(ptr) => Some(ptr),
            Err(RegionBailoutKind::ArenaLimit) => {
                self.bail(BAILOUT_ARENA_LIMIT);
                None
            }
            Err(_) => {
                self.bail(BAILOUT_TRAP);
                None
            }
        }
    }

    pub(crate) fn read_u32(&self, off: u32) -> Option<u32> {
        self.host.read_u32(off)
    }

    pub(crate) fn read_u64(&self, off: u32) -> Option<u64> {
        self.host.read_u64(off)
    }

    pub(crate) fn read_bytes(&self, off: u32, len: usize) -> Option<Vec<u8>> {
        self.host.read_bytes(off, len)
    }

    pub(crate) fn write_u32(&mut self, off: u32, v: u32) {
        self.host.write_u32(off, v);
    }

    pub(crate) fn write_u64(&mut self, off: u32, v: u64) {
        self.host.write_u64(off, v);
    }

    pub(crate) fn write_bytes(&mut self, off: u32, bytes: &[u8]) {
        self.host.write_bytes(off, bytes);
    }

    pub(crate) fn alloc_string(&mut self, s: &str) -> Option<u64> {
        let bytes = s.as_bytes();
        let size = i32::try_from(8 + bytes.len()).ok()?;
        let ptr = self.alloc_bytes(size)?;
        let hdr = OBJ_STRING | (u32::from(s.is_ascii()) * OBJ_FLAG_STRING_ASCII);
        self.write_u32(ptr, hdr);
        self.write_u32(ptr + 4, u32::try_from(bytes.len()).ok()?);
        self.write_bytes(ptr + 8, bytes);
        Some(val_ptr(ptr))
    }

    pub(crate) fn alloc_utf16(&mut self, units: &[u16]) -> Option<u64> {
        if let Ok(s) = String::from_utf16(units) {
            return self.alloc_string(&s);
        }
        let size = i32::try_from(8 + units.len() * 2).ok()?;
        let ptr = self.alloc_bytes(size)?;
        self.write_u32(ptr, OBJ_UTF16);
        self.write_u32(ptr + 4, u32::try_from(units.len()).ok()?);
        let buf: Vec<u8> = units.iter().flat_map(|u| u.to_le_bytes()).collect();
        self.write_bytes(ptr + 8, &buf);
        Some(val_ptr(ptr))
    }

    pub(crate) fn alloc_tagged(
        &mut self,
        tag_id: u32,
        ordinary: u32,
        fields: &[u64],
        is_aggregate: bool,
    ) -> Option<u64> {
        if !is_aggregate
            && fields.len() == 1
            && ordinary == 1
            && self.tag_name(tag_id) != Some("$list")
            && let Some(packed) = super::layout::try_pack_nominal(tag_id, fields[0])
        {
            return Some(packed);
        }
        let size = i32::try_from(16 + fields.len() * 8).ok()?;
        let ptr = self.alloc_bytes(size)?;
        let hdr0 = OBJ_TAGGED | if is_aggregate { OBJ_FLAG_AGGREGATE } else { 0 };
        self.write_u32(ptr, hdr0);
        self.write_u32(ptr + 4, tag_id);
        self.write_u32(ptr + 8, ordinary);
        self.write_u32(ptr + 12, u32::try_from(fields.len()).ok()?);
        for (i, &v) in fields.iter().enumerate() {
            self.write_u64(ptr + 16 + u32::try_from(i * 8).ok()?, v);
        }
        Some(val_ptr(ptr))
    }

    pub(crate) fn read_f64(&self, val: u64) -> Option<f64> {
        if !is_tagged(val) {
            return Some(f64::from_bits(val));
        }
        if val_tag(val) == TAG_PTR {
            let ptr = val_payload32(val);
            if (self.read_u32(ptr)? & OBJ_KIND_MASK) == OBJ_BOXED_F64 {
                return Some(f64::from_bits(self.read_u64(ptr + 8)?));
            }
        }
        None
    }

    pub(crate) fn box_f64(&mut self, v: f64) -> Option<u64> {
        let bits = v.to_bits();
        if (bits & TAG_MASK) != TAG_MASK {
            return Some(bits);
        }
        let ptr = self.alloc_bytes(16)?;
        self.write_u32(ptr, OBJ_BOXED_F64);
        self.write_u32(ptr + 4, 0);
        self.write_u64(ptr + 8, bits);
        Some(val_ptr(ptr))
    }

    pub(crate) fn string_utf16_len(&mut self, val: u64) -> Option<usize> {
        if !is_tagged(val) || val_tag(val) != TAG_PTR {
            return None;
        }
        let ptr = val_payload32(val);
        let hdr = self.read_u32(ptr)?;
        let len = self.read_u32(ptr + 4)? as usize;
        match hdr & OBJ_KIND_MASK {
            OBJ_UTF16 => Some(len),
            OBJ_STRING => {
                if (hdr & OBJ_FLAG_STRING_ASCII) != 0 {
                    return Some(len);
                }
                let bytes = self.read_bytes(ptr + 8, len)?;
                if bytes.is_ascii() {
                    self.write_u32(ptr, hdr | OBJ_FLAG_STRING_ASCII);
                    Some(len)
                } else {
                    let s = str::from_utf8(&bytes).ok()?;
                    Some(s.encode_utf16().count())
                }
            }
            _ => None,
        }
    }

    pub(crate) fn read_string_utf8(&self, val: u64) -> Option<String> {
        if !is_tagged(val) || val_tag(val) != TAG_PTR {
            return None;
        }
        let ptr = val_payload32(val);
        let hdr = self.read_u32(ptr)?;
        if (hdr & OBJ_KIND_MASK) != OBJ_STRING {
            return None;
        }
        let len = self.read_u32(ptr + 4)? as usize;
        let bytes = self.read_bytes(ptr + 8, len)?;
        String::from_utf8(bytes).ok()
    }

    pub(crate) fn read_utf16(&self, val: u64) -> Option<Vec<u16>> {
        if !is_tagged(val) || val_tag(val) != TAG_PTR {
            return None;
        }
        let ptr = val_payload32(val);
        let hdr = self.read_u32(ptr)? & OBJ_KIND_MASK;
        let len = self.read_u32(ptr + 4)? as usize;
        match hdr {
            OBJ_STRING => {
                let bytes = self.read_bytes(ptr + 8, len)?;
                let s = str::from_utf8(&bytes).ok()?;
                Some(s.encode_utf16().collect())
            }
            OBJ_UTF16 => {
                let raw = self.read_bytes(ptr + 8, len * 2)?;
                let mut units = Vec::with_capacity(len);
                for i in 0..len {
                    units.push(u16::from_le_bytes([raw[i * 2], raw[i * 2 + 1]]));
                }
                Some(units)
            }
            _ => None,
        }
    }

    pub(crate) fn list_view(&self, val: u64) -> Option<(u32, u32, u32)> {
        if !is_tagged(val) || val_tag(val) != TAG_PTR {
            return None;
        }
        let ptr = val_payload32(val);
        let hdr = self.read_u32(ptr)? & OBJ_KIND_MASK;
        if hdr == OBJ_TAGGED {
            let tag_id = self.read_u32(ptr + 4)?;
            let list_tag = self.tables().tag_ids.get("$list").copied()? as u32;
            if tag_id != list_tag {
                return None;
            }
            let total = self.read_u32(ptr + 12)?;
            return Some((ptr, 0, total));
        }
        if hdr == OBJ_LIST_SLICE {
            let len = self.read_u32(ptr + 4)?;
            let backing = self.read_u32(ptr + 8)?;
            let off = self.read_u32(ptr + 12)?;
            let total = self.read_u32(backing + 12)?;
            if off.checked_add(len)? > total {
                return None;
            }
            return Some((backing, off, len));
        }
        None
    }

    /// O(1) length for flat `$list`, `OBJ_LIST_SLICE`, and readonly-array `$tuple` values.
    /// Keeps `ArenaCtx::list_view` strict while honoring `ListIntrinsic::Length` on tuples.
    pub(crate) fn list_or_tuple_len(&self, val: u64) -> Option<u32> {
        if let Some((_, _, len)) = self.list_view(val) {
            return Some(len);
        }
        if !is_tagged(val) {
            return None;
        }
        let tuple_tag = self.tables().tag_ids.get("$tuple").copied()? as u32;
        match val_tag(val) {
            TAG_NOMINAL if nominal_tag_id(val) == tuple_tag => Some(1),
            TAG_PTR => {
                let ptr = val_payload32(val);
                let hdr0 = self.read_u32(ptr)?;
                if (hdr0 & OBJ_KIND_MASK) != OBJ_TAGGED
                    || (hdr0 & OBJ_FLAG_AGGREGATE) != 0
                    || self.read_u32(ptr + 4)? != tuple_tag
                {
                    return None;
                }
                let ord = self.read_u32(ptr + 8)?;
                let total = self.read_u32(ptr + 12)?;
                (ord == total).then_some(total)
            }
            _ => None,
        }
    }

    pub(crate) fn tag_name(&self, tag_id: u32) -> Option<&str> {
        let idx = tag_id as usize;
        if let Some(s) = self.tables().tags.get(idx) {
            return Some(s.as_str());
        }
        let base = self.tables().tags.len();
        self.host
            .host_data()
            .extra_tags
            .get(idx - base)
            .map(String::as_str)
    }

    pub(crate) fn record_field_name(&self, fid: u32) -> Option<&str> {
        let idx = fid as usize;
        if let Some(s) = self.tables().record_fields.get(idx) {
            return Some(s.as_str());
        }
        let base = self.tables().record_fields.len();
        self.host
            .host_data()
            .extra_record_fields
            .get(idx - base)
            .map(String::as_str)
    }

    pub(crate) fn unpack_tagged_view(&self, val: u64) -> Option<(u32, u32, Vec<u64>)> {
        if !is_tagged(val) {
            return None;
        }
        match val_tag(val) {
            TAG_NOMINAL => {
                let tag_id = nominal_tag_id(val);
                let itag = nominal_inner_tag(val);
                let inner = TAG_MASK | (itag << 46) | u64::from(val_payload32(val));
                Some((tag_id, 1, vec![inner]))
            }
            TAG_PTR => {
                let ptr = val_payload32(val);
                let hdr0 = self.read_u32(ptr)?;
                let kind = hdr0 & OBJ_KIND_MASK;
                if kind == OBJ_BOXED_AGG {
                    let inner = self.read_u64(ptr + 8)?;
                    return self.unpack_tagged_view(inner);
                }
                if kind != OBJ_TAGGED {
                    return None;
                }
                let tag_id = self.read_u32(ptr + 4)?;
                let ord = self.read_u32(ptr + 8)?;
                let tot = self.read_u32(ptr + 12)?;
                let mut fields = Vec::with_capacity(tot as usize);
                for i in 0..tot {
                    fields.push(self.read_u64(ptr + 16 + i * 8)?);
                }
                Some((tag_id, ord, fields))
            }
            _ => None,
        }
    }
}

pub(crate) fn handle_prim_binary(
    host: &mut dyn ArenaHost,
    op_idx: i32,
    left: u64,
    right: u64,
) -> u64 {
    let Some(op) = host
        .host_data()
        .tables
        .bin_ops
        .get(op_idx as usize)
        .copied()
    else {
        return 0;
    };
    let mut ctx = ArenaCtx::new(host);
    if let Some(v) = exec_binary(&mut ctx, op, left, right) {
        v
    } else {
        ctx.bail(BAILOUT_GUARD);
        0
    }
}

#[expect(
    clippy::float_cmp,
    reason = "exact +-1.0 check matches JS Math.pow edge-case semantics"
)]
fn exec_binary(ctx: &mut ArenaCtx<'_>, op: BinOp, left: u64, right: u64) -> Option<u64> {
    match op {
        BinOp::Concat => {
            let mut units = ctx.read_utf16(left)?;
            units.extend(ctx.read_utf16(right)?);
            ctx.alloc_utf16(&units)
        }
        BinOp::ListConcat => {
            let (lb, lo, ll) = ctx.list_view(left)?;
            let (rb, ro, rl) = ctx.list_view(right)?;
            if (ll > 128 && ll > rl * 4) || !ctx.charge_fuel(u64::from(ll + rl)) {
                return None;
            }
            let mut elems = Vec::with_capacity((ll + rl) as usize);
            for i in 0..ll {
                elems.push(ctx.read_u64(lb + 16 + (lo + i) * 8)?);
            }
            for i in 0..rl {
                elems.push(ctx.read_u64(rb + 16 + (ro + i) * 8)?);
            }
            let list_tag = ctx.tables().tag_ids.get("$list").copied()? as u32;
            ctx.alloc_tagged(list_tag, elems.len() as u32, &elems, false)
        }
        BinOp::Eq | BinOp::NotEq => {
            let eq = values_equal(ctx, left, right)?;
            Some(val_bool(eq == (op == BinOp::Eq)))
        }
        BinOp::Same | BinOp::NotSame => {
            let same = values_same(ctx, left, right)?;
            Some(val_bool(same == (op == BinOp::Same)))
        }
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            let ord = values_order(ctx, left, right)?;
            let res = match (op, ord) {
                (_, None) => false,
                (BinOp::Lt, Some(o)) => o == Ordering::Less,
                (BinOp::Le, Some(o)) => o != Ordering::Greater,
                (BinOp::Gt, Some(o)) => o == Ordering::Greater,
                (_, Some(o)) => o != Ordering::Less,
            };
            Some(val_bool(res))
        }
        BinOp::Arith(arith, Num::Float) => {
            let a = ctx.read_f64(left)?;
            let b = ctx.read_f64(right)?;
            let res = match arith {
                Arith::Add => a + b,
                Arith::Sub => a - b,
                Arith::Mul => a * b,
                Arith::Div => a / b,
                Arith::Rem => a % b,
                Arith::Pow if b.is_nan() || a.abs() == 1.0 && b.is_infinite() => f64::NAN,
                Arith::Pow => a.powf(b),
            };
            ctx.box_f64(res)
        }
        BinOp::Arith(arith, Num::Int) => {
            if !is_tagged(left)
                || !is_tagged(right)
                || val_tag(left) != TAG_INT
                || val_tag(right) != TAG_INT
            {
                return None;
            }
            let a = val_payload32(left) as i32;
            let b = val_payload32(right) as i32;
            Some(val_int(int_arith(arith, a, b)))
        }
        BinOp::Arith(arith, num) => exec_fixed_width_arith(ctx, arith, num, left, right),
        BinOp::And | BinOp::Or => {
            if !is_tagged(left)
                || !is_tagged(right)
                || val_tag(left) != TAG_BOOL
                || val_tag(right) != TAG_BOOL
            {
                return None;
            }
            let a = val_payload32(left) != 0;
            let b = val_payload32(right) != 0;
            Some(val_bool(if op == BinOp::And { a && b } else { a || b }))
        }
    }
}

#[expect(
    clippy::float_cmp,
    reason = "exact +-1.0 check matches JS Math.pow edge-case semantics"
)]
fn exec_fixed_width_arith(
    ctx: &mut ArenaCtx<'_>,
    arith: Arith,
    num: Num,
    left: u64,
    right: u64,
) -> Option<u64> {
    match num {
        Num::Int8 => {
            let (a, b) = (
                small_bits(left, SMALL_INT8)? as i32 as i8,
                small_bits(right, SMALL_INT8)? as i32 as i8,
            );
            Some(val_small_num(
                SMALL_INT8,
                i32::from(int8_arith(arith, a, b)) as u32,
            ))
        }
        Num::Int16 => {
            let (a, b) = (
                small_bits(left, SMALL_INT16)? as i32 as i16,
                small_bits(right, SMALL_INT16)? as i32 as i16,
            );
            Some(val_small_num(
                SMALL_INT16,
                i32::from(int16_arith(arith, a, b)) as u32,
            ))
        }
        Num::UInt8 => {
            let (a, b) = (
                small_bits(left, SMALL_UINT8)? as u8,
                small_bits(right, SMALL_UINT8)? as u8,
            );
            Some(val_small_num(
                SMALL_UINT8,
                u32::from(uint8_arith(arith, a, b)),
            ))
        }
        Num::UInt16 => {
            let (a, b) = (
                small_bits(left, SMALL_UINT16)? as u16,
                small_bits(right, SMALL_UINT16)? as u16,
            );
            Some(val_small_num(
                SMALL_UINT16,
                u32::from(uint16_arith(arith, a, b)),
            ))
        }
        Num::UInt32 => {
            let (a, b) = (
                small_bits(left, SMALL_UINT32)?,
                small_bits(right, SMALL_UINT32)?,
            );
            Some(val_small_num(SMALL_UINT32, uint32_arith(arith, a, b)))
        }
        Num::Float32 => {
            let a = f32::from_bits(small_bits(left, SMALL_FLOAT32)?);
            let b = f32::from_bits(small_bits(right, SMALL_FLOAT32)?);
            let r = match arith {
                Arith::Add => a + b,
                Arith::Sub => a - b,
                Arith::Mul => a * b,
                Arith::Div => a / b,
                Arith::Rem => a % b,
                Arith::Pow if b.is_nan() || a.abs() == 1.0 && b.is_infinite() => f32::NAN,
                Arith::Pow => f64::from(a).powf(f64::from(b)) as f32,
            };
            Some(val_small_num(SMALL_FLOAT32, r.to_bits()))
        }
        Num::Int64 => {
            let a = read_word_obj(ctx, left, OBJ_I64)? as i64;
            let b = read_word_obj(ctx, right, OBJ_I64)? as i64;
            let r = int64_arith(arith, a, b) as u64;
            let ptr = ctx.alloc_bytes(16)?;
            ctx.write_u32(ptr, OBJ_I64);
            ctx.write_u32(ptr + 4, 0);
            ctx.write_u64(ptr + 8, r);
            Some(val_ptr(ptr))
        }
        Num::UInt64 => {
            let a = read_word_obj(ctx, left, OBJ_U64)?;
            let b = read_word_obj(ctx, right, OBJ_U64)?;
            let r = uint64_arith(arith, a, b);
            let ptr = ctx.alloc_bytes(16)?;
            ctx.write_u32(ptr, OBJ_U64);
            ctx.write_u32(ptr + 4, 0);
            ctx.write_u64(ptr + 8, r);
            Some(val_ptr(ptr))
        }
        _ => None,
    }
}

pub(crate) fn small_bits(v: u64, sub: u32) -> Option<u32> {
    if is_tagged(v) && val_tag(v) == TAG_SMALL_NUM && ((v >> 32) & 0xF) as u32 == sub {
        Some(val_payload32(v))
    } else {
        None
    }
}

fn read_word_obj(ctx: &ArenaCtx<'_>, v: u64, expected_kind: u32) -> Option<u64> {
    if !is_tagged(v) || val_tag(v) != TAG_PTR {
        return None;
    }
    let ptr = val_payload32(v);
    if (ctx.read_u32(ptr)? & OBJ_KIND_MASK) == expected_kind {
        ctx.read_u64(ptr + 8)
    } else {
        None
    }
}
