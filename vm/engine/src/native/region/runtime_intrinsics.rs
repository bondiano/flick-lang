//! Linear-memory `"flick_vm"` host intrinsics and record updates.

#![cfg(feature = "wasm-region-emit")]

use std::cmp::Ordering;
use std::str;

use flick_core::ir::memory::{FloatIntrinsic, IntIntrinsic, Intrinsic};
use flick_core::numeric::{Arith, Num, int_arith};
use flick_core::opt::{js_log, js_number, json_string};

use super::layout::{
    BAILOUT_GUARD, OBJ_BOXED_AGG, OBJ_FLAG_STRING_ASCII, OBJ_KIND_MASK, OBJ_RECORD, OBJ_STRING,
    OBJ_TAGGED, OBJ_UTF16, RegionIntrinsic, SCRATCH_ARGS_ADDR, SMALL_FLOAT32, SMALL_INT8,
    SMALL_INT16, SMALL_UINT8, SMALL_UINT16, SMALL_UINT32, TAG_BOOL, TAG_INT, TAG_NOMINAL, TAG_PTR,
    TAG_UNIT, is_tagged, nominal_tag_id, val_bool, val_int, val_payload32, val_ptr, val_small_num,
    val_tag,
};
use super::runtime_cmp::values_order;
use super::runtime_list_ops::exec_list_intrinsic;
use super::runtime_ops::{ArenaCtx, small_bits};
use crate::native::backend::ArenaHost;
use crate::opcode::StringReadKind;
use flick_vm_core::StringUnits;
use flick_vm_stdlib::primitives::show_utf16_string;

pub(crate) fn handle_prim_intrinsic(
    host: &mut dyn ArenaHost,
    kind_idx: i32,
    arg_count: i32,
) -> u64 {
    let Some(op) = host
        .host_data()
        .tables
        .intrinsics
        .get(kind_idx as usize)
        .cloned()
    else {
        return 0;
    };
    let mut ctx = ArenaCtx::new(host);
    let n = arg_count.max(0) as usize;
    let mut args = Vec::with_capacity(n);
    for i in 0..n {
        let Some(v) = ctx.read_u64((SCRATCH_ARGS_ADDR + (i as i32) * 8) as u32) else {
            ctx.bail(BAILOUT_GUARD);
            return 0;
        };
        args.push(v);
    }
    if let Some(v) = exec_intrinsic(&mut ctx, &op, &args) {
        v
    } else {
        ctx.bail(BAILOUT_GUARD);
        0
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive pure primitive intrinsic dispatch"
)]
fn exec_intrinsic(ctx: &mut ArenaCtx<'_>, op: &RegionIntrinsic, args: &[u64]) -> Option<u64> {
    if !ctx.charge_fuel(1) {
        return None;
    }
    match op {
        RegionIntrinsic::Neg(Num::Int8) => {
            let a = small_bits(args[0], SMALL_INT8)? as i32 as i8;
            Some(val_small_num(
                SMALL_INT8,
                i32::from(a.wrapping_neg()) as u32,
            ))
        }
        RegionIntrinsic::Neg(Num::Int16) => {
            let a = small_bits(args[0], SMALL_INT16)? as i32 as i16;
            Some(val_small_num(
                SMALL_INT16,
                i32::from(a.wrapping_neg()) as u32,
            ))
        }
        RegionIntrinsic::Neg(Num::UInt8) => {
            let a = small_bits(args[0], SMALL_UINT8)? as u8;
            Some(val_small_num(SMALL_UINT8, u32::from(a.wrapping_neg())))
        }
        RegionIntrinsic::Neg(Num::UInt16) => {
            let a = small_bits(args[0], SMALL_UINT16)? as u16;
            Some(val_small_num(SMALL_UINT16, u32::from(a.wrapping_neg())))
        }
        RegionIntrinsic::Neg(Num::UInt32) => {
            let a = small_bits(args[0], SMALL_UINT32)?;
            Some(val_small_num(SMALL_UINT32, a.wrapping_neg()))
        }
        RegionIntrinsic::Neg(Num::Float32) => {
            let a = f32::from_bits(small_bits(args[0], SMALL_FLOAT32)?);
            Some(val_small_num(SMALL_FLOAT32, (-a).to_bits()))
        }
        RegionIntrinsic::FieldTag => {
            if let Some((tid, _, _)) = ctx.unpack_tagged_view(args[0]) {
                let tag = ctx.tag_name(tid)?.to_owned();
                return ctx.alloc_string(&tag);
            }
            if is_tagged(args[0]) && val_tag(args[0]) == TAG_PTR {
                let ptr = val_payload32(args[0]);
                if (ctx.read_u32(ptr)? & OBJ_KIND_MASK) == OBJ_RECORD {
                    let count = ctx.read_u32(ptr + 4)?;
                    for i in 0..count {
                        let fid = ctx.read_u32(ptr + 8 + i * 16)?;
                        if ctx.record_field_name(fid) == Some("_tag") {
                            return ctx.read_u64(ptr + 8 + i * 16 + 8);
                        }
                    }
                }
            }
            None
        }
        RegionIntrinsic::StringReadRaw(kind) => eval_string_read_raw(ctx, *kind, args),
        RegionIntrinsic::Intrinsic(Intrinsic::Show) => {
            let text = show_val(ctx, args[0])?;
            ctx.alloc_string(&text)
        }
        RegionIntrinsic::Intrinsic(Intrinsic::Float(FloatIntrinsic::ToString)) => {
            let text = match (
                ctx.read_f64(args[0]),
                is_tagged(args[0]) && val_tag(args[0]) == TAG_INT,
            ) {
                (Some(n), _) => {
                    if n == 0.0 && n.is_sign_negative() {
                        "-0".into()
                    } else {
                        js_number(n)
                    }
                }
                (None, true) => (val_payload32(args[0]) as i32).to_string(),
                _ => return None,
            };
            ctx.alloc_string(&text)
        }
        RegionIntrinsic::Intrinsic(Intrinsic::StringLength) => {
            let len = ctx.string_utf16_len(args[0])?;
            Some(val_int(i32::try_from(len).unwrap_or(i32::MAX)))
        }
        RegionIntrinsic::Intrinsic(Intrinsic::StringStartsWith) => {
            if let (Some(needle), Some(subject)) =
                (ctx.read_string_utf8(args[0]), ctx.read_string_utf8(args[1]))
            {
                return Some(val_bool(subject.starts_with(&needle)));
            }
            let needle = ctx.read_utf16(args[0])?;
            let subject = ctx.read_utf16(args[1])?;
            Some(val_bool(subject.starts_with(&needle)))
        }
        RegionIntrinsic::Intrinsic(Intrinsic::StringIncludes) => {
            if let (Some(needle), Some(subject)) =
                (ctx.read_string_utf8(args[0]), ctx.read_string_utf8(args[1]))
            {
                return Some(val_bool(subject.contains(&needle)));
            }
            let needle = ctx.read_utf16(args[0])?;
            let subject = ctx.read_utf16(args[1])?;
            let matched = needle.is_empty()
                || subject
                    .windows(needle.len())
                    .any(|w| w == needle.as_slice());
            Some(val_bool(matched))
        }
        RegionIntrinsic::Intrinsic(Intrinsic::List(lop)) => exec_list_intrinsic(ctx, *lop, args),
        RegionIntrinsic::Intrinsic(Intrinsic::Float(fop)) => exec_float_intrinsic(ctx, *fop, args),
        RegionIntrinsic::Intrinsic(Intrinsic::Int(iop)) => exec_int_intrinsic(ctx, *iop, args),
        RegionIntrinsic::Intrinsic(Intrinsic::NumberToFloat) => {
            if let Some(f) = ctx.read_f64(args[0]) {
                return ctx.box_f64(f);
            }
            if is_tagged(args[0]) && val_tag(args[0]) == TAG_INT {
                return ctx.box_f64(f64::from(val_payload32(args[0]) as i32));
            }
            None
        }
        RegionIntrinsic::Intrinsic(Intrinsic::FloatMin | Intrinsic::FloatMax) => {
            let that = ctx.read_f64(args[0])?;
            let this = ctx.read_f64(args[1])?;
            let order = match (this.is_nan(), that.is_nan()) {
                (true, true) => Ordering::Equal,
                (true, false) => Ordering::Less,
                (false, true) => Ordering::Greater,
                (false, false) => this.partial_cmp(&that)?,
            };
            let is_min = matches!(op, RegionIntrinsic::Intrinsic(Intrinsic::FloatMin));
            let keep_self = if is_min {
                order != Ordering::Greater
            } else {
                order != Ordering::Less
            };
            ctx.box_f64(if keep_self { this } else { that })
        }
        RegionIntrinsic::Intrinsic(Intrinsic::IntUnsafeDiv | Intrinsic::IntUnsafeRem) => {
            if !is_tagged(args[0])
                || !is_tagged(args[1])
                || val_tag(args[0]) != TAG_INT
                || val_tag(args[1]) != TAG_INT
            {
                return None;
            }
            let a = val_payload32(args[0]) as i32;
            let b = val_payload32(args[1]) as i32;
            if b == 0 {
                return None; // Bail so the Engine raises IntDivisionByZero with span
            }
            let arith = if matches!(op, RegionIntrinsic::Intrinsic(Intrinsic::IntUnsafeRem)) {
                Arith::Rem
            } else {
                Arith::Div
            };
            Some(val_int(int_arith(arith, a, b)))
        }
        RegionIntrinsic::Intrinsic(Intrinsic::PrimitiveCompare) => {
            let ord = values_order(ctx, args[0], args[1])?;
            let tag = match ord {
                Some(Ordering::Less) => "Prelude.Ordering.LT",
                Some(Ordering::Equal) => "Prelude.Ordering.EQ",
                Some(Ordering::Greater) => "Prelude.Ordering.GT",
                None => {
                    let fa = ctx.read_f64(args[0])?;
                    let fb = ctx.read_f64(args[1])?;
                    match fa.is_nan().cmp(&fb.is_nan()) {
                        Ordering::Less => "Prelude.Ordering.LT",
                        Ordering::Equal => "Prelude.Ordering.EQ",
                        Ordering::Greater => "Prelude.Ordering.GT",
                    }
                }
            };
            let tid = ctx.tables().tag_ids.get(tag).copied()? as u32;
            ctx.alloc_tagged(tid, 0, &[], false)
        }
        RegionIntrinsic::Intrinsic(Intrinsic::ListRange) => {
            if !is_tagged(args[0])
                || !is_tagged(args[1])
                || val_tag(args[0]) != TAG_INT
                || val_tag(args[1]) != TAG_INT
            {
                return None;
            }
            let s = val_payload32(args[0]) as i32;
            let e = val_payload32(args[1]) as i32;
            let list_tag = ctx.tables().tag_ids.get("$list").copied()? as u32;
            if e <= s {
                return ctx.alloc_tagged(list_tag, 0, &[], false);
            }
            let count = (i64::from(e) - i64::from(s)) as usize;
            if !ctx.charge_fuel(count as u64) {
                return None;
            }
            let elems: Vec<u64> = (s..e).map(val_int).collect();
            ctx.alloc_tagged(list_tag, elems.len() as u32, &elems, false)
        }
        RegionIntrinsic::Intrinsic(Intrinsic::ArrayToList) => {
            if ctx.list_view(args[0]).is_some() {
                return Some(args[0]);
            }
            let (tid, _, fields) = ctx.unpack_tagged_view(args[0])?;
            if ctx.tag_name(tid)? != "$tuple" {
                return None;
            }
            let list_tag = ctx.tables().tag_ids.get("$list").copied()? as u32;
            ctx.alloc_tagged(list_tag, fields.len() as u32, &fields, false)
        }
        _ => None,
    }
}

fn show_val(ctx: &ArenaCtx<'_>, v: u64) -> Option<String> {
    if let Some(f) = ctx.read_f64(v) {
        return Some(js_number(f));
    }
    if !is_tagged(v) {
        return None;
    }
    match val_tag(v) {
        TAG_UNIT => Some("undefined".into()),
        TAG_BOOL => Some((val_payload32(v) != 0).to_string()),
        TAG_INT => Some((val_payload32(v) as i32).to_string()),
        TAG_NOMINAL => {
            let tag = ctx.tag_name(nominal_tag_id(v))?;
            if tag.starts_with('$') {
                return None;
            }
            Some(tag.rsplit('.').next().unwrap_or(tag).to_owned())
        }
        TAG_PTR => {
            let ptr = val_payload32(v);
            match ctx.read_u32(ptr)? & OBJ_KIND_MASK {
                OBJ_STRING => {
                    let len = ctx.read_u32(ptr + 4)? as usize;
                    let bytes = ctx.read_bytes(ptr + 8, len)?;
                    let s = str::from_utf8(&bytes).ok()?;
                    Some(json_string(s))
                }
                OBJ_UTF16 => {
                    let units = ctx.read_utf16(v)?;
                    Some(show_utf16_string(&units))
                }
                OBJ_TAGGED => {
                    let tag = ctx.tag_name(ctx.read_u32(ptr + 4)?)?;
                    if tag.starts_with('$') {
                        return None;
                    }
                    Some(tag.rsplit('.').next().unwrap_or(tag).to_owned())
                }
                OBJ_BOXED_AGG => {
                    let inner = ctx.read_u64(ptr + 8)?;
                    show_val(ctx, inner)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn exec_float_intrinsic(ctx: &mut ArenaCtx<'_>, op: FloatIntrinsic, args: &[u64]) -> Option<u64> {
    let f = |v: u64| -> Option<f64> {
        ctx.read_f64(v).or_else(|| {
            (is_tagged(v) && val_tag(v) == TAG_INT).then(|| f64::from(val_payload32(v) as i32))
        })
    };
    match op {
        FloatIntrinsic::IsNaN => Some(val_bool(f(args[0])?.is_nan())),
        FloatIntrinsic::IsFinite => Some(val_bool(f(args[0])?.is_finite())),
        FloatIntrinsic::IsInteger => {
            let n = f(args[0])?;
            Some(val_bool(n.is_finite() && n.fract() == 0.0))
        }
        FloatIntrinsic::IsSafeInteger => {
            let n = f(args[0])?;
            Some(val_bool(
                n.is_finite() && n.fract() == 0.0 && n.abs() <= 9_007_199_254_740_991.0,
            ))
        }
        FloatIntrinsic::Abs => ctx.box_f64(f(args[0])?.abs()),
        FloatIntrinsic::Floor => ctx.box_f64(f(args[0])?.floor()),
        FloatIntrinsic::Ceil => ctx.box_f64(f(args[0])?.ceil()),
        FloatIntrinsic::Trunc => ctx.box_f64(f(args[0])?.trunc()),
        FloatIntrinsic::Sqrt => ctx.box_f64(f(args[0])?.sqrt()),
        FloatIntrinsic::Log => ctx.box_f64(js_log(f(args[0])?)),
        FloatIntrinsic::Round => {
            let x = f(args[0])?;
            let r = if !x.is_finite() || x == 0.0 || x.fract() == 0.0 {
                x
            } else if (-0.5..0.0).contains(&x) {
                -0.0
            } else {
                (x + 0.5).floor()
            };
            ctx.box_f64(r)
        }
        _ => None,
    }
}

fn exec_int_intrinsic(_ctx: &ArenaCtx<'_>, op: IntIntrinsic, args: &[u64]) -> Option<u64> {
    if !is_tagged(args[0]) || val_tag(args[0]) != TAG_INT {
        return None;
    }
    let a = val_payload32(args[0]) as i32;
    match op {
        IntIntrinsic::Abs => Some(val_int(a.wrapping_abs())),
        IntIntrinsic::BitNot => Some(val_int(!a)),
        IntIntrinsic::BitAnd
        | IntIntrinsic::BitOr
        | IntIntrinsic::BitXor
        | IntIntrinsic::ShiftLeft
        | IntIntrinsic::ShiftRight
        | IntIntrinsic::ShiftRightUnsigned => {
            if !is_tagged(args[1]) || val_tag(args[1]) != TAG_INT {
                return None;
            }
            let b = val_payload32(args[1]) as i32;
            let r = match op {
                IntIntrinsic::BitAnd => a & b,
                IntIntrinsic::BitOr => a | b,
                IntIntrinsic::BitXor => a ^ b,
                IntIntrinsic::ShiftLeft => a.wrapping_shl(b as u32),
                IntIntrinsic::ShiftRight => a.wrapping_shr(b as u32),
                IntIntrinsic::ShiftRightUnsigned => ((a as u32).wrapping_shr(b as u32)) as i32,
                _ => unreachable!(),
            };
            Some(val_int(r))
        }
        _ => None,
    }
}

pub(crate) fn handle_prim_record_update(
    host: &mut dyn ArenaHost,
    update_idx: i32,
    object: u64,
    count: i32,
) -> u64 {
    let Some(label_ids) = host
        .host_data()
        .tables
        .record_updates
        .get(update_idx as usize)
        .cloned()
    else {
        return 0;
    };
    let mut ctx = ArenaCtx::new(host);
    if let Some(v) = exec_record_update(&mut ctx, &label_ids, object, count.max(0) as usize) {
        v
    } else {
        ctx.bail(BAILOUT_GUARD);
        0
    }
}

fn exec_record_update(
    ctx: &mut ArenaCtx<'_>,
    label_ids: &[usize],
    object: u64,
    count: usize,
) -> Option<u64> {
    if label_ids.len() != count || !is_tagged(object) || val_tag(object) != TAG_PTR {
        return None;
    }
    let rec_ptr = val_payload32(object);
    if (ctx.read_u32(rec_ptr)? & OBJ_KIND_MASK) != OBJ_RECORD {
        return None;
    }
    let rec_count = ctx.read_u32(rec_ptr + 4)?;
    let mut entries = Vec::with_capacity(rec_count as usize);
    for i in 0..rec_count {
        let fid = ctx.read_u32(rec_ptr + 8 + i * 16)?;
        let val = ctx.read_u64(rec_ptr + 8 + i * 16 + 8)?;
        entries.push((fid, val));
    }
    for (idx, &lid) in label_ids.iter().enumerate() {
        let rep = ctx.read_u64((SCRATCH_ARGS_ADDR + (idx as i32) * 8) as u32)?;
        let lid_u32 = lid as u32;
        let pos = entries.iter().position(|(fid, _)| *fid == lid_u32)?;
        entries[pos].1 = rep;
    }
    let size = i32::try_from(8 + entries.len() * 16).ok()?;
    let new_ptr = ctx.alloc_bytes(size)?;
    ctx.write_u32(new_ptr, OBJ_RECORD);
    ctx.write_u32(new_ptr + 4, rec_count);
    for (i, (fid, val)) in entries.into_iter().enumerate() {
        let base = new_ptr + 8 + (i as u32) * 16;
        ctx.write_u32(base, fid);
        ctx.write_u32(base + 4, 0);
        ctx.write_u64(base + 8, val);
    }
    Some(val_ptr(new_ptr))
}

fn resolve_read_index(kind: StringReadKind, idx: i32, len: usize) -> Option<usize> {
    let resolved = if kind == StringReadKind::At && idx < 0 {
        i64::try_from(len).unwrap_or(i64::MAX) + i64::from(idx)
    } else {
        i64::from(idx)
    };
    if resolved < 0 {
        return None;
    }
    let pos = usize::try_from(resolved).ok()?;
    (pos < len).then_some(pos)
}

fn eval_string_read_raw(ctx: &mut ArenaCtx<'_>, kind: StringReadKind, args: &[u64]) -> Option<u64> {
    if !is_tagged(args[0])
        || val_tag(args[0]) != TAG_INT
        || !is_tagged(args[1])
        || val_tag(args[1]) != TAG_PTR
    {
        return None;
    }
    let idx = val_payload32(args[0]) as i32;
    let ptr = val_payload32(args[1]);
    let hdr = ctx.read_u32(ptr)?;
    let len = ctx.read_u32(ptr + 4)? as usize;
    let out = match hdr & OBJ_KIND_MASK {
        OBJ_STRING => {
            let bytes = ctx.read_bytes(ptr + 8, len)?;
            if bytes.is_ascii() {
                ctx.write_u32(ptr, hdr | OBJ_FLAG_STRING_ASCII);
                resolve_read_index(kind, idx, bytes.len()).map(|i| i32::from(bytes[i]))
            } else {
                let s = str::from_utf8(&bytes).ok()?;
                let units: Vec<u16> = s.encode_utf16().collect();
                resolve_read_index(kind, idx, units.len()).and_then(|i| match kind {
                    StringReadKind::CodePointAt => StringUnits::Utf16(&units).code_point_at(i),
                    StringReadKind::CharCodeAt | StringReadKind::CharAt | StringReadKind::At => {
                        Some(i32::from(units[i]))
                    }
                })
            }
        }
        OBJ_UTF16 => resolve_read_index(kind, idx, len).and_then(|i| {
            let raw = ctx.read_bytes(ptr + 8 + (i as u32) * 2, 2)?;
            let first = u16::from_le_bytes([raw[0], raw[1]]);
            if kind == StringReadKind::CodePointAt
                && (0xD800..=0xDBFF).contains(&first)
                && i + 1 < len
            {
                let next_raw = ctx.read_bytes(ptr + 8 + ((i + 1) as u32) * 2, 2)?;
                let second = u16::from_le_bytes([next_raw[0], next_raw[1]]);
                if (0xDC00..=0xDFFF).contains(&second) {
                    let cp = 0x10000
                        + ((u32::from(first) - 0xD800) << 10)
                        + (u32::from(second) - 0xDC00);
                    return i32::try_from(cp).ok();
                }
            }
            Some(i32::from(first))
        }),
        _ => return None,
    };
    Some(val_int(out.unwrap_or(-1)))
}
