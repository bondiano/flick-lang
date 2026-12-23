//! Structural equality, `SameValueZero`/`Ref.same`, and ordering on Wasm arena values.

#![cfg(feature = "wasm-region-emit")]

use std::cmp::Ordering;

use super::layout::{
    OBJ_I64, OBJ_KIND_MASK, OBJ_LIST_SLICE, OBJ_RECORD, OBJ_U64, SMALL_FLOAT32, TAG_BOOL,
    TAG_EXTERNAL_CELL, TAG_INT, TAG_NOMINAL, TAG_PTR, TAG_SMALL_NUM, TAG_UNIT, is_tagged,
    val_payload32, val_tag,
};
use super::runtime_ops::{ArenaCtx, small_bits};

#[expect(
    clippy::too_many_lines,
    clippy::float_cmp,
    reason = "SameValueZero float comparison semantics match Flick VM specification"
)]
pub(crate) fn values_equal(ctx: &ArenaCtx<'_>, left: u64, right: u64) -> Option<bool> {
    let mut stack = vec![(left, right)];
    while let Some((a, b)) = stack.pop() {
        if let (Some(fa), Some(fb)) = (ctx.read_f64(a), ctx.read_f64(b)) {
            if fa != fb && !(fa.is_nan() && fb.is_nan()) {
                return Some(false);
            }
            continue;
        }
        if !is_tagged(a) || !is_tagged(b) {
            return Some(false);
        }
        let (ta, tb) = (val_tag(a), val_tag(b));
        if matches!(ta, TAG_UNIT | TAG_BOOL | TAG_INT | TAG_SMALL_NUM) {
            if ta != tb {
                return Some(false);
            }
            if ta == TAG_SMALL_NUM {
                let sa = ((a >> 32) & 0xF) as u32;
                let sb = ((b >> 32) & 0xF) as u32;
                if sa != sb {
                    return Some(false);
                }
                if sa == SMALL_FLOAT32 {
                    let fa = f32::from_bits(val_payload32(a));
                    let fb = f32::from_bits(val_payload32(b));
                    if fa != fb && !(fa.is_nan() && fb.is_nan()) {
                        return Some(false);
                    }
                    continue;
                }
            }
            if a != b {
                return Some(false);
            }
            continue;
        }
        if ta == TAG_EXTERNAL_CELL || tb == TAG_EXTERNAL_CELL {
            // a cell is equal only to itself: one cell has one handle in a region
            if a != b {
                return Some(false);
            }
            continue;
        }
        if (ta == TAG_NOMINAL || ta == TAG_PTR) && (tb == TAG_NOMINAL || tb == TAG_PTR) {
            if let (Some((t1, o1, f1)), Some((t2, o2, f2))) =
                (ctx.unpack_tagged_view(a), ctx.unpack_tagged_view(b))
            {
                let list_tag = ctx.tables().tag_ids.get("$list").copied()? as u32;
                if (t1 == list_tag || is_list_slice(ctx, a))
                    && (t2 == list_tag || is_list_slice(ctx, b))
                {
                    // Handled below if list_slice
                } else {
                    if ctx.tag_name(t1)? != ctx.tag_name(t2)? || o1 != o2 {
                        return Some(false);
                    }
                    for i in 0..(o1 as usize) {
                        stack.push((f1[i], f2[i]));
                    }
                    continue;
                }
            }
            if let (Some((b1, o1, l1)), Some((b2, o2, l2))) = (ctx.list_view(a), ctx.list_view(b)) {
                if l1 != l2 {
                    return Some(false);
                }
                for i in 0..l1 {
                    stack.push((
                        ctx.read_u64(b1 + 16 + (o1 + i) * 8)?,
                        ctx.read_u64(b2 + 16 + (o2 + i) * 8)?,
                    ));
                }
                continue;
            }
            if let (Some(u1), Some(u2)) = (ctx.read_utf16(a), ctx.read_utf16(b)) {
                if u1 != u2 {
                    return Some(false);
                }
                continue;
            }
            if ta == TAG_PTR && tb == TAG_PTR {
                let (pa, pb) = (val_payload32(a), val_payload32(b));
                let (ka, kb) = (
                    ctx.read_u32(pa)? & OBJ_KIND_MASK,
                    ctx.read_u32(pb)? & OBJ_KIND_MASK,
                );
                if ka != kb {
                    return Some(false);
                }
                match ka {
                    OBJ_I64 | OBJ_U64 => {
                        if ctx.read_u64(pa + 8)? != ctx.read_u64(pb + 8)? {
                            return Some(false);
                        }
                        continue;
                    }
                    OBJ_RECORD => {
                        let ca = ctx.read_u32(pa + 4)?;
                        let cb = ctx.read_u32(pb + 4)?;
                        if ca != cb {
                            return Some(false);
                        }
                        for i in 0..ca {
                            let fid_a = ctx.read_u32(pa + 8 + i * 16)?;
                            let val_a = ctx.read_u64(pa + 8 + i * 16 + 8)?;
                            let mut found = None;
                            for j in 0..cb {
                                if ctx.read_u32(pb + 8 + j * 16)? == fid_a {
                                    found = Some(ctx.read_u64(pb + 8 + j * 16 + 8)?);
                                    break;
                                }
                            }
                            let Some(val_b) = found else {
                                return Some(false);
                            };
                            stack.push((val_a, val_b));
                        }
                        continue;
                    }
                    _ => return None,
                }
            }
        }
        return Some(false);
    }
    Some(true)
}

fn is_list_slice(ctx: &ArenaCtx<'_>, v: u64) -> bool {
    is_tagged(v)
        && val_tag(v) == TAG_PTR
        && ctx
            .read_u32(val_payload32(v))
            .is_some_and(|h| (h & OBJ_KIND_MASK) == OBJ_LIST_SLICE)
}

#[expect(
    clippy::float_cmp,
    reason = "SameValue float comparison semantics match Flick VM specification"
)]
pub(crate) fn values_same(ctx: &ArenaCtx<'_>, left: u64, right: u64) -> Option<bool> {
    if let (Some(fa), Some(fb)) = (ctx.read_f64(left), ctx.read_f64(right)) {
        return Some(fa == fb);
    }
    if let (Some(a), Some(b)) = (
        small_bits(left, SMALL_FLOAT32),
        small_bits(right, SMALL_FLOAT32),
    ) {
        return Some(f32::from_bits(a) == f32::from_bits(b));
    }
    if let (Some(u1), Some(u2)) = (ctx.read_utf16(left), ctx.read_utf16(right)) {
        // String vs Utf16 exact match on UTF-16 units if both are String or both Utf16:
        let k1 = ctx.read_u32(val_payload32(left))? & OBJ_KIND_MASK;
        let k2 = ctx.read_u32(val_payload32(right))? & OBJ_KIND_MASK;
        return Some(k1 == k2 && u1 == u2);
    }
    values_equal(ctx, left, right)
}

#[expect(
    clippy::option_option,
    reason = "outer Option indicates runtime bailout/error; inner Option represents partial float ordering"
)]
pub(crate) fn values_order(ctx: &ArenaCtx<'_>, left: u64, right: u64) -> Option<Option<Ordering>> {
    if let (Some(fa), Some(fb)) = (ctx.read_f64(left), ctx.read_f64(right)) {
        return Some(fa.partial_cmp(&fb));
    }
    if !is_tagged(left) || !is_tagged(right) {
        return None;
    }
    match (val_tag(left), val_tag(right)) {
        (TAG_INT, TAG_INT) => Some(Some(
            (val_payload32(left) as i32).cmp(&(val_payload32(right) as i32)),
        )),
        (TAG_BOOL, TAG_BOOL) => Some(Some(
            (val_payload32(left) != 0).cmp(&(val_payload32(right) != 0)),
        )),
        (TAG_PTR, TAG_PTR) => {
            if let (Some(u1), Some(u2)) = (ctx.read_utf16(left), ctx.read_utf16(right)) {
                return Some(Some(u1.cmp(&u2)));
            }
            None
        }
        _ => None,
    }
}
