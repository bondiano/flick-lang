//! Native-region linear-memory execution for non-callback `ListIntrinsic` ops.

#![cfg(feature = "wasm-region-emit")]

use flick_core::ir::memory::ListIntrinsic;

use super::layout::{OBJ_LIST_SLICE, TAG_INT, is_tagged, val_int, val_payload32, val_ptr, val_tag};
use super::runtime_ops::ArenaCtx;

fn read_int(val: u64) -> Option<i32> {
    (is_tagged(val) && val_tag(val) == TAG_INT).then(|| val_payload32(val) as i32)
}

fn alloc_slice(
    ctx: &mut ArenaCtx<'_>,
    list_tag: u32,
    backing: u32,
    offset: u32,
    len: u32,
) -> Option<u64> {
    if len == 0 {
        return ctx.alloc_tagged(list_tag, 0, &[], false);
    }
    let ptr = ctx.alloc_bytes(16)?;
    ctx.write_u32(ptr, OBJ_LIST_SLICE);
    ctx.write_u32(ptr + 4, len);
    ctx.write_u32(ptr + 8, backing);
    ctx.write_u32(ptr + 12, offset);
    Some(val_ptr(ptr))
}

fn read_slice_elems(
    ctx: &ArenaCtx<'_>,
    backing: u32,
    off: u32,
    len: u32,
    out: &mut Vec<u64>,
) -> Option<()> {
    out.reserve(len as usize);
    for i in 0..len {
        out.push(ctx.read_u64(backing + 16 + (off + i) * 8)?);
    }
    Some(())
}

pub(super) fn exec_list_intrinsic(
    ctx: &mut ArenaCtx<'_>,
    op: ListIntrinsic,
    args: &[u64],
) -> Option<u64> {
    if op == ListIntrinsic::Length {
        let len = ctx.list_or_tuple_len(args[0])?;
        return Some(val_int(i32::try_from(len).unwrap_or(i32::MAX)));
    }
    let list_tag = ctx.tables().tag_ids.get("$list").copied()? as u32;
    match op {
        ListIntrinsic::Get => {
            let some_tag = ctx.tables().tag_ids.get("Prelude.Option.Some").copied()? as u32;
            let none_tag = ctx.tables().tag_ids.get("Prelude.Option.None").copied()? as u32;
            let idx = read_int(args[0])?;
            let (backing, off, len) = ctx.list_view(args[1])?;
            if let Ok(i) = u32::try_from(idx)
                && i < len
            {
                let item = ctx.read_u64(backing + 16 + (off + i) * 8)?;
                ctx.alloc_tagged(some_tag, 1, &[item], false)
            } else {
                ctx.alloc_tagged(none_tag, 0, &[], false)
            }
        }
        ListIntrinsic::Set => {
            let idx = read_int(args[0])?;
            let (backing, off, len) = ctx.list_view(args[2])?;
            if !ctx.charge_fuel(u64::from(len)) {
                return None;
            }
            let Ok(i) = u32::try_from(idx) else {
                return Some(args[2]);
            };
            if i >= len {
                return Some(args[2]);
            }
            let mut elems = Vec::with_capacity(len as usize);
            read_slice_elems(ctx, backing, off, len, &mut elems)?;
            elems[i as usize] = args[1];
            ctx.alloc_tagged(list_tag, len, &elems, false)
        }
        ListIntrinsic::Repeat => {
            let count = u32::try_from(read_int(args[0])?.max(0)).unwrap_or(0);
            if !ctx.charge_fuel(u64::from(count)) {
                return None;
            }
            let elems = vec![args[1]; count as usize];
            ctx.alloc_tagged(list_tag, count, &elems, false)
        }
        ListIntrinsic::Reverse => {
            let (backing, off, len) = ctx.list_view(args[0])?;
            if !ctx.charge_fuel(u64::from(len)) {
                return None;
            }
            let mut elems = Vec::with_capacity(len as usize);
            for i in (0..len).rev() {
                elems.push(ctx.read_u64(backing + 16 + (off + i) * 8)?);
            }
            ctx.alloc_tagged(list_tag, len, &elems, false)
        }
        ListIntrinsic::Concat => {
            let (ob, oo, olen) = ctx.list_view(args[0])?;
            if !ctx.charge_fuel(u64::from(olen)) {
                return None;
            }
            let mut flat = Vec::new();
            for i in 0..olen {
                let inner = ctx.read_u64(ob + 16 + (oo + i) * 8)?;
                let (ib, io, ilen) = ctx.list_view(inner)?;
                if !ctx.charge_fuel(u64::from(ilen)) {
                    return None;
                }
                read_slice_elems(ctx, ib, io, ilen, &mut flat)?;
            }
            let total = u32::try_from(flat.len()).ok()?;
            ctx.alloc_tagged(list_tag, total, &flat, false)
        }
        ListIntrinsic::Take
        | ListIntrinsic::Drop
        | ListIntrinsic::TakeRight
        | ListIntrinsic::DropRight
        | ListIntrinsic::Slice => exec_window(ctx, op, list_tag, args),
        ListIntrinsic::Zip => exec_zip(ctx, list_tag, args),
        ListIntrinsic::Unzip => exec_unzip(ctx, list_tag, args),
        _ => None,
    }
}

fn exec_window(
    ctx: &mut ArenaCtx<'_>,
    op: ListIntrinsic,
    list_tag: u32,
    args: &[u64],
) -> Option<u64> {
    match op {
        ListIntrinsic::Take | ListIntrinsic::Drop => {
            let n = u32::try_from(read_int(args[0])?.max(0)).unwrap_or(0);
            let (backing, off, len) = ctx.list_view(args[1])?;
            let cut = n.min(len);
            if op == ListIntrinsic::Take {
                alloc_slice(ctx, list_tag, backing, off, cut)
            } else {
                alloc_slice(ctx, list_tag, backing, off + cut, len - cut)
            }
        }
        ListIntrinsic::TakeRight | ListIntrinsic::DropRight => {
            let n = u32::try_from(read_int(args[0])?.max(0)).unwrap_or(0);
            let (backing, off, len) = ctx.list_view(args[1])?;
            let cut = n.min(len);
            if op == ListIntrinsic::TakeRight {
                alloc_slice(ctx, list_tag, backing, off + len - cut, cut)
            } else {
                alloc_slice(ctx, list_tag, backing, off, len - cut)
            }
        }
        ListIntrinsic::Slice => {
            let s_raw = read_int(args[0])?;
            let e_raw = read_int(args[1])?;
            let (backing, off, len) = ctx.list_view(args[2])?;
            let clamp = |raw: i32| {
                let len_i = i64::from(len);
                let idx = if raw < 0 {
                    (len_i + i64::from(raw)).max(0)
                } else {
                    i64::from(raw).min(len_i)
                };
                u32::try_from(idx).unwrap_or(len)
            };
            let s = clamp(s_raw);
            let e = clamp(e_raw);
            if s < e {
                alloc_slice(ctx, list_tag, backing, off + s, e - s)
            } else {
                ctx.alloc_tagged(list_tag, 0, &[], false)
            }
        }
        _ => None,
    }
}

fn exec_zip(ctx: &mut ArenaCtx<'_>, list_tag: u32, args: &[u64]) -> Option<u64> {
    let tuple_tag = ctx.tables().tag_ids.get("$tuple").copied()? as u32;
    let (lb, lo, ll) = ctx.list_view(args[0])?;
    let (rb, ro, rl) = ctx.list_view(args[1])?;
    let n = ll.min(rl);
    if !ctx.charge_fuel(u64::from(n)) {
        return None;
    }
    let mut pairs = Vec::with_capacity(n as usize);
    for i in 0..n {
        let a = ctx.read_u64(lb + 16 + (lo + i) * 8)?;
        let b = ctx.read_u64(rb + 16 + (ro + i) * 8)?;
        pairs.push(ctx.alloc_tagged(tuple_tag, 2, &[a, b], false)?);
    }
    ctx.alloc_tagged(list_tag, n, &pairs, false)
}

fn exec_unzip(ctx: &mut ArenaCtx<'_>, list_tag: u32, args: &[u64]) -> Option<u64> {
    let tuple_tag = ctx.tables().tag_ids.get("$tuple").copied()? as u32;
    let (pb, po, plen) = ctx.list_view(args[0])?;
    if !ctx.charge_fuel(u64::from(plen)) {
        return None;
    }
    let mut firsts = Vec::with_capacity(plen as usize);
    let mut seconds = Vec::with_capacity(plen as usize);
    for i in 0..plen {
        let pair = ctx.read_u64(pb + 16 + (po + i) * 8)?;
        let (tid, ord, fields) = ctx.unpack_tagged_view(pair)?;
        if tid != tuple_tag || ord != 2 || fields.len() != 2 {
            return None;
        }
        firsts.push(fields[0]);
        seconds.push(fields[1]);
    }
    let l1 = ctx.alloc_tagged(list_tag, plen, &firsts, false)?;
    let l2 = ctx.alloc_tagged(list_tag, plen, &seconds, false)?;
    ctx.alloc_tagged(tuple_tag, 2, &[l1, l2], false)
}
