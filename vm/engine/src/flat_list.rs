//! Native `FlatHeap` fast-path execution for O(1) and linear `List` /
//! `ListRange` / `ArrayToList` intrinsics, avoiding cold-heap round-trips and
//! preserving element pointer identities (`OBJ_CELL`, `OBJ_VAR_CELL`, `Lazy`).

use std::mem;

use flick_core::ir::memory::{Intrinsic, ListIntrinsic};
use flick_vm_core::Error;
use flick_vm_core::flat::cold::ColdObject;
use flick_vm_core::flat::layout::{
    OBJ_FLAG_COLD_PAYLOAD, OBJ_TAGGED, word0_flags, word0_kind, word1_aux_id,
};
use flick_vm_core::flat::{FlatHeap, FlatVal, TAG_LIST, TAG_NONE, TAG_SOME, TAG_TUPLE};

use super::flat_hamt_hash::{
    alloc_list, alloc_option_none, alloc_option_some, alloc_tuple, flat_charge, slice_vals,
};

fn backing_slot(heap: &FlatHeap, backing_ptr: u32, idx: usize) -> Result<FlatVal, Error> {
    let w0 = heap.word0(backing_ptr);
    if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
        Ok(heap.slot(backing_ptr, idx))
    } else if let Some(ColdObject::LargeAggregate { fields, .. }) =
        heap.cold_get(word1_aux_id(heap.word1(backing_ptr)))
    {
        Ok(fields[idx])
    } else {
        Err(Error::PatternKind("list"))
    }
}

fn dup_vals(heap: &mut FlatHeap, vals: &[FlatVal]) -> Result<Vec<FlatVal>, Error> {
    let mut out = Vec::with_capacity(vals.len());
    for &v in vals {
        match heap.dup(v) {
            Ok(owned) => out.push(owned),
            Err(err) => {
                heap.drop_values(out)?;
                return Err(err);
            }
        }
    }
    Ok(out)
}

/// The items of `list`, which this takes.
#[cfg(feature = "wasm-region-emit")]
pub(super) fn take_items(heap: &mut FlatHeap, list: FlatVal) -> Result<Vec<FlatVal>, Error> {
    let items = slice_vals(heap, list)?;
    let items = dup_vals(heap, &items)?;
    heap.drop_val(list)?;
    Ok(items)
}

pub(super) fn make_slice(
    heap: &mut FlatHeap,
    backing_ptr: u32,
    offset: usize,
    len: usize,
) -> Result<FlatVal, Error> {
    if len == 0 {
        return alloc_list(heap, &[]);
    }
    let backing_val = heap.dup(heap.ptr_val_at(backing_ptr))?;
    let val = heap.alloc_list_slice(backing_val, offset, len);
    if let Err(err) = heap.check_byte_limit() {
        let _ = heap.drop_val(val);
        return Err(err);
    }
    Ok(val)
}

pub(super) fn try_eval_list_flat(
    heap: &mut FlatHeap,
    kind: Intrinsic,
    args: &[FlatVal],
    fuel: &mut u64,
) -> Option<Result<FlatVal, Error>> {
    match kind {
        Intrinsic::List(op) => try_eval_list_intrinsic(heap, op, args, fuel),
        Intrinsic::ListRange => Some(eval_list_range(heap, args[0], args[1], fuel)),
        Intrinsic::ArrayToList => Some(eval_array_to_list(heap, args[0], fuel)),
        _ => None,
    }
}

fn eval_list_range(
    heap: &mut FlatHeap,
    start_val: FlatVal,
    end_val: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    flat_charge(fuel, 1)?;
    let start = start_val.as_int().ok_or(Error::ExpectedInt)?;
    let end = end_val.as_int().ok_or(Error::ExpectedInt)?;
    if end <= start {
        return alloc_list(heap, &[]);
    }
    let count = usize::try_from(i64::from(end) - i64::from(start))
        .map_err(|_| Error::UnsupportedPrimitive("list range length overflow".to_owned()))?;
    flat_charge(fuel, count)?;
    let vals: Vec<FlatVal> = (start..end).map(FlatVal::from_int).collect();
    alloc_list(heap, &vals)
}

fn eval_array_to_list(heap: &mut FlatHeap, val: FlatVal, fuel: &mut u64) -> Result<FlatVal, Error> {
    flat_charge(fuel, 1)?;
    if heap.list_view(val).is_ok() {
        return heap.dup(val);
    }
    let ptr = heap
        .check_ptr(val)
        .map_err(|_| Error::PatternKind("list"))?;
    let w0 = heap.word0(ptr);
    if word0_kind(w0) != OBJ_TAGGED {
        return Err(Error::PatternKind("list"));
    }
    let (tag, ord, len) = heap.tagged_info(val)?;
    if tag != TAG_TUPLE || ord != len {
        return Err(Error::PatternKind("list"));
    }
    let mut vals = Vec::with_capacity(len);
    for i in 0..len {
        let slot = backing_slot(heap, ptr, i)?;
        match heap.dup(slot) {
            Ok(owned) => vals.push(owned),
            Err(err) => {
                heap.drop_values(vals)?;
                return Err(err);
            }
        }
    }
    alloc_list(heap, &vals)
}

fn list_length(heap: &FlatHeap, value: FlatVal) -> Result<FlatVal, Error> {
    let len = match heap.list_view(value) {
        Ok((_, _, len)) => len,
        Err(Error::PatternKind("list")) => {
            let (tag, ord, len) = heap
                .tagged_info(value)
                .map_err(|_| Error::PatternKind("list"))?;
            if tag != TAG_TUPLE || ord != len {
                return Err(Error::PatternKind("list"));
            }
            len
        }
        Err(err) => return Err(err),
    };
    Ok(FlatVal::from_int(i32::try_from(len).unwrap_or(i32::MAX)))
}

pub(super) fn list_get_elem(
    heap: &mut FlatHeap,
    index: FlatVal,
    list: FlatVal,
    need_val: bool,
) -> Result<Option<FlatVal>, Error> {
    let idx = index.as_int().ok_or(Error::ExpectedInt)?;
    let (backing, offset, len) = heap.list_view(list)?;
    if let Ok(i) = usize::try_from(idx)
        && i < len
    {
        if need_val {
            let slot = backing_slot(heap, backing.word_idx, offset + i)?;
            Ok(Some(heap.dup(slot)?))
        } else {
            Ok(Some(FlatVal::UNIT))
        }
    } else {
        Ok(None)
    }
}

fn list_get(heap: &mut FlatHeap, index: FlatVal, list: FlatVal) -> Result<FlatVal, Error> {
    match list_get_elem(heap, index, list, true)? {
        Some(owned) => alloc_option_some(heap, owned),
        None => alloc_option_none(heap),
    }
}

fn list_take_drop(
    heap: &mut FlatHeap,
    count_val: FlatVal,
    list: FlatVal,
    take: bool,
) -> Result<FlatVal, Error> {
    let raw = count_val.as_int().ok_or(Error::ExpectedInt)?;
    let (backing, offset, len) = heap.list_view(list)?;
    let count = usize::try_from(raw.max(0)).unwrap_or(0).min(len);
    let (new_off, new_len) = if take {
        (offset, count)
    } else {
        (offset + count, len - count)
    };
    make_slice(heap, backing.word_idx, new_off, new_len)
}

fn list_take_drop_right(
    heap: &mut FlatHeap,
    count_val: FlatVal,
    list: FlatVal,
    take: bool,
) -> Result<FlatVal, Error> {
    let raw = count_val.as_int().ok_or(Error::ExpectedInt)?;
    let (backing, offset, len) = heap.list_view(list)?;
    let count = usize::try_from(raw.max(0)).unwrap_or(0).min(len);
    let (new_off, new_len) = if take {
        (offset + (len - count), count)
    } else {
        (offset, len - count)
    };
    make_slice(heap, backing.word_idx, new_off, new_len)
}

fn list_slice(
    heap: &mut FlatHeap,
    start_val: FlatVal,
    end_val: FlatVal,
    list: FlatVal,
) -> Result<FlatVal, Error> {
    let start_raw = start_val.as_int().ok_or(Error::ExpectedInt)?;
    let end_raw = end_val.as_int().ok_or(Error::ExpectedInt)?;
    let (backing, offset, len) = heap.list_view(list)?;
    let clamp = |raw: i32| {
        let len_i = i64::try_from(len).unwrap_or(i64::MAX);
        let idx = if raw < 0 {
            (len_i + i64::from(raw)).max(0)
        } else {
            i64::from(raw).min(len_i)
        };
        usize::try_from(idx).unwrap_or(len)
    };
    let start = clamp(start_raw);
    let end = clamp(end_raw);
    if start < end {
        make_slice(heap, backing.word_idx, offset + start, end - start)
    } else {
        alloc_list(heap, &[])
    }
}

fn list_repeat(
    heap: &mut FlatHeap,
    count_val: FlatVal,
    item: FlatVal,
    at_least_one: bool,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let raw = count_val.as_int().ok_or(Error::ExpectedInt)?;
    let min = usize::from(at_least_one);
    let count = usize::try_from(raw.max(0)).unwrap_or(0).max(min);
    flat_charge(fuel, count)?;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        match heap.dup(item) {
            Ok(v) => out.push(v),
            Err(err) => {
                heap.drop_values(out)?;
                return Err(err);
            }
        }
    }
    alloc_list(heap, &out)
}

fn list_set(
    heap: &mut FlatHeap,
    index: FlatVal,
    item: FlatVal,
    list: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let idx = index.as_int().ok_or(Error::ExpectedInt)?;
    let (_, _, len) = heap.list_view(list)?;
    let Some(i) = usize::try_from(idx).ok().filter(|&i| i < len) else {
        return heap.dup(list);
    };
    let new = heap.dup(item)?;
    if let Some(old) = heap.replace_item(list, i, new)? {
        heap.drop_val(old)?;
        return heap.dup(list);
    }
    heap.drop_val(new)?;
    flat_charge(fuel, len)?;
    let vals = slice_vals(heap, list)?;
    let mut owned = dup_vals(heap, &vals)?;
    match heap.dup(item) {
        Ok(val) => {
            let old = mem::replace(&mut owned[i], val);
            heap.drop_val(old)?;
            alloc_list(heap, &owned)
        }
        Err(err) => {
            heap.drop_values(owned)?;
            Err(err)
        }
    }
}

fn list_reverse(heap: &mut FlatHeap, list: FlatVal, fuel: &mut u64) -> Result<FlatVal, Error> {
    let mut vals = slice_vals(heap, list)?;
    flat_charge(fuel, vals.len())?;
    vals.reverse();
    let owned = dup_vals(heap, &vals)?;
    alloc_list(heap, &owned)
}

fn list_concat(heap: &mut FlatHeap, outer: FlatVal, fuel: &mut u64) -> Result<FlatVal, Error> {
    let outer_vals = slice_vals(heap, outer)?;
    flat_charge(fuel, outer_vals.len())?;
    let mut flat = Vec::new();
    for inner in outer_vals {
        let inner_vals = match slice_vals(heap, inner) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_values(flat)?;
                return Err(err);
            }
        };
        flat_charge(fuel, inner_vals.len()).inspect_err(|_| {
            let _ = heap.drop_values(mem::take(&mut flat));
        })?;
        for elem in inner_vals {
            match heap.dup(elem) {
                Ok(v) => flat.push(v),
                Err(err) => {
                    heap.drop_values(flat)?;
                    return Err(err);
                }
            }
        }
    }
    alloc_list(heap, &flat)
}

fn list_split_at(
    heap: &mut FlatHeap,
    n_val: FlatVal,
    list: FlatVal,
    at_least_one: bool,
) -> Result<FlatVal, Error> {
    let raw = n_val.as_int().ok_or(Error::ExpectedInt)?;
    let (backing, offset, len) = heap.list_view(list)?;
    let min = usize::from(at_least_one);
    let cut = usize::try_from(raw.max(0)).unwrap_or(0).max(min).min(len);
    let left = make_slice(heap, backing.word_idx, offset, cut)?;
    let right = match make_slice(heap, backing.word_idx, offset + cut, len - cut) {
        Ok(v) => v,
        Err(err) => {
            heap.drop_val(left)?;
            return Err(err);
        }
    };
    alloc_tuple(heap, &[left, right])
}

fn list_zip(
    heap: &mut FlatHeap,
    left: FlatVal,
    right: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let lr = slice_vals(heap, left)?;
    let rr = slice_vals(heap, right)?;
    let n = lr.len().min(rr.len());
    flat_charge(fuel, n)?;
    let mut pairs = Vec::with_capacity(n);
    for i in 0..n {
        let a = match heap.dup(lr[i]) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_values(pairs)?;
                return Err(err);
            }
        };
        let b = match heap.dup(rr[i]) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_val(a)?;
                heap.drop_values(pairs)?;
                return Err(err);
            }
        };
        match alloc_tuple(heap, &[a, b]) {
            Ok(pair) => pairs.push(pair),
            Err(err) => {
                heap.drop_values(pairs)?;
                return Err(err);
            }
        }
    }
    alloc_list(heap, &pairs)
}

fn list_unzip(heap: &mut FlatHeap, pairs_list: FlatVal, fuel: &mut u64) -> Result<FlatVal, Error> {
    let pairs = slice_vals(heap, pairs_list)?;
    flat_charge(fuel, pairs.len())?;
    let mut firsts = Vec::with_capacity(pairs.len());
    let mut seconds = Vec::with_capacity(pairs.len());
    for pair in pairs {
        let Ok(ptr) = heap.check_ptr(pair) else {
            heap.drop_values(firsts)?;
            heap.drop_values(seconds)?;
            return Err(Error::PatternKind("tuple"));
        };
        let Ok((tag, _, len)) = heap.tagged_info(pair) else {
            heap.drop_values(firsts)?;
            heap.drop_values(seconds)?;
            return Err(Error::PatternKind("tuple"));
        };
        if tag != TAG_TUPLE || len != 2 {
            heap.drop_values(firsts)?;
            heap.drop_values(seconds)?;
            return Err(Error::PatternKind("tuple"));
        }
        let a_raw = match backing_slot(heap, ptr, 0) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_values(firsts)?;
                heap.drop_values(seconds)?;
                return Err(err);
            }
        };
        let b_raw = match backing_slot(heap, ptr, 1) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_values(firsts)?;
                heap.drop_values(seconds)?;
                return Err(err);
            }
        };
        match (heap.dup(a_raw), heap.dup(b_raw)) {
            (Ok(a), Ok(b)) => {
                firsts.push(a);
                seconds.push(b);
            }
            (Ok(a), Err(err)) | (Err(err), Ok(a)) => {
                heap.drop_val(a)?;
                heap.drop_values(firsts)?;
                heap.drop_values(seconds)?;
                return Err(err);
            }
            (Err(err), Err(_)) => {
                heap.drop_values(firsts)?;
                heap.drop_values(seconds)?;
                return Err(err);
            }
        }
    }
    let left_list = match alloc_list(heap, &firsts) {
        Ok(v) => v,
        Err(err) => {
            heap.drop_values(seconds)?;
            return Err(err);
        }
    };
    let right_list = match alloc_list(heap, &seconds) {
        Ok(v) => v,
        Err(err) => {
            heap.drop_val(left_list)?;
            return Err(err);
        }
    };
    alloc_tuple(heap, &[left_list, right_list])
}

fn try_eval_list_intrinsic(
    heap: &mut FlatHeap,
    op: ListIntrinsic,
    args: &[FlatVal],
    fuel: &mut u64,
) -> Option<Result<FlatVal, Error>> {
    let res = match op {
        ListIntrinsic::Length => flat_charge(fuel, 1).and_then(|()| list_length(heap, args[0])),
        ListIntrinsic::Get => flat_charge(fuel, 1).and_then(|()| list_get(heap, args[0], args[1])),
        ListIntrinsic::Take => {
            flat_charge(fuel, 1).and_then(|()| list_take_drop(heap, args[0], args[1], true))
        }
        ListIntrinsic::Drop => {
            flat_charge(fuel, 1).and_then(|()| list_take_drop(heap, args[0], args[1], false))
        }
        ListIntrinsic::Slice => {
            flat_charge(fuel, 1).and_then(|()| list_slice(heap, args[0], args[1], args[2]))
        }
        ListIntrinsic::TakeRight => {
            flat_charge(fuel, 1).and_then(|()| list_take_drop_right(heap, args[0], args[1], true))
        }
        ListIntrinsic::DropRight => {
            flat_charge(fuel, 1).and_then(|()| list_take_drop_right(heap, args[0], args[1], false))
        }
        ListIntrinsic::Repeat => {
            flat_charge(fuel, 1).and_then(|()| list_repeat(heap, args[0], args[1], false, fuel))
        }
        ListIntrinsic::NonEmptyReplicate => list_repeat(heap, args[0], args[1], true, fuel),
        ListIntrinsic::Set => {
            flat_charge(fuel, 1).and_then(|()| list_set(heap, args[0], args[1], args[2], fuel))
        }
        ListIntrinsic::Reverse => {
            flat_charge(fuel, 1).and_then(|()| list_reverse(heap, args[0], fuel))
        }
        ListIntrinsic::Concat => {
            flat_charge(fuel, 1).and_then(|()| list_concat(heap, args[0], fuel))
        }
        ListIntrinsic::Zip => {
            flat_charge(fuel, 1).and_then(|()| list_zip(heap, args[0], args[1], fuel))
        }
        ListIntrinsic::Unzip => flat_charge(fuel, 1).and_then(|()| list_unzip(heap, args[0], fuel)),
        ListIntrinsic::SplitAt => list_split_at(heap, args[0], args[1], false),
        ListIntrinsic::NonEmptyFromList => match heap.list_view(args[0]) {
            Ok((_, _, len)) if len > 0 => heap
                .dup(args[0])
                .and_then(|copy| alloc_option_some(heap, copy)),
            Ok(_) => alloc_option_none(heap),
            Err(err) => Err(err),
        },
        ListIntrinsic::NonEmptyHead => heap.list_view(args[0]).and_then(|(b, off, len)| {
            if len == 0 {
                return Err(Error::NoMatch);
            }
            backing_slot(heap, b.word_idx, off).and_then(|slot| heap.dup(slot))
        }),
        ListIntrinsic::NonEmptyLast => heap.list_view(args[0]).and_then(|(b, off, len)| {
            if len == 0 {
                return Err(Error::NoMatch);
            }
            backing_slot(heap, b.word_idx, off + len - 1).and_then(|slot| heap.dup(slot))
        }),
        ListIntrinsic::NonEmptyTail => heap.list_view(args[0]).and_then(|(b, off, len)| {
            if len == 0 {
                return alloc_list(heap, &[]);
            }
            make_slice(heap, b.word_idx, off + 1, len - 1)
        }),
        ListIntrinsic::NonEmptyInit => heap.list_view(args[0]).and_then(|(b, off, len)| {
            if len == 0 {
                return alloc_list(heap, &[]);
            }
            make_slice(heap, b.word_idx, off, len - 1)
        }),
        _ => return None,
    };
    let _ = (TAG_LIST, TAG_NONE, TAG_SOME);
    Some(res)
}
