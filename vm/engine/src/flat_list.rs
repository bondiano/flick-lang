//! Native `FlatHeap` fast-path execution for O(1) and linear `List` /
//! `ListRange` / `ArrayToList` intrinsics, avoiding cold-heap round-trips and
//! preserving element pointer identities (`OBJ_CELL`, `OBJ_VAR_CELL`, `Lazy`).

use flick_core::ir::memory::{Intrinsic, ListIntrinsic};
use flick_vm_core::Error;
use flick_vm_core::flat::cold::ColdObject;
use flick_vm_core::flat::layout::{
    OBJ_FLAG_COLD_PAYLOAD, OBJ_TAGGED, word0_flags, word0_kind, word0_slot_count, word1_aux_id,
};
use flick_vm_core::flat::{FlatHeap, FlatVal, ListOut, TAG_TUPLE};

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

/// The items of `list`, which this takes.
#[cfg(feature = "wasm-region-emit")]
pub(super) fn take_items(heap: &mut FlatHeap, list: FlatVal) -> Result<Vec<FlatVal>, Error> {
    let items = heap.items(list)?;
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
            Ok(Some(heap.item(backing.word_idx, offset + i)?))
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
    let (backing, offset, len) = heap.list_view(list)?;
    let Some(i) = usize::try_from(idx).ok().filter(|&i| i < len) else {
        return heap.dup(list);
    };
    if heap.is_own_list(list)? {
        let new = heap.dup(item)?;
        let mut spare = FlatVal::UNIT;
        heap.put_item(list, i, new, &mut spare)?;
        heap.drop_val(spare)?;
        return heap.dup(list);
    }
    flat_charge(fuel, len)?;
    let mut out = ListOut::new(len);
    for at in 0..len {
        let pushed = if at == i {
            (heap.dup(item)).and_then(|item| out.push(heap, item))
        } else {
            out.push_from(heap, backing.word_idx, offset + at)
        };
        if let Err(err) = pushed {
            out.release(heap);
            return Err(err);
        }
    }
    out.finish(heap)
}

fn list_reverse(heap: &mut FlatHeap, list: FlatVal, fuel: &mut u64) -> Result<FlatVal, Error> {
    let (backing, offset, len) = heap.list_view(list)?;
    flat_charge(fuel, len)?;
    let mut out = ListOut::new(len);
    for at in (offset..offset + len).rev() {
        if let Err(err) = out.push_from(heap, backing.word_idx, at) {
            out.release(heap);
            return Err(err);
        }
    }
    out.finish(heap)
}

fn list_concat(heap: &mut FlatHeap, outer: FlatVal, fuel: &mut u64) -> Result<FlatVal, Error> {
    let outer_vals = slice_vals(heap, outer)?;
    flat_charge(fuel, outer_vals.len())?;
    let mut out = ListOut::new(0);
    for inner in outer_vals {
        if let Err(err) = push_all(heap, &mut out, inner, fuel) {
            out.release(heap);
            return Err(err);
        }
    }
    out.finish(heap)
}

/// Adds the items of `list` to `out`.
fn push_all(
    heap: &mut FlatHeap,
    out: &mut ListOut,
    list: FlatVal,
    fuel: &mut u64,
) -> Result<(), Error> {
    let (backing, offset, len) = heap.list_view(list)?;
    flat_charge(fuel, len)?;
    (offset..offset + len).try_for_each(|at| out.push_from(heap, backing.word_idx, at))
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
    let (left, left_off, left_len) = heap.list_view(left)?;
    let (right, right_off, right_len) = heap.list_view(right)?;
    let n = left_len.min(right_len);
    flat_charge(fuel, n)?;
    let mut pairs = ListOut::new(n);
    for i in 0..n {
        let pushed = push_pair(
            heap,
            &mut pairs,
            (left.word_idx, left_off + i),
            (right.word_idx, right_off + i),
        );
        if let Err(err) = pushed {
            pairs.release(heap);
            return Err(err);
        }
    }
    pairs.finish(heap)
}

/// Adds the pair of two items, each named by its list and its index there.
fn push_pair(
    heap: &mut FlatHeap,
    pairs: &mut ListOut,
    left: (u32, usize),
    right: (u32, usize),
) -> Result<(), Error> {
    let a = heap.item(left.0, left.1)?;
    match heap.item(right.0, right.1) {
        Ok(b) => pairs.push_tuple(heap, &[a, b]),
        Err(err) => {
            heap.drop_val(a)?;
            Err(err)
        }
    }
}

fn list_unzip(heap: &mut FlatHeap, pairs_list: FlatVal, fuel: &mut u64) -> Result<FlatVal, Error> {
    let (pairs, offset, len) = heap.list_view(pairs_list)?;
    flat_charge(fuel, len)?;
    let mut firsts = Vec::with_capacity(len);
    let mut seconds = Vec::with_capacity(len);
    for at in offset..offset + len {
        let fields = pair_at(heap, pairs.word_idx, at).and_then(|[first, second]| {
            firsts.push(heap.dup(first)?);
            seconds.push(heap.dup(second)?);
            Ok(())
        });
        if let Err(err) = fields {
            heap.drop_values(firsts)?;
            heap.drop_values(seconds)?;
            return Err(err);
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

/// The fields of the pair at `at` in the list at `ptr`.
fn pair_at(heap: &FlatHeap, ptr: u32, at: usize) -> Result<[FlatVal; 2], Error> {
    let pair = heap.item_object(ptr, at).filter(|&(_, [w0, w1])| {
        word0_kind(w0) == OBJ_TAGGED
            && word1_aux_id(w1) == TAG_TUPLE.raw()
            && word0_slot_count(w0) == 2
            && word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD == 0
    });
    let (pair, _) = pair.ok_or(Error::PatternKind("tuple"))?;
    Ok([heap.slot(pair, 0), heap.slot(pair, 1)])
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
            heap.item(b.word_idx, off)
        }),
        ListIntrinsic::NonEmptyLast => heap.list_view(args[0]).and_then(|(b, off, len)| {
            if len == 0 {
                return Err(Error::NoMatch);
            }
            heap.item(b.word_idx, off + len - 1)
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
    Some(res)
}
