//! Native `FlatHeap` O(1) amortized ring-buffer queue dispatch and producer/lifecycle ops.

use std::mem;

use flick_core::ir::memory::QueueIntrinsic;
use flick_vm_core::flat::cold::{FlatQueueState, FlatQueueStatus};
use flick_vm_core::flat::{FlatHeap, FlatVal, TAG_NONE, TAG_SOME};
use flick_vm_core::{Error, QueueStrategy};

use super::flat_hamt_hash::{alloc_list, alloc_tuple, flat_charge, slice_vals};
use super::flat_list::make_slice;
use super::flat_queue_take;

pub(super) fn eval_queue_flat(
    heap: &mut FlatHeap,
    op: QueueIntrinsic,
    args: &[FlatVal],
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    flat_charge(fuel, 1)?;
    match op {
        QueueIntrinsic::New => queue_new(heap, args[0], args[1], args[2]),
        QueueIntrinsic::OfferFast => offer_fast(heap, args[0], args[1]),
        QueueIntrinsic::OfferPark => offer_park(heap, args[0], args[1], args[2]),
        QueueIntrinsic::OfferAllFast => offer_all_fast(heap, args[0], args[1], fuel),
        QueueIntrinsic::TakeFast => flat_queue_take::take_fast(heap, args[0]),
        QueueIntrinsic::TakeStep => flat_queue_take::take_step(heap, args[0], fuel),
        QueueIntrinsic::PeekFast => flat_queue_take::peek_fast(heap, args[0]),
        QueueIntrinsic::PeekStep => flat_queue_take::peek_step(heap, args[0]),
        QueueIntrinsic::TakeAllStep => flat_queue_take::take_all_step(heap, args[0], fuel),
        QueueIntrinsic::TakeUpTo => flat_queue_take::take_up_to(heap, args[0], args[1], fuel),
        QueueIntrinsic::Clear => flat_queue_take::queue_clear(heap, args[0], fuel),
        QueueIntrinsic::Finish => queue_finish(heap, args[0], args[1], args[2], fuel),
        QueueIntrinsic::ParkTake => flat_queue_take::park_take(heap, args[0], args[1]),
        QueueIntrinsic::DrainTakes => flat_queue_take::drain_takes(heap, args[0], fuel),
        QueueIntrinsic::CancelOffer => cancel_offer(heap, args[0], args[1], fuel),
        QueueIntrinsic::CancelTake => cancel_take(heap, args[0], args[1], fuel),
        QueueIntrinsic::DoneDeferred => done_deferred(heap, args[0]),
        QueueIntrinsic::Size => queue_size(heap, args[0]),
        QueueIntrinsic::IsFull => queue_is_full(heap, args[0]),
    }
}

pub(super) fn build_step_result(
    heap: &mut FlatHeap,
    tag: i32,
    payload: FlatVal,
    woken: &[FlatVal],
) -> Result<FlatVal, Error> {
    let woken_list = match alloc_list(heap, woken) {
        Ok(list) => list,
        Err(err) => {
            heap.drop_val(payload)?;
            return Err(err);
        }
    };
    alloc_tuple(heap, &[FlatVal::from_int(tag), payload, woken_list])
}

const fn decode_strategy(raw: i32) -> QueueStrategy {
    match raw {
        1 => QueueStrategy::Dropping,
        2 => QueueStrategy::Sliding,
        _ => QueueStrategy::Suspend,
    }
}

fn queue_new(
    heap: &mut FlatHeap,
    cap_val: FlatVal,
    strat_val: FlatVal,
    done_d: FlatVal,
) -> Result<FlatVal, Error> {
    let cap_raw = cap_val.as_int().ok_or(Error::ExpectedInt)?;
    let strat_raw = strat_val.as_int().ok_or(Error::ExpectedInt)?;
    let cap = usize::try_from(cap_raw).ok();
    let strategy = decode_strategy(strat_raw);
    let done_owned = heap.dup(done_d)?;
    let state = FlatQueueState::new(cap, strategy, done_owned);
    heap.alloc_queue(state)
}

enum PushOutcome {
    Rejected,
    Pushed { has_takes: bool },
    Suspend,
}

fn try_push_single(heap: &mut FlatHeap, ptr: u32, item: FlatVal) -> Result<PushOutcome, Error> {
    let (is_open, can_push, strategy, cap) = {
        let q = heap.queue_state(ptr)?;
        let can_push = q.has_room() || (q.cap == Some(0) && !q.takes.is_empty());
        (q.is_open(), can_push, q.strategy, q.cap)
    };
    if !is_open {
        return Ok(PushOutcome::Rejected);
    }
    if can_push {
        heap.check_queue_growth(8)?;
        let owned = heap.dup(item)?;
        let has_takes = heap.with_queue_mut(ptr, |q| {
            q.items.push_back(owned);
            !q.takes.is_empty()
        })?;
        heap.check_byte_limit()?;
        return Ok(PushOutcome::Pushed { has_takes });
    }
    match strategy {
        QueueStrategy::Dropping => Ok(PushOutcome::Rejected),
        QueueStrategy::Sliding => {
            if cap == Some(0) {
                return Ok(PushOutcome::Rejected);
            }
            let owned = heap.dup(item)?;
            let (evicted, has_takes) = heap.with_queue_mut(ptr, |q| {
                let evicted = q.items.pop_front();
                q.items.push_back(owned);
                (evicted, !q.takes.is_empty())
            })?;
            if let Some(old) = evicted {
                heap.drop_val(old)?;
            }
            heap.check_byte_limit()?;
            Ok(PushOutcome::Pushed { has_takes })
        }
        QueueStrategy::Suspend => Ok(PushOutcome::Suspend),
    }
}

fn offer_fast(heap: &mut FlatHeap, item: FlatVal, q_val: FlatVal) -> Result<FlatVal, Error> {
    let ptr = heap.expect_queue_ptr(q_val)?;
    let code = match try_push_single(heap, ptr, item)? {
        PushOutcome::Rejected => 0,
        PushOutcome::Pushed { has_takes: false } => 1,
        PushOutcome::Pushed { has_takes: true } => 2,
        PushOutcome::Suspend => 3,
    };
    Ok(FlatVal::from_int(code))
}

fn offer_park(
    heap: &mut FlatHeap,
    item: FlatVal,
    deferred: FlatVal,
    q_val: FlatVal,
) -> Result<FlatVal, Error> {
    let ptr = heap.expect_queue_ptr(q_val)?;
    match try_push_single(heap, ptr, item)? {
        PushOutcome::Rejected => return Ok(FlatVal::from_int(-1)),
        PushOutcome::Pushed { has_takes: false } => return Ok(FlatVal::from_int(-2)),
        PushOutcome::Pushed { has_takes: true } => return Ok(FlatVal::from_int(-3)),
        PushOutcome::Suspend => {}
    }
    heap.check_queue_growth(24)?;
    let owned_item = heap.dup(item)?;
    let owned_def = match heap.dup(deferred) {
        Ok(v) => v,
        Err(err) => {
            heap.drop_val(owned_item)?;
            return Err(err);
        }
    };
    let wid = heap.with_queue_mut(ptr, |q| q.push_offer(owned_item, owned_def))?;
    heap.check_byte_limit()?;
    Ok(FlatVal::from_int(wid))
}

#[expect(clippy::too_many_lines, reason = "strategy-dispatched batch offer")]
fn offer_all_fast(
    heap: &mut FlatHeap,
    xs: FlatVal,
    q_val: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let ptr = heap.expect_queue_ptr(q_val)?;
    let (backing, offset, len) = heap.list_view(xs)?;
    let (is_open, cap, strategy, cur_len, has_takes) = {
        let q = heap.queue_state(ptr)?;
        (
            q.is_open(),
            q.cap,
            q.strategy,
            q.items.len(),
            !q.takes.is_empty(),
        )
    };
    if !is_open {
        let rest = heap.dup(xs)?;
        return alloc_tuple(heap, &[FlatVal::from_int(0), rest]);
    }
    if len == 0 {
        let empty = alloc_list(heap, &[])?;
        return alloc_tuple(heap, &[FlatVal::from_int(0), empty]);
    }
    match (cap, strategy) {
        (None, _) => {
            flat_charge(fuel, len)?;
            let extra = len.saturating_mul(8);
            heap.check_queue_growth(extra)?;
            let vals = slice_vals(heap, xs)?;
            let mut owned = Vec::with_capacity(vals.len());
            for v in vals {
                match heap.dup(v) {
                    Ok(dv) => owned.push(dv),
                    Err(err) => {
                        heap.drop_values(owned)?;
                        return Err(err);
                    }
                }
            }
            heap.with_queue_mut(ptr, |q| q.items.extend(owned))?;
            heap.check_byte_limit()?;
            let empty = alloc_list(heap, &[])?;
            alloc_tuple(heap, &[FlatVal::from_int(i32::from(has_takes)), empty])
        }
        (Some(0), QueueStrategy::Dropping | QueueStrategy::Sliding) => {
            let rest = heap.dup(xs)?;
            alloc_tuple(heap, &[FlatVal::from_int(0), rest])
        }
        (Some(0), QueueStrategy::Suspend) => {
            let rest = heap.dup(xs)?;
            alloc_tuple(heap, &[FlatVal::from_int(2), rest])
        }
        (Some(cap_n), QueueStrategy::Sliding) => {
            let push_from = len.saturating_sub(cap_n);
            let push_cnt = len - push_from;
            flat_charge(fuel, push_cnt)?;
            let evict_cnt = cur_len.saturating_add(push_cnt).saturating_sub(cap_n);
            let all_vals = slice_vals(heap, xs)?;
            let mut owned = Vec::with_capacity(push_cnt);
            for &v in &all_vals[push_from..push_from + push_cnt] {
                match heap.dup(v) {
                    Ok(dv) => owned.push(dv),
                    Err(err) => {
                        heap.drop_values(owned)?;
                        return Err(err);
                    }
                }
            }
            let evicted = heap.with_queue_mut(ptr, |q| {
                let take_n = evict_cnt.min(q.items.len());
                let evicted: Vec<FlatVal> = q.items.drain(..take_n).collect();
                q.items.extend(owned);
                evicted
            })?;
            heap.drop_values(evicted)?;
            heap.check_byte_limit()?;
            let empty = alloc_list(heap, &[])?;
            alloc_tuple(heap, &[FlatVal::from_int(i32::from(has_takes)), empty])
        }
        (Some(cap_n), QueueStrategy::Dropping | QueueStrategy::Suspend) => {
            let free = cap_n.saturating_sub(cur_len);
            let push_cnt = len.min(free);
            if push_cnt > 0 {
                flat_charge(fuel, push_cnt)?;
                heap.check_queue_growth(push_cnt.saturating_mul(8))?;
                let all_vals = slice_vals(heap, xs)?;
                let mut owned = Vec::with_capacity(push_cnt);
                for &v in &all_vals[..push_cnt] {
                    match heap.dup(v) {
                        Ok(dv) => owned.push(dv),
                        Err(err) => {
                            heap.drop_values(owned)?;
                            return Err(err);
                        }
                    }
                }
                heap.with_queue_mut(ptr, |q| q.items.extend(owned))?;
                heap.check_byte_limit()?;
            }
            let rem_cnt = len - push_cnt;
            let rest = if rem_cnt == 0 {
                alloc_list(heap, &[])?
            } else if push_cnt == 0 {
                heap.dup(xs)?
            } else {
                make_slice(heap, backing.word_idx, offset + push_cnt, rem_cnt)?
            };
            let wake_takes = push_cnt > 0 && has_takes;
            let mode = match (strategy, rem_cnt > 0, wake_takes) {
                (QueueStrategy::Suspend, true, false) => 2,
                (QueueStrategy::Suspend, true, true) => 3,
                (_, _, true) => 1,
                (_, _, false) => 0,
            };
            alloc_tuple(heap, &[FlatVal::from_int(mode), rest])
        }
    }
}

fn decode_option_flat(heap: &FlatHeap, value: FlatVal) -> Result<Option<FlatVal>, Error> {
    if heap.match_tagged_fast(value, TAG_NONE, 0).is_some() {
        return Ok(None);
    }
    if let Some(p) = heap.match_tagged_fast(value, TAG_SOME, 1) {
        return Ok(Some(heap.slot(p, 0)));
    }
    if let Ok((tag, _, _)) = heap.tagged_info(value) {
        if tag == TAG_NONE {
            return Ok(None);
        }
        if tag == TAG_SOME {
            return heap.check_ptr(value).map(|_| Some(value));
        }
    }
    if heap.nominal_tag_id_of(value) == Some(TAG_NONE) {
        return Ok(None);
    }
    Err(Error::PatternKind("Option"))
}

fn queue_finish(
    heap: &mut FlatHeap,
    clear_val: FlatVal,
    opt_cause: FlatVal,
    q_val: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let Some(clear_items) = clear_val.as_bool() else {
        return Err(Error::ExpectedBoolean);
    };
    let ptr = heap.expect_queue_ptr(q_val)?;
    let (is_open, work, done_rep) = {
        let q = heap.queue_state(ptr)?;
        let clear_work = if clear_items { q.items.len() } else { 0 };
        (
            q.is_open(),
            q.offers
                .len()
                .saturating_add(q.takes.len())
                .saturating_add(clear_work),
            q.done_d,
        )
    };
    if !is_open {
        let empty1 = alloc_list(heap, &[])?;
        let empty2 = match alloc_list(heap, &[]) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_val(empty1)?;
                return Err(err);
            }
        };
        return alloc_tuple(
            heap,
            &[FlatVal::from_bool(false), empty1, empty2, FlatVal::UNIT],
        );
    }
    let cause_rep = match decode_option_flat(heap, opt_cause) {
        Ok(Some(v)) if v == opt_cause => Some(heap.project(opt_cause, 0)?),
        Ok(other) => other.map(|v| heap.dup(v)).transpose()?,
        Err(err) => return Err(err),
    };
    if let Err(err) = flat_charge(fuel, work) {
        if let Some(c) = cause_rep {
            let _ = heap.drop_val(c);
        }
        return Err(err);
    }
    let new_status = match cause_rep {
        Some(c) => FlatQueueStatus::Failed(c),
        None => FlatQueueStatus::Ended,
    };
    let done_d = match heap.dup(done_rep) {
        Ok(v) => v,
        Err(err) => {
            if let FlatQueueStatus::Failed(c) = new_status {
                heap.drop_val(c)?;
            }
            return Err(err);
        }
    };
    let (to_drop, offer_ds, take_ds) = heap.with_queue_mut(ptr, |q| {
        let mut to_drop = if clear_items {
            q.items.drain(..).collect()
        } else {
            Vec::new()
        };
        let drained_offers: Vec<_> = q.offers.drain(..).collect();
        let mut offer_ds = Vec::with_capacity(drained_offers.len());
        for waiter in drained_offers {
            to_drop.push(waiter.item);
            offer_ds.push(waiter.deferred);
        }
        let take_ds: Vec<FlatVal> = q.takes.drain(..).map(|w| w.deferred).collect();
        if let FlatQueueStatus::Failed(old) = mem::replace(&mut q.status, new_status) {
            to_drop.push(old);
        }
        (to_drop, offer_ds, take_ds)
    })?;
    heap.drop_values(to_drop)?;
    let offers_list = match alloc_list(heap, &offer_ds) {
        Ok(v) => v,
        Err(err) => {
            heap.drop_values(take_ds)?;
            heap.drop_val(done_d)?;
            return Err(err);
        }
    };
    let takes_list = match alloc_list(heap, &take_ds) {
        Ok(v) => v,
        Err(err) => {
            heap.drop_values(vec![offers_list, done_d])?;
            return Err(err);
        }
    };
    alloc_tuple(
        heap,
        &[FlatVal::from_bool(true), offers_list, takes_list, done_d],
    )
}

fn cancel_offer(
    heap: &mut FlatHeap,
    wid_val: FlatVal,
    q_val: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let wid = wid_val.as_int().ok_or(Error::ExpectedInt)?;
    let ptr = heap.expect_queue_ptr(q_val)?;
    let offer_cnt = heap.queue_state(ptr)?.offers.len();
    flat_charge(fuel, offer_cnt)?;
    if let Some(waiter) = heap.with_queue_mut(ptr, |q| q.cancel_offer(wid))? {
        heap.drop_values(vec![waiter.item, waiter.deferred])?;
    }
    Ok(FlatVal::UNIT)
}

fn cancel_take(
    heap: &mut FlatHeap,
    wid_val: FlatVal,
    q_val: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let wid = wid_val.as_int().ok_or(Error::ExpectedInt)?;
    let ptr = heap.expect_queue_ptr(q_val)?;
    let take_cnt = heap.queue_state(ptr)?.takes.len();
    flat_charge(fuel, take_cnt)?;
    if let Some(deferred) = heap.with_queue_mut(ptr, |q| q.cancel_take(wid))? {
        heap.drop_val(deferred)?;
    }
    Ok(FlatVal::UNIT)
}

fn done_deferred(heap: &mut FlatHeap, q_val: FlatVal) -> Result<FlatVal, Error> {
    let ptr = heap.expect_queue_ptr(q_val)?;
    let rep = heap.queue_state(ptr)?.done_d;
    heap.dup(rep)
}

fn queue_size(heap: &FlatHeap, q_val: FlatVal) -> Result<FlatVal, Error> {
    let ptr = heap.expect_queue_ptr(q_val)?;
    let len = heap.queue_state(ptr)?.items.len();
    Ok(FlatVal::from_int(i32::try_from(len).unwrap_or(i32::MAX)))
}

fn queue_is_full(heap: &FlatHeap, q_val: FlatVal) -> Result<FlatVal, Error> {
    let ptr = heap.expect_queue_ptr(q_val)?;
    Ok(FlatVal::from_bool(heap.queue_state(ptr)?.is_full()))
}
