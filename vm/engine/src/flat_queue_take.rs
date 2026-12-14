//! Consumer and waiter-parking primitive implementations for `FlatHeap` queues.

use flick_vm_core::Error;
use flick_vm_core::flat::cold::FlatQueueStatus;
use flick_vm_core::flat::{FlatHeap, FlatVal};

use super::flat_hamt_hash::{
    alloc_list, alloc_option_none, alloc_option_some, alloc_tuple, flat_charge,
};
use super::flat_queue::build_step_result;

fn empty_status_step(heap: &mut FlatHeap, ptr: u32) -> Result<FlatVal, Error> {
    let cause_rep = match &heap.queue_state(ptr)?.status {
        FlatQueueStatus::Open => return build_step_result(heap, 3, FlatVal::UNIT, &[]),
        FlatQueueStatus::Ended => return build_step_result(heap, 1, FlatVal::UNIT, &[]),
        FlatQueueStatus::Failed(cause) => *cause,
    };
    let cause = heap.dup(cause_rep)?;
    build_step_result(heap, 2, cause, &[])
}

pub(super) fn take_fast(heap: &mut FlatHeap, q_val: FlatVal) -> Result<FlatVal, Error> {
    let ptr = heap.expect_queue_ptr(q_val)?;
    let popped = heap.with_queue_mut(ptr, |q| {
        if !q.items.is_empty() && q.offers.is_empty() {
            q.items.pop_front()
        } else {
            None
        }
    })?;
    if let Some(item) = popped {
        alloc_option_some(heap, item)
    } else {
        alloc_option_none(heap)
    }
}

pub(super) fn take_step(
    heap: &mut FlatHeap,
    q_val: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let ptr = heap.expect_queue_ptr(q_val)?;
    let (has_items, rendezvous_offer, wake_work) = {
        let q = heap.queue_state(ptr)?;
        let wake_work = usize::from(!q.items.is_empty() && !q.offers.is_empty());
        (
            !q.items.is_empty(),
            q.cap == Some(0) && !q.offers.is_empty(),
            wake_work,
        )
    };
    if has_items {
        flat_charge(fuel, wake_work)?;
        let (item, woken) = heap.with_queue_mut(ptr, |q| {
            let item = q.items.pop_front().expect("non-empty items");
            let woken = q.drain_offers_into_items();
            (item, woken)
        })?;
        let some_item = match alloc_option_some(heap, item) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_values(woken)?;
                return Err(err);
            }
        };
        return build_step_result(heap, 0, some_item, &woken);
    }
    if rendezvous_offer {
        let waiter = heap
            .with_queue_mut(ptr, |q| q.offers.pop_front())?
            .expect("non-empty rendezvous offers");
        let some_item = match alloc_option_some(heap, waiter.item) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_val(waiter.deferred)?;
                return Err(err);
            }
        };
        return build_step_result(heap, 0, some_item, &[waiter.deferred]);
    }
    empty_status_step(heap, ptr)
}

pub(super) fn peek_fast(heap: &mut FlatHeap, q_val: FlatVal) -> Result<FlatVal, Error> {
    let ptr = heap.expect_queue_ptr(q_val)?;
    let front_rep = heap.queue_state(ptr)?.items.front().copied();
    if let Some(rep) = front_rep {
        let duped = heap.dup(rep)?;
        alloc_option_some(heap, duped)
    } else {
        alloc_option_none(heap)
    }
}

pub(super) fn peek_step(heap: &mut FlatHeap, q_val: FlatVal) -> Result<FlatVal, Error> {
    let ptr = heap.expect_queue_ptr(q_val)?;
    let front_rep = {
        let q = heap.queue_state(ptr)?;
        q.items.front().copied().or_else(|| {
            if q.cap == Some(0) {
                q.offers.front().map(|w| w.item)
            } else {
                None
            }
        })
    };
    if let Some(rep) = front_rep {
        let duped = heap.dup(rep)?;
        let some = alloc_option_some(heap, duped)?;
        return alloc_tuple(heap, &[FlatVal::from_int(0), some]);
    }
    let cause_rep = match &heap.queue_state(ptr)?.status {
        FlatQueueStatus::Open => {
            return alloc_tuple(heap, &[FlatVal::from_int(3), FlatVal::UNIT]);
        }
        FlatQueueStatus::Ended => {
            return alloc_tuple(heap, &[FlatVal::from_int(1), FlatVal::UNIT]);
        }
        FlatQueueStatus::Failed(cause) => *cause,
    };
    let cause = heap.dup(cause_rep)?;
    alloc_tuple(heap, &[FlatVal::from_int(2), cause])
}

pub(super) fn take_all_step(
    heap: &mut FlatHeap,
    q_val: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let ptr = heap.expect_queue_ptr(q_val)?;
    let (item_cnt, rendezvous_offer, wake_work) = {
        let q = heap.queue_state(ptr)?;
        let wake_work = q.offers.len().min(q.cap.unwrap_or(usize::MAX));
        (
            q.items.len(),
            q.cap == Some(0) && !q.offers.is_empty(),
            wake_work,
        )
    };
    if item_cnt > 0 {
        flat_charge(fuel, item_cnt.saturating_add(wake_work))?;
        let (first, tail, woken) = heap.with_queue_mut(ptr, |q| {
            let first = q.items.pop_front().expect("non-empty items");
            let tail: Vec<FlatVal> = q.items.drain(..).collect();
            let woken = q.drain_offers_into_items();
            (first, tail, woken)
        })?;
        let tail_list = match alloc_list(heap, &tail) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_val(first)?;
                heap.drop_values(woken)?;
                return Err(err);
            }
        };
        let pair = match alloc_tuple(heap, &[first, tail_list]) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_values(woken)?;
                return Err(err);
            }
        };
        return build_step_result(heap, 0, pair, &woken);
    }
    if rendezvous_offer {
        let waiter = heap
            .with_queue_mut(ptr, |q| q.offers.pop_front())?
            .expect("non-empty rendezvous offers");
        let empty = match alloc_list(heap, &[]) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_values(vec![waiter.item, waiter.deferred])?;
                return Err(err);
            }
        };
        let pair = match alloc_tuple(heap, &[waiter.item, empty]) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_val(waiter.deferred)?;
                return Err(err);
            }
        };
        return build_step_result(heap, 0, pair, &[waiter.deferred]);
    }
    empty_status_step(heap, ptr)
}

pub(super) fn take_up_to(
    heap: &mut FlatHeap,
    max_val: FlatVal,
    q_val: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let max_n = usize::try_from(max_val.as_int().ok_or(Error::ExpectedInt)?).unwrap_or(0);
    let ptr = heap.expect_queue_ptr(q_val)?;
    if max_n == 0 {
        let empty = alloc_list(heap, &[])?;
        return build_step_result(heap, 0, empty, &[]);
    }
    let (take_cnt, rendezvous_offer, wake_work) = {
        let q = heap.queue_state(ptr)?;
        let take_cnt = q.items.len().min(max_n);
        let wake_work = if take_cnt > 0 {
            q.offers.len().min(take_cnt)
        } else {
            0
        };
        (
            take_cnt,
            q.items.is_empty() && q.cap == Some(0) && !q.offers.is_empty(),
            wake_work,
        )
    };
    if take_cnt > 0 {
        flat_charge(fuel, take_cnt.saturating_add(wake_work))?;
        let (chunk, woken) = heap.with_queue_mut(ptr, |q| {
            let n = take_cnt.min(q.items.len());
            let chunk: Vec<FlatVal> = q.items.drain(..n).collect();
            let woken = q.drain_offers_into_items();
            (chunk, woken)
        })?;
        let chunk_list = match alloc_list(heap, &chunk) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_values(woken)?;
                return Err(err);
            }
        };
        return build_step_result(heap, 0, chunk_list, &woken);
    }
    if rendezvous_offer {
        let waiter = heap
            .with_queue_mut(ptr, |q| q.offers.pop_front())?
            .expect("non-empty rendezvous offers");
        let chunk_list = match alloc_list(heap, &[waiter.item]) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_val(waiter.deferred)?;
                return Err(err);
            }
        };
        return build_step_result(heap, 0, chunk_list, &[waiter.deferred]);
    }
    empty_status_step(heap, ptr)
}

pub(super) fn queue_clear(
    heap: &mut FlatHeap,
    q_val: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let ptr = heap.expect_queue_ptr(q_val)?;
    let (item_cnt, rendezvous_offer, wake_work) = {
        let q = heap.queue_state(ptr)?;
        let wake_work = q.offers.len().min(q.cap.unwrap_or(usize::MAX));
        (
            q.items.len(),
            q.cap == Some(0) && !q.offers.is_empty(),
            wake_work,
        )
    };
    if item_cnt > 0 {
        flat_charge(fuel, item_cnt.saturating_add(wake_work))?;
        let (drained, woken) = heap.with_queue_mut(ptr, |q| {
            let drained: Vec<FlatVal> = q.items.drain(..).collect();
            let woken = q.drain_offers_into_items();
            (drained, woken)
        })?;
        let list = match alloc_list(heap, &drained) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_values(woken)?;
                return Err(err);
            }
        };
        return build_step_result(heap, 0, list, &woken);
    }
    if rendezvous_offer {
        let waiter = heap
            .with_queue_mut(ptr, |q| q.offers.pop_front())?
            .expect("non-empty rendezvous offers");
        let list = match alloc_list(heap, &[waiter.item]) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_val(waiter.deferred)?;
                return Err(err);
            }
        };
        return build_step_result(heap, 0, list, &[waiter.deferred]);
    }
    let cause_rep = match &heap.queue_state(ptr)?.status {
        FlatQueueStatus::Failed(cause) => Some(*cause),
        FlatQueueStatus::Open | FlatQueueStatus::Ended => None,
    };
    if let Some(rep) = cause_rep {
        let cause = heap.dup(rep)?;
        build_step_result(heap, 2, cause, &[])
    } else {
        let empty = alloc_list(heap, &[])?;
        build_step_result(heap, 0, empty, &[])
    }
}

pub(super) fn park_take(
    heap: &mut FlatHeap,
    deferred: FlatVal,
    q_val: FlatVal,
) -> Result<FlatVal, Error> {
    let ptr = heap.expect_queue_ptr(q_val)?;
    let retry_now = {
        let q = heap.queue_state(ptr)?;
        !q.is_open() || !q.items.is_empty() || (q.cap == Some(0) && !q.offers.is_empty())
    };
    if retry_now {
        return Ok(FlatVal::from_int(-1));
    }
    heap.check_queue_growth(16)?;
    let owned_def = heap.dup(deferred)?;
    let wid = heap.with_queue_mut(ptr, |q| q.push_take(owned_def))?;
    heap.check_byte_limit()?;
    Ok(FlatVal::from_int(wid))
}

pub(super) fn drain_takes(
    heap: &mut FlatHeap,
    q_val: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let ptr = heap.expect_queue_ptr(q_val)?;
    let take_cnt = heap.queue_state(ptr)?.takes.len();
    flat_charge(fuel, take_cnt)?;
    let takes: Vec<FlatVal> =
        heap.with_queue_mut(ptr, |q| q.takes.drain(..).map(|w| w.deferred).collect())?;
    alloc_list(heap, &takes)
}
