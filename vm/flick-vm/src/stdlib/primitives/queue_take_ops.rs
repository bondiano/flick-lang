//! Consumer and waiter-parking primitive implementations for `Data::Queue`.

use super::list_ops::expect_int;
use super::queue_ops::{
    build_step_result, check_growth, construct_pair, expect_queue_id, queue_mut, queue_ref,
};
use super::{Error, Fuel, Heap, ObjectId, Value, charge};
use crate::reference::{QueueStatus, value_inline_bytes};

fn empty_status_step(heap: &mut Heap, id: ObjectId) -> Result<Value, Error> {
    let cause_rep = match &queue_ref(heap, id)?.status {
        QueueStatus::Open => return build_step_result(heap, 3, Value::Unit, Vec::new()),
        QueueStatus::Ended => return build_step_result(heap, 1, Value::Unit, Vec::new()),
        QueueStatus::Failed(cause) => cause.representation(),
    };
    let cause = heap.dup(&cause_rep)?;
    build_step_result(heap, 2, cause, Vec::new())
}

pub(super) fn take_fast(heap: &mut Heap, q_val: &Value) -> Result<Value, Error> {
    let id = expect_queue_id(heap, q_val)?;
    let popped = {
        let q = queue_mut(heap, id)?;
        if !q.items.is_empty() && q.offers.is_empty() {
            q.pop_item()
        } else {
            None
        }
    };
    if let Some(item) = popped {
        heap.refresh_object_bytes(id)?;
        heap.construct("Prelude.Option.Some", vec![item])
    } else {
        heap.construct("Prelude.Option.None", Vec::new())
    }
}

pub(super) fn take_step(heap: &mut Heap, q_val: &Value, fuel: Fuel<'_>) -> Result<Value, Error> {
    let id = expect_queue_id(heap, q_val)?;
    let (has_items, rendezvous_offer, wake_work) = {
        let q = queue_ref(heap, id)?;
        let wake_work = usize::from(!q.items.is_empty() && !q.offers.is_empty());
        (
            !q.items.is_empty(),
            q.cap == Some(0) && !q.offers.is_empty(),
            wake_work,
        )
    };
    if has_items {
        charge(fuel, wake_work)?;
        let (item, woken) = {
            let q = queue_mut(heap, id)?;
            let item = q.pop_item().expect("non-empty items");
            let woken = q.drain_offers_into_items();
            (item, woken)
        };
        heap.refresh_object_bytes(id)?;
        let some_item = match heap.construct("Prelude.Option.Some", vec![item]) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_values(woken)?;
                return Err(err);
            }
        };
        return build_step_result(heap, 0, some_item, woken);
    }
    if rendezvous_offer {
        let waiter = queue_mut(heap, id)?
            .pop_offer()
            .expect("non-empty rendezvous offers");
        heap.refresh_object_bytes(id)?;
        let some_item = match heap.construct("Prelude.Option.Some", vec![waiter.item]) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_value(waiter.deferred)?;
                return Err(err);
            }
        };
        return build_step_result(heap, 0, some_item, vec![waiter.deferred]);
    }
    empty_status_step(heap, id)
}

pub(super) fn peek_fast(heap: &mut Heap, q_val: &Value) -> Result<Value, Error> {
    let id = expect_queue_id(heap, q_val)?;
    let front_rep = queue_ref(heap, id)?
        .items
        .front()
        .map(Value::representation);
    if let Some(rep) = front_rep {
        let duped = heap.dup(&rep)?;
        heap.construct("Prelude.Option.Some", vec![duped])
    } else {
        heap.construct("Prelude.Option.None", Vec::new())
    }
}

pub(super) fn peek_step(heap: &mut Heap, q_val: &Value) -> Result<Value, Error> {
    let id = expect_queue_id(heap, q_val)?;
    let front_rep = {
        let q = queue_ref(heap, id)?;
        q.items.front().map(Value::representation).or_else(|| {
            if q.cap == Some(0) {
                q.offers.front().map(|w| w.item.representation())
            } else {
                None
            }
        })
    };
    if let Some(rep) = front_rep {
        let duped = heap.dup(&rep)?;
        let some = heap.construct("Prelude.Option.Some", vec![duped])?;
        return construct_pair(heap, Value::Int(0), some);
    }
    let cause_rep = match &queue_ref(heap, id)?.status {
        QueueStatus::Open => return construct_pair(heap, Value::Int(3), Value::Unit),
        QueueStatus::Ended => return construct_pair(heap, Value::Int(1), Value::Unit),
        QueueStatus::Failed(cause) => cause.representation(),
    };
    let cause = heap.dup(&cause_rep)?;
    construct_pair(heap, Value::Int(2), cause)
}

pub(super) fn take_all_step(
    heap: &mut Heap,
    q_val: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let id = expect_queue_id(heap, q_val)?;
    let (item_cnt, rendezvous_offer, wake_work) = {
        let q = queue_ref(heap, id)?;
        let wake_work = q.offers.len().min(q.cap.unwrap_or(usize::MAX));
        (
            q.items.len(),
            q.cap == Some(0) && !q.offers.is_empty(),
            wake_work,
        )
    };
    if item_cnt > 0 {
        charge(fuel, item_cnt.saturating_add(wake_work))?;
        let (first, tail, woken) = {
            let q = queue_mut(heap, id)?;
            let first = q.pop_item().expect("non-empty items");
            let tail = q.drain_items_all();
            let woken = q.drain_offers_into_items();
            (first, tail, woken)
        };
        heap.refresh_object_bytes(id)?;
        let tail_list = match heap.construct("$list", tail) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_value(first)?;
                heap.drop_values(woken)?;
                return Err(err);
            }
        };
        let pair = match construct_pair(heap, first, tail_list) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_values(woken)?;
                return Err(err);
            }
        };
        return build_step_result(heap, 0, pair, woken);
    }
    if rendezvous_offer {
        let waiter = queue_mut(heap, id)?
            .pop_offer()
            .expect("non-empty rendezvous offers");
        heap.refresh_object_bytes(id)?;
        let empty = match heap.construct("$list", Vec::new()) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_values(vec![waiter.item, waiter.deferred])?;
                return Err(err);
            }
        };
        let pair = match construct_pair(heap, waiter.item, empty) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_value(waiter.deferred)?;
                return Err(err);
            }
        };
        return build_step_result(heap, 0, pair, vec![waiter.deferred]);
    }
    empty_status_step(heap, id)
}

pub(super) fn take_up_to(
    heap: &mut Heap,
    max_val: &Value,
    q_val: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let max_n = usize::try_from(expect_int(max_val)?).unwrap_or(0);
    let id = expect_queue_id(heap, q_val)?;
    if max_n == 0 {
        let empty = heap.construct("$list", Vec::new())?;
        return build_step_result(heap, 0, empty, Vec::new());
    }
    let (take_cnt, rendezvous_offer, wake_work) = {
        let q = queue_ref(heap, id)?;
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
        charge(fuel, take_cnt.saturating_add(wake_work))?;
        let (chunk, woken) = {
            let q = queue_mut(heap, id)?;
            let chunk = q.drain_items_n(take_cnt);
            let woken = q.drain_offers_into_items();
            (chunk, woken)
        };
        heap.refresh_object_bytes(id)?;
        let chunk_list = match heap.construct("$list", chunk) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_values(woken)?;
                return Err(err);
            }
        };
        return build_step_result(heap, 0, chunk_list, woken);
    }
    if rendezvous_offer {
        let waiter = queue_mut(heap, id)?
            .pop_offer()
            .expect("non-empty rendezvous offers");
        heap.refresh_object_bytes(id)?;
        let chunk_list = match heap.construct("$list", vec![waiter.item]) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_value(waiter.deferred)?;
                return Err(err);
            }
        };
        return build_step_result(heap, 0, chunk_list, vec![waiter.deferred]);
    }
    empty_status_step(heap, id)
}

pub(super) fn queue_clear(heap: &mut Heap, q_val: &Value, fuel: Fuel<'_>) -> Result<Value, Error> {
    let id = expect_queue_id(heap, q_val)?;
    let (item_cnt, rendezvous_offer, wake_work) = {
        let q = queue_ref(heap, id)?;
        let wake_work = q.offers.len().min(q.cap.unwrap_or(usize::MAX));
        (
            q.items.len(),
            q.cap == Some(0) && !q.offers.is_empty(),
            wake_work,
        )
    };
    if item_cnt > 0 {
        charge(fuel, item_cnt.saturating_add(wake_work))?;
        let (drained, woken) = {
            let q = queue_mut(heap, id)?;
            let drained = q.drain_items_all();
            let woken = q.drain_offers_into_items();
            (drained, woken)
        };
        heap.refresh_object_bytes(id)?;
        let list = match heap.construct("$list", drained) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_values(woken)?;
                return Err(err);
            }
        };
        return build_step_result(heap, 0, list, woken);
    }
    if rendezvous_offer {
        let waiter = queue_mut(heap, id)?
            .pop_offer()
            .expect("non-empty rendezvous offers");
        heap.refresh_object_bytes(id)?;
        let list = match heap.construct("$list", vec![waiter.item]) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_value(waiter.deferred)?;
                return Err(err);
            }
        };
        return build_step_result(heap, 0, list, vec![waiter.deferred]);
    }
    let cause_rep = match &queue_ref(heap, id)?.status {
        QueueStatus::Failed(cause) => Some(cause.representation()),
        QueueStatus::Open | QueueStatus::Ended => None,
    };
    if let Some(rep) = cause_rep {
        let cause = heap.dup(&rep)?;
        build_step_result(heap, 2, cause, Vec::new())
    } else {
        let empty = heap.construct("$list", Vec::new())?;
        build_step_result(heap, 0, empty, Vec::new())
    }
}

pub(super) fn park_take(heap: &mut Heap, deferred: &Value, q_val: &Value) -> Result<Value, Error> {
    let id = expect_queue_id(heap, q_val)?;
    let retry_now = {
        let q = queue_ref(heap, id)?;
        !q.is_open() || !q.items.is_empty() || (q.cap == Some(0) && !q.offers.is_empty())
    };
    if retry_now {
        return Ok(Value::Int(-1));
    }
    check_growth(heap, value_inline_bytes(deferred).saturating_add(8))?;
    let owned_def = heap.dup(deferred)?;
    let wid = queue_mut(heap, id)?.push_take(owned_def);
    heap.refresh_object_bytes(id)?;
    heap.check_byte_limit()?;
    Ok(Value::Int(wid))
}

pub(super) fn drain_takes(heap: &mut Heap, q_val: &Value, fuel: Fuel<'_>) -> Result<Value, Error> {
    let id = expect_queue_id(heap, q_val)?;
    let take_cnt = queue_ref(heap, id)?.takes.len();
    charge(fuel, take_cnt)?;
    let takes = queue_mut(heap, id)?.drain_takes();
    heap.refresh_object_bytes(id)?;
    heap.construct("$list", takes)
}
