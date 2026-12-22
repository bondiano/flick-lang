//! Tier-neutral O(1) amortized ring-buffer queue primitive dispatch and producer/lifecycle ops.

use flick_core::ir::memory::QueueIntrinsic;

use super::list_ops::{dup_reps, expect_int, make_slice};
use super::queue_take_ops;
use super::{Data, Error, Fuel, Heap, ObjectId, Value, charge};
use flick_vm_core::{LimitKind, QueueState, QueueStatus, QueueStrategy, value_inline_bytes};

pub(super) fn run(
    heap: &mut Heap,
    op: QueueIntrinsic,
    args: &[Value],
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    charge(fuel, 1)?;
    match op {
        QueueIntrinsic::New => queue_new(heap, &args[0], &args[1], &args[2]),
        QueueIntrinsic::OfferFast => offer_fast(heap, &args[0], &args[1]),
        QueueIntrinsic::OfferPark => offer_park(heap, &args[0], &args[1], &args[2]),
        QueueIntrinsic::OfferAllFast => offer_all_fast(heap, &args[0], &args[1], fuel),
        QueueIntrinsic::TakeFast => queue_take_ops::take_fast(heap, &args[0]),
        QueueIntrinsic::TakeStep => queue_take_ops::take_step(heap, &args[0], fuel),
        QueueIntrinsic::PeekFast => queue_take_ops::peek_fast(heap, &args[0]),
        QueueIntrinsic::PeekStep => queue_take_ops::peek_step(heap, &args[0]),
        QueueIntrinsic::TakeAllStep => queue_take_ops::take_all_step(heap, &args[0], fuel),
        QueueIntrinsic::TakeUpTo => queue_take_ops::take_up_to(heap, &args[0], &args[1], fuel),
        QueueIntrinsic::Clear => queue_take_ops::queue_clear(heap, &args[0], fuel),
        QueueIntrinsic::Finish => queue_finish(heap, &args[0], &args[1], &args[2], fuel),
        QueueIntrinsic::ParkTake => queue_take_ops::park_take(heap, &args[0], &args[1]),
        QueueIntrinsic::DrainTakes => queue_take_ops::drain_takes(heap, &args[0], fuel),
        QueueIntrinsic::CancelOffer => cancel_offer(heap, &args[0], &args[1], fuel),
        QueueIntrinsic::CancelTake => cancel_take(heap, &args[0], &args[1], fuel),
        QueueIntrinsic::DoneDeferred => done_deferred(heap, &args[0]),
        QueueIntrinsic::Size => queue_size(heap, &args[0]),
        QueueIntrinsic::IsFull => queue_is_full(heap, &args[0]),
    }
}

pub(super) fn expect_queue_id(heap: &Heap, value: &Value) -> Result<ObjectId, Error> {
    let Value::Object(token) = value else {
        return Err(Error::PatternKind("Queue"));
    };
    if !matches!(heap.object(token.id())?.data, Data::Queue(_)) {
        return Err(Error::PatternKind("Queue"));
    }
    Ok(token.id())
}

pub(super) fn queue_ref(heap: &Heap, id: ObjectId) -> Result<&QueueState, Error> {
    let Data::Queue(queue) = &heap.object(id)?.data else {
        return Err(Error::PatternKind("Queue"));
    };
    Ok(queue)
}

pub(super) fn queue_mut(heap: &mut Heap, id: ObjectId) -> Result<&mut QueueState, Error> {
    let Data::Queue(queue) = &mut heap.object_mut(id)?.data else {
        return Err(Error::PatternKind("Queue"));
    };
    Ok(queue)
}

pub(super) fn check_growth(heap: &mut Heap, extra_bytes: usize) -> Result<(), Error> {
    if heap.would_exceed_byte_limit(extra_bytes) {
        heap.mark_byte_limit_exceeded();
        return Err(Error::LimitExceeded(LimitKind::HeapMemory));
    }
    Ok(())
}

pub(super) fn construct_pair(heap: &mut Heap, first: Value, second: Value) -> Result<Value, Error> {
    heap.construct("$tuple", vec![first, second])
}

pub(super) fn construct_triple(
    heap: &mut Heap,
    first: Value,
    second: Value,
    third: Value,
) -> Result<Value, Error> {
    heap.construct("$tuple", vec![first, second, third])
}

pub(super) fn build_step_result(
    heap: &mut Heap,
    tag: i32,
    payload: Value,
    woken: Vec<Value>,
) -> Result<Value, Error> {
    let woken_list = match heap.construct("$list", woken) {
        Ok(list) => list,
        Err(err) => {
            heap.drop_value(payload)?;
            return Err(err);
        }
    };
    construct_triple(heap, Value::Int(tag), payload, woken_list)
}

const fn decode_strategy(raw: i32) -> QueueStrategy {
    match raw {
        1 => QueueStrategy::Dropping,
        2 => QueueStrategy::Sliding,
        _ => QueueStrategy::Suspend,
    }
}

fn queue_new(
    heap: &mut Heap,
    cap_val: &Value,
    strat_val: &Value,
    done_d: &Value,
) -> Result<Value, Error> {
    let cap_raw = expect_int(cap_val)?;
    let strat_raw = expect_int(strat_val)?;
    let cap = usize::try_from(cap_raw).ok();
    let strategy = decode_strategy(strat_raw);
    let done_owned = heap.dup(done_d)?;
    let state = QueueState::new(cap, strategy, done_owned);
    heap.try_allocate(Data::Queue(Box::new(state)))
}

enum PushOutcome {
    Rejected,
    Pushed { has_takes: bool },
    Suspend,
}

fn try_push_single(heap: &mut Heap, id: ObjectId, item: &Value) -> Result<PushOutcome, Error> {
    let (is_open, can_push, strategy, cap) = {
        let q = queue_ref(heap, id)?;
        let can_push = q.has_room() || (q.cap == Some(0) && !q.takes.is_empty());
        (q.is_open(), can_push, q.strategy, q.cap)
    };
    if !is_open {
        return Ok(PushOutcome::Rejected);
    }
    if can_push {
        check_growth(heap, value_inline_bytes(item))?;
        let owned = heap.dup(item)?;
        let has_takes = {
            let q = queue_mut(heap, id)?;
            q.push_item(owned);
            !q.takes.is_empty()
        };
        heap.refresh_object_bytes(id)?;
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
            let (evicted, has_takes) = {
                let q = queue_mut(heap, id)?;
                let evicted = q.pop_item();
                q.push_item(owned);
                (evicted, !q.takes.is_empty())
            };
            heap.refresh_object_bytes(id)?;
            if let Some(old) = evicted {
                heap.drop_value(old)?;
            }
            heap.check_byte_limit()?;
            Ok(PushOutcome::Pushed { has_takes })
        }
        QueueStrategy::Suspend => Ok(PushOutcome::Suspend),
    }
}

fn offer_fast(heap: &mut Heap, item: &Value, q_val: &Value) -> Result<Value, Error> {
    let id = expect_queue_id(heap, q_val)?;
    let code = match try_push_single(heap, id, item)? {
        PushOutcome::Rejected => 0,
        PushOutcome::Pushed { has_takes: false } => 1,
        PushOutcome::Pushed { has_takes: true } => 2,
        PushOutcome::Suspend => 3,
    };
    Ok(Value::Int(code))
}

fn offer_park(
    heap: &mut Heap,
    item: &Value,
    deferred: &Value,
    q_val: &Value,
) -> Result<Value, Error> {
    let id = expect_queue_id(heap, q_val)?;
    match try_push_single(heap, id, item)? {
        PushOutcome::Rejected => return Ok(Value::Int(-1)),
        PushOutcome::Pushed { has_takes: false } => return Ok(Value::Int(-2)),
        PushOutcome::Pushed { has_takes: true } => return Ok(Value::Int(-3)),
        PushOutcome::Suspend => {}
    }
    let extra = value_inline_bytes(item)
        .saturating_add(value_inline_bytes(deferred))
        .saturating_add(8);
    check_growth(heap, extra)?;
    let owned_item = heap.dup(item)?;
    let owned_def = match heap.dup(deferred) {
        Ok(v) => v,
        Err(err) => {
            heap.drop_value(owned_item)?;
            return Err(err);
        }
    };
    let wid = queue_mut(heap, id)?.push_offer(owned_item, owned_def);
    heap.refresh_object_bytes(id)?;
    heap.check_byte_limit()?;
    Ok(Value::Int(wid))
}

fn list_slice_reps(
    heap: &Heap,
    backing: ObjectId,
    start: usize,
    count: usize,
) -> Result<(Vec<Value>, usize), Error> {
    let Data::Tagged { fields, .. } = &heap.object(backing)?.data else {
        return Err(Error::PatternKind("list"));
    };
    let mut reps = Vec::with_capacity(count);
    let mut bytes = 0usize;
    for value in &fields[start..start + count] {
        bytes = bytes.saturating_add(value_inline_bytes(value));
        reps.push(value.representation());
    }
    Ok((reps, bytes))
}

#[expect(clippy::too_many_lines, reason = "strategy-dispatched batch offer")]
fn offer_all_fast(
    heap: &mut Heap,
    xs: &Value,
    q_val: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let id = expect_queue_id(heap, q_val)?;
    let (backing, offset, len) = heap.list_view(xs)?;
    let (is_open, cap, strategy, cur_len, has_takes) = {
        let q = queue_ref(heap, id)?;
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
        return construct_pair(heap, Value::Int(0), rest);
    }
    if len == 0 {
        let empty = heap.construct("$list", Vec::new())?;
        return construct_pair(heap, Value::Int(0), empty);
    }
    match (cap, strategy) {
        (None, _) => {
            charge(fuel, len)?;
            let (reps, extra) = list_slice_reps(heap, backing, offset, len)?;
            check_growth(heap, extra)?;
            let owned = dup_reps(heap, &reps)?;
            {
                let q = queue_mut(heap, id)?;
                for value in owned {
                    q.push_item(value);
                }
            }
            heap.refresh_object_bytes(id)?;
            heap.check_byte_limit()?;
            let empty = heap.construct("$list", Vec::new())?;
            construct_pair(heap, Value::Int(i32::from(has_takes)), empty)
        }
        (Some(0), QueueStrategy::Dropping | QueueStrategy::Sliding) => {
            let rest = heap.dup(xs)?;
            construct_pair(heap, Value::Int(0), rest)
        }
        (Some(0), QueueStrategy::Suspend) => {
            let rest = heap.dup(xs)?;
            construct_pair(heap, Value::Int(2), rest)
        }
        (Some(cap_n), QueueStrategy::Sliding) => {
            let push_from = len.saturating_sub(cap_n);
            let push_cnt = len - push_from;
            charge(fuel, push_cnt)?;
            let evict_cnt = cur_len.saturating_add(push_cnt).saturating_sub(cap_n);
            let (reps, _) = list_slice_reps(heap, backing, offset + push_from, push_cnt)?;
            let owned = dup_reps(heap, &reps)?;
            let evicted = {
                let q = queue_mut(heap, id)?;
                let evicted = q.drain_items_n(evict_cnt);
                for value in owned {
                    q.push_item(value);
                }
                evicted
            };
            heap.refresh_object_bytes(id)?;
            heap.drop_values(evicted)?;
            heap.check_byte_limit()?;
            let empty = heap.construct("$list", Vec::new())?;
            construct_pair(heap, Value::Int(i32::from(has_takes)), empty)
        }
        (Some(cap_n), QueueStrategy::Dropping | QueueStrategy::Suspend) => {
            let free = cap_n.saturating_sub(cur_len);
            let push_cnt = len.min(free);
            if push_cnt > 0 {
                charge(fuel, push_cnt)?;
                let (reps, extra) = list_slice_reps(heap, backing, offset, push_cnt)?;
                check_growth(heap, extra)?;
                let owned = dup_reps(heap, &reps)?;
                {
                    let q = queue_mut(heap, id)?;
                    for value in owned {
                        q.push_item(value);
                    }
                }
                heap.refresh_object_bytes(id)?;
                heap.check_byte_limit()?;
            }
            let rem_cnt = len - push_cnt;
            let rest = if rem_cnt == 0 {
                heap.construct("$list", Vec::new())?
            } else if push_cnt == 0 {
                heap.dup(xs)?
            } else {
                make_slice(heap, backing, offset + push_cnt, rem_cnt)?
            };
            let wake_takes = push_cnt > 0 && has_takes;
            let mode = match (strategy, rem_cnt > 0, wake_takes) {
                (QueueStrategy::Suspend, true, false) => 2,
                (QueueStrategy::Suspend, true, true) => 3,
                (_, _, true) => 1,
                (_, _, false) => 0,
            };
            construct_pair(heap, Value::Int(mode), rest)
        }
    }
}

fn decode_option_rep(heap: &Heap, value: &Value) -> Result<Option<Value>, Error> {
    match value {
        Value::Object(tok) => match &heap.object(tok.id())?.data {
            Data::Tagged { tag, .. } if tag == "Prelude.Option.None" => Ok(None),
            Data::Tagged { tag, fields, .. }
                if tag == "Prelude.Option.Some" && !fields.is_empty() =>
            {
                Ok(Some(fields[0].representation()))
            }
            _ => Err(Error::PatternKind("Option")),
        },
        Value::Aggregate { tag, .. } if tag == "Prelude.Option.None" => Ok(None),
        Value::Aggregate { tag, fields, .. }
            if tag == "Prelude.Option.Some" && !fields.is_empty() =>
        {
            Ok(Some(fields[0].representation()))
        }
        _ => Err(Error::PatternKind("Option")),
    }
}

fn queue_finish(
    heap: &mut Heap,
    clear_val: &Value,
    opt_cause: &Value,
    q_val: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let Value::Bool(clear_items) = *clear_val else {
        return Err(Error::ExpectedBoolean);
    };
    let id = expect_queue_id(heap, q_val)?;
    let (is_open, work, done_rep) = {
        let q = queue_ref(heap, id)?;
        let clear_work = if clear_items { q.items.len() } else { 0 };
        (
            q.is_open(),
            q.offers
                .len()
                .saturating_add(q.takes.len())
                .saturating_add(clear_work),
            q.done_d.representation(),
        )
    };
    if !is_open {
        let empty1 = heap.construct("$list", Vec::new())?;
        let empty2 = match heap.construct("$list", Vec::new()) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_value(empty1)?;
                return Err(err);
            }
        };
        return heap.construct(
            "$tuple",
            vec![Value::Bool(false), empty1, empty2, Value::Unit],
        );
    }
    let cause_rep = decode_option_rep(heap, opt_cause)?;
    charge(fuel, work)?;
    let new_status = match cause_rep {
        Some(rep) => QueueStatus::Failed(heap.dup(&rep)?),
        None => QueueStatus::Ended,
    };
    let done_d = match heap.dup(&done_rep) {
        Ok(v) => v,
        Err(err) => {
            if let QueueStatus::Failed(c) = new_status {
                heap.drop_value(c)?;
            }
            return Err(err);
        }
    };
    let (to_drop, offer_ds, take_ds) = {
        let q = queue_mut(heap, id)?;
        let mut to_drop = if clear_items {
            q.drain_items_all()
        } else {
            Vec::new()
        };
        let drained_offers = q.drain_offers_all();
        let mut offer_ds = Vec::with_capacity(drained_offers.len());
        for waiter in drained_offers {
            to_drop.push(waiter.item);
            offer_ds.push(waiter.deferred);
        }
        let take_ds = q.drain_takes();
        if let Some(old) = q.set_status(new_status) {
            to_drop.push(old);
        }
        (to_drop, offer_ds, take_ds)
    };
    heap.refresh_object_bytes(id)?;
    heap.drop_values(to_drop)?;
    let offers_list = match heap.construct("$list", offer_ds) {
        Ok(v) => v,
        Err(err) => {
            heap.drop_values(take_ds)?;
            heap.drop_value(done_d)?;
            return Err(err);
        }
    };
    let takes_list = match heap.construct("$list", take_ds) {
        Ok(v) => v,
        Err(err) => {
            heap.drop_values(vec![offers_list, done_d])?;
            return Err(err);
        }
    };
    heap.construct(
        "$tuple",
        vec![Value::Bool(true), offers_list, takes_list, done_d],
    )
}

fn cancel_offer(
    heap: &mut Heap,
    wid_val: &Value,
    q_val: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let wid = expect_int(wid_val)?;
    let id = expect_queue_id(heap, q_val)?;
    let offer_cnt = queue_ref(heap, id)?.offers.len();
    charge(fuel, offer_cnt)?;
    if let Some(waiter) = queue_mut(heap, id)?.cancel_offer(wid) {
        heap.refresh_object_bytes(id)?;
        heap.drop_values(vec![waiter.item, waiter.deferred])?;
        return Ok(Value::Bool(true));
    }
    Ok(Value::Bool(false))
}

fn cancel_take(
    heap: &mut Heap,
    wid_val: &Value,
    q_val: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let wid = expect_int(wid_val)?;
    let id = expect_queue_id(heap, q_val)?;
    let take_cnt = queue_ref(heap, id)?.takes.len();
    charge(fuel, take_cnt)?;
    if let Some(deferred) = queue_mut(heap, id)?.cancel_take(wid) {
        heap.refresh_object_bytes(id)?;
        heap.drop_value(deferred)?;
    }
    Ok(Value::Unit)
}

fn done_deferred(heap: &mut Heap, q_val: &Value) -> Result<Value, Error> {
    let id = expect_queue_id(heap, q_val)?;
    let rep = queue_ref(heap, id)?.done_d.representation();
    heap.dup(&rep)
}

fn queue_size(heap: &Heap, q_val: &Value) -> Result<Value, Error> {
    let id = expect_queue_id(heap, q_val)?;
    let len = queue_ref(heap, id)?.items.len();
    Ok(Value::Int(i32::try_from(len).unwrap_or(i32::MAX)))
}

fn queue_is_full(heap: &Heap, q_val: &Value) -> Result<Value, Error> {
    let id = expect_queue_id(heap, q_val)?;
    Ok(Value::Bool(queue_ref(heap, id)?.is_full()))
}
