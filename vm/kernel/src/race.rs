//! Shared `Race`, `Timeout`, and parent-interrupt coordinator completion
//! across Reference and Engine VMs.

use flick_vm_core::{CauseToken, Error, ObjectId, Reason, Value};
use flick_vm_stdlib::{FuelCounter, primitives};

use crate::async_types::{
    CoordKind, CoordState, FiberOutcome, LayerBuildTarget, ParkReason, TimeoutKind, TimerAction,
};
use crate::coords::{CoordHost, alloc_coord_id};

pub fn start_race_tasks<H: CoordHost>(
    host: &mut H,
    tasks: Vec<Value>,
    success_only: bool,
    binding: H::Binding,
) -> Result<(), Error> {
    if tasks.is_empty() {
        let cause = {
            let (heap, fuel) = host.c_heap_and_fuel_mut();
            heap.cause(&[], fuel)?
        };
        host.c_set_failure_elected(cause);
        return Ok(());
    }
    match host.c_check_active_interrupt() {
        Ok(true) => {
            host.c_heap_mut().drop_values(tasks)?;
            return Ok(());
        }
        Ok(false) => {}
        Err(err) => {
            host.c_heap_mut().drop_values(tasks)?;
            return Err(err);
        }
    }
    let coord_id = alloc_coord_id(host);
    let parent = host.c_active_fiber();
    let owner = host.c_current_owner();
    let ev = host.c_current_evidence();
    let pending = tasks.len();
    let mut children = Vec::with_capacity(pending);
    for (idx, t) in tasks.into_iter().enumerate() {
        let services = host.c_snapshot_active_services()?;
        let refs = host.c_snapshot_fiber_refs()?;
        let cid = host.c_spawn_raw_fiber(owner, ev, t, services, refs, 0)?;
        if let Some(rec) = host.c_fiber_table_mut().get_mut(&cid) {
            rec.coord_parent = Some((coord_id, idx));
        }
        children.push(cid);
    }
    host.c_coords_mut().insert(
        coord_id,
        CoordState {
            parent_fiber: parent,
            target: LayerBuildTarget::Local(binding),
            kind: CoordKind::Race {
                success_only,
                children,
                pending,
                winner: None,
                failures: None,
                stopping: false,
            },
        },
    );
    host.c_park_current(ParkReason::Coord { coord_id })
}

pub fn exec_timeout<H: CoordHost>(
    host: &mut H,
    kind: TimeoutKind,
    from_duration: bool,
    dur_or_ms: Value,
    task: Value,
    binding: H::Binding,
) -> Result<(), Error> {
    let delay_ns = if from_duration {
        primitives::duration_sleep_nanos(host.c_heap(), &dur_or_ms)?
    } else {
        let ms = match dur_or_ms {
            Value::Float(f) => f,
            Value::Int(i) => f64::from(i),
            _ => {
                host.c_heap_mut().drop_values(vec![dur_or_ms, task])?;
                if let TimeoutKind::OrElse(fb) = kind {
                    host.c_heap_mut().drop_value(fb)?;
                }
                return Err(Error::ExpectedFloat);
            }
        };
        if !ms.is_finite() && ms > 0.0 {
            None
        } else if ms <= 0.0 {
            Some(0)
        } else {
            #[expect(
                clippy::cast_possible_truncation,
                clippy::cast_sign_loss,
                clippy::cast_precision_loss,
                reason = "clamped positive millis to u64 ns"
            )]
            let ns = (ms * 1_000_000.0).round().min((u64::MAX / 2) as f64) as u64;
            Some(ns.max(1))
        }
    };
    host.c_heap_mut().drop_value(dur_or_ms)?;
    match host.c_check_active_interrupt() {
        Ok(true) => {
            host.c_heap_mut().drop_value(task)?;
            if let TimeoutKind::OrElse(fb) = kind {
                host.c_heap_mut().drop_value(fb)?;
            }
            return Ok(());
        }
        Ok(false) => {}
        Err(err) => {
            host.c_heap_mut().drop_value(task)?;
            if let TimeoutKind::OrElse(fb) = kind {
                host.c_heap_mut().drop_value(fb)?;
            }
            return Err(err);
        }
    }
    let coord_id = alloc_coord_id(host);
    let parent = host.c_active_fiber();
    let owner = host.c_current_owner();
    let ev = host.c_current_evidence();
    let services = host.c_snapshot_active_services()?;
    let refs = host.c_snapshot_fiber_refs()?;
    let child = host.c_spawn_raw_fiber(owner, ev, task, services, refs, 0)?;
    if let Some(rec) = host.c_fiber_table_mut().get_mut(&child) {
        rec.coord_parent = Some((coord_id, 0));
    }
    let timer_id = match delay_ns {
        Some(ns) => host.c_register_timer(ns, TimerAction::FireTimeout { coord_id }),
        None => usize::MAX,
    };
    host.c_coords_mut().insert(
        coord_id,
        CoordState {
            parent_fiber: parent,
            target: LayerBuildTarget::Local(binding),
            kind: CoordKind::Timeout {
                child,
                timer_id,
                kind,
                timed_out: false,
                interrupted_by: None,
            },
        },
    );
    host.c_park_current(ParkReason::Coord { coord_id })
}

/// Advances a `Race` coordinator when one child finishes.
pub fn on_coord_race_done<H: CoordHost>(
    host: &mut H,
    coord_id: usize,
    mut coord: CoordState<H::Binding>,
    child_id: usize,
) -> Result<(), Error> {
    let done = match step_coord_race_mut(host, &mut coord, child_id) {
        Ok(done) => done,
        Err(err) => {
            host.c_coords_mut().insert(coord_id, coord);
            return Err(err);
        }
    };
    if !done {
        host.c_coords_mut().insert(coord_id, coord);
        return Ok(());
    }
    let LayerBuildTarget::Local(binding) = coord.target else {
        unreachable!("race target is local");
    };
    let CoordKind::Race {
        winner, failures, ..
    } = coord.kind
    else {
        unreachable!()
    };
    finish_coord_race(host, coord.parent_fiber, binding, winner, failures)
}

fn step_coord_race_mut<H: CoordHost>(
    host: &mut H,
    coord: &mut CoordState<H::Binding>,
    child_id: usize,
) -> Result<bool, Error> {
    let parent = coord.parent_fiber;
    let CoordKind::Race {
        success_only,
        children,
        pending,
        winner,
        failures,
        stopping,
    } = &mut coord.kind
    else {
        unreachable!()
    };
    *pending = pending.saturating_sub(1);
    let outcome_kind = match &host.c_fiber_table()[&child_id].outcome {
        FiberOutcome::Success(v) => Ok(Some(v.representation())),
        FiberOutcome::Failure(c) => Err(c.object_id()),
        FiberOutcome::Running => Ok(None),
    };
    let child_is_ok = matches!(outcome_kind, Ok(Some(_)));
    if !*stopping && (child_is_ok || !*success_only) {
        *stopping = true;
        *winner = Some(match outcome_kind {
            Ok(Some(rep)) => FiberOutcome::Success(host.c_heap_mut().dup(&rep)?),
            Err(cid) => FiberOutcome::Failure(host.c_heap_mut().dup_cause_id(cid)?),
            Ok(None) => FiberOutcome::Running,
        });
        for &other in children.iter() {
            if other != child_id {
                host.c_request_interrupt(other, parent as u64)?;
            }
        }
    } else if !*stopping && let Err(cid) = outcome_kind {
        let dup = host.c_heap_mut().dup_cause_id(cid)?;
        *failures = Some(match failures.take() {
            None => dup,
            Some(prev) => {
                let cat = {
                    let (heap, fuel) = host.c_heap_and_fuel_mut();
                    primitives::concat_causes(heap, &prev, &dup, &mut FuelCounter(fuel))
                };
                host.c_heap_mut().drop_cause(prev)?;
                host.c_heap_mut().drop_cause(dup)?;
                cat?
            }
        });
    }
    Ok(*pending == 0)
}

fn finish_coord_race<H: CoordHost>(
    host: &mut H,
    parent: usize,
    binding: H::Binding,
    winner: Option<FiberOutcome>,
    failures: Option<CauseToken>,
) -> Result<(), Error> {
    if let Some(w) = winner {
        if let Some(f) = failures {
            host.c_heap_mut().drop_cause(f)?;
        }
        match w {
            FiberOutcome::Success(v) => host.c_wake_fiber_with_value(parent, binding, v),
            FiberOutcome::Failure(c) => host.c_wake_fiber_with_failure(parent, c),
            FiberOutcome::Running => host.c_wake_fiber_with_value(parent, binding, Value::Unit),
        }
    } else {
        let cause = if let Some(f) = failures {
            let elected = {
                let (heap, fuel) = host.c_heap_and_fuel_mut();
                heap.elect_failure(&f, fuel)
            };
            match elected {
                Ok(Some(e)) => {
                    host.c_heap_mut().drop_cause(f)?;
                    e
                }
                Ok(None) => f,
                Err(err) => {
                    host.c_heap_mut().drop_cause(f)?;
                    return Err(err);
                }
            }
        } else {
            let (heap, fuel) = host.c_heap_and_fuel_mut();
            heap.cause(&[], fuel)?
        };
        host.c_wake_fiber_with_failure(parent, cause)
    }
}

/// Marks a timeout coordinator timed out and interrupts its child fiber.
pub fn on_timeout_timer<H: CoordHost>(host: &mut H, coord_id: usize) -> Result<(), Error> {
    let Some(coord) = host.c_coords_mut().get_mut(&coord_id) else {
        return Ok(());
    };
    let parent = coord.parent_fiber;
    let CoordKind::Timeout {
        child,
        ref mut timed_out,
        ..
    } = coord.kind
    else {
        return Ok(());
    };
    *timed_out = true;
    host.c_request_interrupt(child, parent as u64)
}

#[expect(clippy::too_many_arguments, reason = "timeout completion dispatch")]
pub fn finish_coord_timeout<H: CoordHost>(
    host: &mut H,
    parent: usize,
    binding: H::Binding,
    child: usize,
    timer_id: usize,
    kind: TimeoutKind,
    timed_out: bool,
    interrupted_by: Option<u64>,
) -> Result<(), Error> {
    host.c_cancel_timer(timer_id);
    if let Some(by) = interrupted_by {
        if let TimeoutKind::OrElse(fb) = kind {
            host.c_heap_mut().drop_value(fb)?;
        }
        let cause = host.c_interrupt_cause(by)?;
        return host.c_wake_fiber_with_failure(parent, cause);
    }
    if timed_out {
        match kind {
            TimeoutKind::Option => {
                let none = host.c_heap_mut().construct("Prelude.Option.None", vec![])?;
                host.c_wake_fiber_with_value(parent, binding, none)
            }
            TimeoutKind::ThrowError => {
                let err = host
                    .c_heap_mut()
                    .construct("Std.Base.TimeoutError.TimeoutError", vec![])?;
                let cause = {
                    let (heap, fuel) = host.c_heap_and_fuel_mut();
                    heap.cause(&[Reason::Fail(&err)], fuel)
                };
                host.c_heap_mut().drop_value(err)?;
                host.c_wake_fiber_with_failure(parent, cause?)
            }
            TimeoutKind::OrElse(fallback) => host.c_wake_fiber_run_task(parent, binding, fallback),
        }
    } else {
        enum ChildOut {
            Ok(Value),
            Fail(ObjectId),
            Running,
        }
        let is_option = matches!(kind, TimeoutKind::Option);
        if let TimeoutKind::OrElse(fb) = kind {
            host.c_heap_mut().drop_value(fb)?;
        }
        let out = match &host.c_fiber_table()[&child].outcome {
            FiberOutcome::Success(v) => ChildOut::Ok(v.representation()),
            FiberOutcome::Failure(c) => ChildOut::Fail(c.object_id()),
            FiberOutcome::Running => ChildOut::Running,
        };
        match out {
            ChildOut::Ok(rep) => {
                let dup = host.c_heap_mut().dup(&rep)?;
                let res = if is_option {
                    host.c_heap_mut()
                        .construct("Prelude.Option.Some", vec![dup])?
                } else {
                    dup
                };
                host.c_wake_fiber_with_value(parent, binding, res)
            }
            ChildOut::Fail(cid) => {
                let dup = host.c_heap_mut().dup_cause_id(cid)?;
                host.c_wake_fiber_with_failure(parent, dup)
            }
            ChildOut::Running => Ok(()),
        }
    }
}

enum InterruptCoordAction {
    All {
        dropped: Vec<Value>,
        to_stop: Vec<usize>,
        needs_cause: bool,
    },
    Race {
        to_stop: Vec<usize>,
        needs_winner: bool,
    },
    Timeout {
        child: usize,
        timer_id: usize,
    },
    None,
}

fn plan_interrupt_coord_parent<B>(coord: &mut CoordState<B>, by: u64) -> InterruptCoordAction {
    match &mut coord.kind {
        CoordKind::All {
            queued,
            children,
            first_failure,
            stopping,
            ..
        } => {
            *stopping = true;
            InterruptCoordAction::All {
                dropped: queued.drain(..).map(|(_, t)| t).collect(),
                to_stop: children.clone(),
                needs_cause: first_failure.is_none(),
            }
        }
        CoordKind::Race {
            children,
            winner,
            stopping,
            ..
        } => {
            *stopping = true;
            InterruptCoordAction::Race {
                to_stop: children.clone(),
                needs_winner: winner.is_none(),
            }
        }
        CoordKind::Timeout {
            child,
            timer_id,
            interrupted_by,
            ..
        } => {
            interrupted_by.get_or_insert(by);
            InterruptCoordAction::Timeout {
                child: *child,
                timer_id: *timer_id,
            }
        }
        CoordKind::WaitAll { .. } | CoordKind::OwnerHookWait { .. } => InterruptCoordAction::None,
    }
}

/// Propagates parent interruption into active coordinator children.
pub fn interrupt_coord_parent<H: CoordHost>(
    host: &mut H,
    coord_id: usize,
    parent: usize,
    by: u64,
) -> Result<(), Error> {
    let Some(action) = host
        .c_coords_mut()
        .get_mut(&coord_id)
        .map(|c| plan_interrupt_coord_parent(c, by))
    else {
        return Ok(());
    };
    match action {
        InterruptCoordAction::All {
            dropped,
            to_stop,
            needs_cause,
        } => {
            host.c_heap_mut().drop_values(dropped)?;
            if needs_cause {
                let cause = host.c_interrupt_cause(by)?;
                if let Some(c) = host.c_coords_mut().get_mut(&coord_id)
                    && let CoordKind::All { first_failure, .. } = &mut c.kind
                {
                    *first_failure = Some(cause);
                } else {
                    host.c_heap_mut().drop_cause(cause)?;
                }
            }
            for child in to_stop {
                host.c_request_interrupt(child, parent as u64)?;
            }
        }
        InterruptCoordAction::Race {
            to_stop,
            needs_winner,
        } => {
            if needs_winner {
                let cause = host.c_interrupt_cause(by)?;
                if let Some(c) = host.c_coords_mut().get_mut(&coord_id)
                    && let CoordKind::Race { winner, .. } = &mut c.kind
                {
                    *winner = Some(FiberOutcome::Failure(cause));
                } else {
                    host.c_heap_mut().drop_cause(cause)?;
                }
            }
            for child in to_stop {
                host.c_request_interrupt(child, parent as u64)?;
            }
        }
        InterruptCoordAction::Timeout { child, timer_id } => {
            host.c_cancel_timer(timer_id);
            host.c_request_interrupt(child, parent as u64)?;
        }
        InterruptCoordAction::None => {}
    }
    Ok(())
}
