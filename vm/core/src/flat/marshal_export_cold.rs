//! Queue, CLI spec, Exit, and leaf data import/export helpers for marshaling.

use std::collections::VecDeque;

use crate::cli_data::{CliParam, CliSpec};
use crate::heap::{
    Data, Error, ExitData, Heap, QueueOfferWaiter, QueueState, QueueStatus, QueueTakeWaiter,
};

use super::cold::{
    FlatCliParam, FlatCliSpec, FlatExitData, FlatQueueOfferWaiter, FlatQueueState, FlatQueueStatus,
    FlatQueueTakeWaiter,
};
use super::heap::FlatHeap;
use super::marshal::{MarshalInState, MarshalOutState, export_value, import_value};

pub(crate) fn import_exit(
    cold: &Heap,
    flat: &mut FlatHeap,
    ex: &ExitData,
    state: &mut MarshalInState,
) -> Result<FlatExitData, Error> {
    Ok(match ex {
        ExitData::Success(v) => {
            FlatExitData::Success(import_value(cold, flat, &v.representation(), state)?)
        }
        ExitData::Failure(v) => {
            FlatExitData::Failure(import_value(cold, flat, &v.representation(), state)?)
        }
    })
}

pub(crate) fn import_queue(
    cold: &Heap,
    flat: &mut FlatHeap,
    q: &QueueState,
    state: &mut MarshalInState,
) -> Result<FlatQueueState, Error> {
    let mut items = VecDeque::with_capacity(q.items.len());
    for item in &q.items {
        items.push_back(import_value(cold, flat, &item.representation(), state)?);
    }
    let status = match &q.status {
        QueueStatus::Open => FlatQueueStatus::Open,
        QueueStatus::Ended => FlatQueueStatus::Ended,
        QueueStatus::Failed(v) => {
            FlatQueueStatus::Failed(import_value(cold, flat, &v.representation(), state)?)
        }
    };
    let mut offers = VecDeque::with_capacity(q.offers.len());
    for o in &q.offers {
        offers.push_back(FlatQueueOfferWaiter {
            oid: o.oid,
            item: import_value(cold, flat, &o.item.representation(), state)?,
            deferred: import_value(cold, flat, &o.deferred.representation(), state)?,
        });
    }
    let mut takes = VecDeque::with_capacity(q.takes.len());
    for t in &q.takes {
        takes.push_back(FlatQueueTakeWaiter {
            tid: t.tid,
            deferred: import_value(cold, flat, &t.deferred.representation(), state)?,
        });
    }
    let done_d = import_value(cold, flat, &q.done_d.representation(), state)?;
    Ok(FlatQueueState {
        cap: q.cap,
        strategy: q.strategy,
        items,
        status,
        offers,
        takes,
        done_d,
        next_wid: q.next_wid(),
    })
}

pub(crate) fn import_cli_spec(
    cold: &Heap,
    flat: &mut FlatHeap,
    spec: &CliSpec,
    state: &mut MarshalInState,
) -> Result<FlatCliSpec, Error> {
    let mut params = Vec::with_capacity(spec.params.len());
    for p in &spec.params {
        params.push(FlatCliParam {
            flag: p.flag,
            label: p.label.clone(),
            aliases: p.aliases.clone(),
            help: p.help.clone(),
            multi: p.multi,
            dictionary: import_value(cold, flat, &p.dictionary.representation(), state)?,
        });
    }
    let mut subcommands = Vec::with_capacity(spec.subcommands.len());
    for (sub, name) in &spec.subcommands {
        subcommands.push((import_cli_spec(cold, flat, sub, state)?, name.clone()));
    }
    let handler = spec
        .handler
        .as_ref()
        .map(|h| import_value(cold, flat, &h.representation(), state))
        .transpose()?;
    Ok(FlatCliSpec {
        name: spec.name.clone(),
        description: spec.description.clone(),
        params,
        subcommands,
        handler,
    })
}

pub(crate) fn export_exit(
    flat: &FlatHeap,
    cold: &mut Heap,
    ex: FlatExitData,
    state: &mut MarshalOutState,
) -> Result<ExitData, Error> {
    Ok(match ex {
        FlatExitData::Success(v) => ExitData::Success(export_value(flat, cold, v, state)?),
        FlatExitData::Failure(v) => ExitData::Failure(export_value(flat, cold, v, state)?),
    })
}

pub(crate) fn export_queue(
    flat: &FlatHeap,
    cold: &mut Heap,
    q: &FlatQueueState,
    state: &mut MarshalOutState,
) -> Result<QueueState, Error> {
    let mut items = VecDeque::with_capacity(q.items.len());
    for &item in &q.items {
        items.push_back(export_value(flat, cold, item, state)?);
    }
    let done_d = export_value(flat, cold, q.done_d, state)?;
    let mut qs = QueueState::new(q.cap, q.strategy, done_d);
    qs.items = items;
    qs.status = match q.status {
        FlatQueueStatus::Open => QueueStatus::Open,
        FlatQueueStatus::Ended => QueueStatus::Ended,
        FlatQueueStatus::Failed(v) => QueueStatus::Failed(export_value(flat, cold, v, state)?),
    };
    for o in &q.offers {
        qs.offers.push_back(QueueOfferWaiter {
            oid: o.oid,
            item: export_value(flat, cold, o.item, state)?,
            deferred: export_value(flat, cold, o.deferred, state)?,
        });
    }
    for t in &q.takes {
        qs.takes.push_back(QueueTakeWaiter {
            tid: t.tid,
            deferred: export_value(flat, cold, t.deferred, state)?,
        });
    }
    Ok(qs)
}

pub(crate) fn export_cli_spec(
    flat: &FlatHeap,
    cold: &mut Heap,
    spec: &FlatCliSpec,
    state: &mut MarshalOutState,
) -> Result<CliSpec, Error> {
    let mut params = Vec::with_capacity(spec.params.len());
    for p in &spec.params {
        params.push(CliParam {
            flag: p.flag,
            label: p.label.clone(),
            aliases: p.aliases.clone(),
            help: p.help.clone(),
            multi: p.multi,
            dictionary: export_value(flat, cold, p.dictionary, state)?,
        });
    }
    let mut subcommands = Vec::with_capacity(spec.subcommands.len());
    for (sub, name) in &spec.subcommands {
        subcommands.push((export_cli_spec(flat, cold, sub, state)?, name.clone()));
    }
    let handler = spec
        .handler
        .map(|h| export_value(flat, cold, h, state))
        .transpose()?;
    Ok(CliSpec {
        name: spec.name.clone(),
        description: spec.description.clone(),
        params,
        subcommands,
        handler,
    })
}

pub(crate) fn clone_leaf_data(data: &Data) -> Result<Data, Error> {
    Ok(match data {
        Data::Duration(d) => Data::Duration(d.clone()),
        Data::JsonNull => Data::JsonNull,
        Data::BigDecimal { value, scale } => Data::BigDecimal {
            value: value.clone(),
            scale: *scale,
        },
        Data::RegExp {
            pattern,
            flags,
            global,
            compiled,
        } => Data::RegExp {
            pattern: pattern.clone(),
            flags: flags.clone(),
            global: *global,
            compiled: compiled.clone(),
        },
        Data::Label(s) => Data::Label(s.clone()),
        Data::DateTime(d) => Data::DateTime(d.clone()),
        Data::TimeZone(t) => Data::TimeZone(t.clone()),
        Data::Cron(c) => Data::Cron(c.clone()),
        Data::Continuation { execution, id } => Data::Continuation {
            execution: *execution,
            id: *id,
        },
        Data::FiberHandle { execution, id } => Data::FiberHandle {
            execution: *execution,
            id: *id,
        },
        Data::Deferred { execution, id } => Data::Deferred {
            execution: *execution,
            id: *id,
        },
        Data::MemoMap { execution, id } => Data::MemoMap {
            execution: *execution,
            id: *id,
        },
        Data::FiberGroup { execution, id } => Data::FiberGroup {
            execution: *execution,
            id: *id,
        },
        Data::MaskRestore {
            execution,
            outer_mask,
        } => Data::MaskRestore {
            execution: *execution,
            outer_mask: *outer_mask,
        },
        Data::CachedRunTask { execution, id } => Data::CachedRunTask {
            execution: *execution,
            id: *id,
        },
        Data::CachedInvalidateTask { execution, id } => Data::CachedInvalidateTask {
            execution: *execution,
            id: *id,
        },
        Data::ForeignHandle { execution, host_id } => Data::ForeignHandle {
            execution: *execution,
            host_id: *host_id,
        },
        Data::ForeignCycle { execution, host_id } => Data::ForeignCycle {
            execution: *execution,
            host_id: *host_id,
        },
        Data::NativeHandle(h) => Data::NativeHandle(h.clone()),
        Data::CliMulti(m) => Data::CliMulti(*m),
        _ => return Err(Error::ExpectedObject),
    })
}
