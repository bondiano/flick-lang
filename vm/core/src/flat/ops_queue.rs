//! Low-level `FlatHeap` primitives for mutable persistent O(1) `Queue` objects.

use std::collections::VecDeque;

use crate::heap::{Error, QueueStrategy};
use crate::sandbox::LimitKind;

use super::cold::{
    ColdObject, FlatQueueOfferWaiter, FlatQueueState, FlatQueueStatus, FlatQueueTakeWaiter,
};
use super::heap::FlatHeap;
use super::layout::{OBJ_COLD, word0_kind, word1_aux_id};
use super::val::FlatVal;

impl FlatQueueState {
    pub fn new(cap: Option<usize>, strategy: QueueStrategy, done_d: FlatVal) -> Self {
        Self {
            cap,
            strategy,
            items: VecDeque::new(),
            status: FlatQueueStatus::Open,
            offers: VecDeque::new(),
            takes: VecDeque::new(),
            done_d,
            next_wid: 0,
        }
    }

    const fn alloc_wid(&mut self) -> i32 {
        let id = self.next_wid;
        self.next_wid = if id == i32::MAX { 0 } else { id + 1 };
        id
    }

    #[inline]
    pub fn has_room(&self) -> bool {
        self.cap.is_none_or(|c| self.items.len() < c)
    }

    #[inline]
    pub fn is_full(&self) -> bool {
        self.cap.is_some_and(|c| self.items.len() >= c)
    }

    #[inline]
    pub const fn is_open(&self) -> bool {
        matches!(self.status, FlatQueueStatus::Open)
    }

    pub fn push_offer(&mut self, item: FlatVal, deferred: FlatVal) -> i32 {
        let oid = self.alloc_wid();
        self.offers.push_back(FlatQueueOfferWaiter {
            oid,
            item,
            deferred,
        });
        oid
    }

    pub fn cancel_offer(&mut self, wid: i32) -> Option<FlatQueueOfferWaiter> {
        let pos = self.offers.iter().position(|w| w.oid == wid)?;
        self.offers.remove(pos)
    }

    pub fn drain_offers_into_items(&mut self) -> Vec<FlatVal> {
        let mut woken = Vec::new();
        while self.has_room() {
            let Some(waiter) = self.offers.pop_front() else {
                break;
            };
            self.items.push_back(waiter.item);
            woken.push(waiter.deferred);
        }
        woken
    }

    pub fn push_take(&mut self, deferred: FlatVal) -> i32 {
        let tid = self.alloc_wid();
        self.takes.push_back(FlatQueueTakeWaiter { tid, deferred });
        tid
    }

    pub fn cancel_take(&mut self, wid: i32) -> Option<FlatVal> {
        let pos = self.takes.iter().position(|w| w.tid == wid)?;
        self.takes.remove(pos).map(|w| w.deferred)
    }
}

fn queue_byte_size(q: &FlatQueueState) -> usize {
    32 + q.items.len() * 8
        + q.offers.len() * 24
        + q.takes.len() * 16
        + usize::from(matches!(q.status, FlatQueueStatus::Failed(_))) * 8
}

impl FlatHeap {
    pub fn check_queue_growth(&mut self, extra_bytes: usize) -> Result<(), Error> {
        if self
            .byte_limit
            .is_some_and(|cap| self.live_bytes + extra_bytes > cap)
        {
            self.byte_limit_exceeded = true;
            return Err(Error::LimitExceeded(LimitKind::HeapMemory));
        }
        Ok(())
    }

    pub fn alloc_queue(&mut self, state: FlatQueueState) -> Result<FlatVal, Error> {
        let q = self.alloc_cold(OBJ_COLD, 0, ColdObject::Queue(Box::new(state)));
        if let Err(err) = self.check_byte_limit() {
            let _ = self.drop_val(q);
            return Err(err);
        }
        Ok(q)
    }

    pub fn expect_queue_ptr(&self, val: FlatVal) -> Result<u32, Error> {
        let ptr = self
            .check_ptr(val)
            .map_err(|_| Error::PatternKind("Queue"))?;
        if word0_kind(self.word0(ptr)) != OBJ_COLD {
            return Err(Error::PatternKind("Queue"));
        }
        let aux = word1_aux_id(self.word1(ptr));
        if matches!(self.cold_get(aux), Some(ColdObject::Queue(_))) {
            Ok(ptr)
        } else {
            Err(Error::PatternKind("Queue"))
        }
    }

    pub fn queue_state(&self, ptr: u32) -> Result<&FlatQueueState, Error> {
        let aux = word1_aux_id(self.word1(ptr));
        match self.cold_get(aux) {
            Some(ColdObject::Queue(q)) => Ok(q),
            _ => Err(Error::PatternKind("Queue")),
        }
    }

    pub fn with_queue_mut<R>(
        &mut self,
        ptr: u32,
        f: impl FnOnce(&mut FlatQueueState) -> R,
    ) -> Result<R, Error> {
        let aux = word1_aux_id(self.word1(ptr));
        let Some(ColdObject::Queue(q)) = self.cold_get_mut(aux) else {
            return Err(Error::PatternKind("Queue"));
        };
        let before = queue_byte_size(q);
        let out = f(q);
        let after = queue_byte_size(q);
        if after > before {
            self.add_live_bytes(after - before);
        } else if before > after {
            self.sub_live_bytes(before - after);
        }
        Ok(out)
    }
}
