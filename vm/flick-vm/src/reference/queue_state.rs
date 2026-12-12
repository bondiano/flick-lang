// Native O(1) amortized ring-buffer queue storage owned by `Data::Queue`.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum QueueStrategy {
    Suspend,
    Dropping,
    Sliding,
}

#[derive(Debug)]
pub(crate) enum QueueStatus {
    Open,
    Ended,
    Failed(Value),
}

#[derive(Debug)]
pub(crate) struct QueueOfferWaiter {
    pub(crate) oid: i32,
    pub(crate) item: Value,
    pub(crate) deferred: Value,
}

#[derive(Debug)]
pub(crate) struct QueueTakeWaiter {
    pub(crate) tid: i32,
    pub(crate) deferred: Value,
}

#[derive(Debug)]
pub(crate) struct QueueState {
    pub(crate) cap: Option<usize>,
    pub(crate) strategy: QueueStrategy,
    pub(crate) items: VecDeque<Value>,
    pub(crate) status: QueueStatus,
    pub(crate) offers: VecDeque<QueueOfferWaiter>,
    pub(crate) takes: VecDeque<QueueTakeWaiter>,
    pub(crate) done_d: Value,
    next_wid: i32,
    items_bytes: usize,
    offers_bytes: usize,
    takes_bytes: usize,
    status_bytes: usize,
    done_d_bytes: usize,
}

impl QueueState {
    pub(crate) fn new(cap: Option<usize>, strategy: QueueStrategy, done_d: Value) -> Self {
        let done_d_bytes = value_inline_bytes(&done_d);
        Self {
            cap,
            strategy,
            items: VecDeque::new(),
            status: QueueStatus::Open,
            offers: VecDeque::new(),
            takes: VecDeque::new(),
            done_d,
            next_wid: 0,
            items_bytes: 0,
            offers_bytes: 0,
            takes_bytes: 0,
            status_bytes: 0,
            done_d_bytes,
        }
    }

    const fn alloc_wid(&mut self) -> i32 {
        let id = self.next_wid;
        self.next_wid = if id == i32::MAX { 0 } else { id + 1 };
        id
    }

    #[inline]
    pub(crate) fn has_room(&self) -> bool {
        self.cap.is_none_or(|c| self.items.len() < c)
    }

    #[inline]
    pub(crate) fn is_full(&self) -> bool {
        self.cap.is_some_and(|c| self.items.len() >= c)
    }

    #[inline]
    pub(crate) const fn is_open(&self) -> bool {
        matches!(self.status, QueueStatus::Open)
    }

    #[inline]
    pub(crate) fn push_item(&mut self, value: Value) {
        self.items_bytes = self.items_bytes.saturating_add(value_inline_bytes(&value));
        self.items.push_back(value);
    }

    #[inline]
    pub(crate) fn pop_item(&mut self) -> Option<Value> {
        let value = self.items.pop_front()?;
        self.items_bytes = self.items_bytes.saturating_sub(value_inline_bytes(&value));
        Some(value)
    }

    pub(crate) fn drain_items_all(&mut self) -> Vec<Value> {
        self.items_bytes = 0;
        self.items.drain(..).collect()
    }

    pub(crate) fn drain_items_n(&mut self, count: usize) -> Vec<Value> {
        let take_n = count.min(self.items.len());
        let mut out = Vec::with_capacity(take_n);
        for _ in 0..take_n {
            if let Some(value) = self.pop_item() {
                out.push(value);
            }
        }
        out
    }

    pub(crate) fn push_offer(&mut self, item: Value, deferred: Value) -> i32 {
        let oid = self.alloc_wid();
        let entry_bytes = value_inline_bytes(&item)
            .saturating_add(value_inline_bytes(&deferred))
            .saturating_add(8);
        self.offers_bytes = self.offers_bytes.saturating_add(entry_bytes);
        self.offers.push_back(QueueOfferWaiter {
            oid,
            item,
            deferred,
        });
        oid
    }

    pub(crate) fn pop_offer(&mut self) -> Option<QueueOfferWaiter> {
        let waiter = self.offers.pop_front()?;
        let entry_bytes = value_inline_bytes(&waiter.item)
            .saturating_add(value_inline_bytes(&waiter.deferred))
            .saturating_add(8);
        self.offers_bytes = self.offers_bytes.saturating_sub(entry_bytes);
        Some(waiter)
    }

    pub(crate) fn cancel_offer(&mut self, wid: i32) -> Option<QueueOfferWaiter> {
        let pos = self.offers.iter().position(|w| w.oid == wid)?;
        let waiter = self.offers.remove(pos)?;
        let entry_bytes = value_inline_bytes(&waiter.item)
            .saturating_add(value_inline_bytes(&waiter.deferred))
            .saturating_add(8);
        self.offers_bytes = self.offers_bytes.saturating_sub(entry_bytes);
        Some(waiter)
    }

    pub(crate) fn drain_offers_all(&mut self) -> Vec<QueueOfferWaiter> {
        self.offers_bytes = 0;
        self.offers.drain(..).collect()
    }

    pub(crate) fn drain_offers_into_items(&mut self) -> Vec<Value> {
        let mut woken = Vec::new();
        while self.has_room() {
            let Some(waiter) = self.pop_offer() else {
                break;
            };
            self.push_item(waiter.item);
            woken.push(waiter.deferred);
        }
        woken
    }

    pub(crate) fn push_take(&mut self, deferred: Value) -> i32 {
        let tid = self.alloc_wid();
        let entry_bytes = value_inline_bytes(&deferred).saturating_add(8);
        self.takes_bytes = self.takes_bytes.saturating_add(entry_bytes);
        self.takes.push_back(QueueTakeWaiter { tid, deferred });
        tid
    }

    pub(crate) fn drain_takes(&mut self) -> Vec<Value> {
        self.takes_bytes = 0;
        self.takes.drain(..).map(|w| w.deferred).collect()
    }

    pub(crate) fn cancel_take(&mut self, wid: i32) -> Option<Value> {
        let pos = self.takes.iter().position(|w| w.tid == wid)?;
        let waiter = self.takes.remove(pos)?;
        let entry_bytes = value_inline_bytes(&waiter.deferred).saturating_add(8);
        self.takes_bytes = self.takes_bytes.saturating_sub(entry_bytes);
        Some(waiter.deferred)
    }

    pub(crate) fn set_status(&mut self, status: QueueStatus) -> Option<Value> {
        self.status_bytes = match &status {
            QueueStatus::Failed(cause) => value_inline_bytes(cause),
            QueueStatus::Open | QueueStatus::Ended => 0,
        };
        match mem::replace(&mut self.status, status) {
            QueueStatus::Failed(old) => Some(old),
            QueueStatus::Open | QueueStatus::Ended => None,
        }
    }

    #[inline]
    pub(crate) const fn byte_size(&self) -> usize {
        self.items_bytes
            .saturating_add(self.offers_bytes)
            .saturating_add(self.takes_bytes)
            .saturating_add(self.status_bytes)
            .saturating_add(self.done_d_bytes)
    }

    pub(crate) fn drain_all_values(self, out: &mut Vec<Value>) {
        out.extend(self.items);
        for waiter in self.offers {
            out.push(waiter.item);
            out.push(waiter.deferred);
        }
        for waiter in self.takes {
            out.push(waiter.deferred);
        }
        if let QueueStatus::Failed(cause) = self.status {
            out.push(cause);
        }
        out.push(self.done_d);
    }

    pub(crate) fn push_child_refs<'a>(&'a self, out: &mut Vec<&'a Value>) {
        out.extend(self.items.iter());
        for waiter in &self.offers {
            out.push(&waiter.item);
            out.push(&waiter.deferred);
        }
        for waiter in &self.takes {
            out.push(&waiter.deferred);
        }
        if let QueueStatus::Failed(cause) = &self.status {
            out.push(cause);
        }
        out.push(&self.done_d);
    }
}
