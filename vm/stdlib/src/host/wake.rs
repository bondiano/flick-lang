//! Event-driven wake hub for parked native VM host tasks (GPU device open,
//! GPU readbacks, GPU submissions, window readiness, window input, and
//! external async host tasks).
//!
//! Uses monotonic per-key version numbers to eliminate lost wakeups between
//! checking a resource's readiness and parking the calling fiber.

use std::collections::{BTreeMap, VecDeque};
#[cfg(not(target_arch = "wasm32"))]
use std::sync::Condvar;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, MutexGuard, PoisonError};
#[cfg(not(target_arch = "wasm32"))]
use std::time::Duration;

/// High-range base for hub-allocated task IDs so they never collide with
/// embedder-supplied `HostTaskId` values starting from 1.
const NATIVE_TASK_ID_BASE: u64 = 1_u64 << 62;

/// Identifies a native host readiness source registered on [`HostWakeHub`].
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum HostWakeKey {
    GpuDevice(i64),
    GpuReadback(i64, i64),
    GpuSubmission(i64, u64),
    WindowReady(i64),
    WindowInput(i64),
    External(u64),
}

/// Outcome of preparing a cooperative host wait on a resource handle.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HostWaitAction {
    /// Resource is already ready (or failed/closed); do not park.
    Ready,
    /// Resource is still pending; park the fiber on `ParkReason::HostTask { id }`.
    Park(u64),
}

#[derive(Debug)]
struct Waiter {
    key: Option<HostWakeKey>,
    deadline_ns: Option<u64>,
}

#[derive(Debug)]
struct WakeInner {
    next_id: u64,
    next_external_key: u64,
    versions: BTreeMap<HostWakeKey, u64>,
    waiters: BTreeMap<u64, Waiter>,
    ready: VecDeque<u64>,
}

impl Default for WakeInner {
    fn default() -> Self {
        Self {
            next_id: NATIVE_TASK_ID_BASE,
            next_external_key: 1,
            versions: BTreeMap::new(),
            waiters: BTreeMap::new(),
            ready: VecDeque::new(),
        }
    }
}

/// Thread-safe cooperative wake hub shared between the VM scheduler and native
/// host workers (GPU open threads, wgpu completion callbacks, and winit window
/// event loops).
#[derive(Debug, Default)]
pub struct HostWakeHub {
    any_ready: AtomicBool,
    has_deadlines: AtomicBool,
    inner: Mutex<WakeInner>,
    #[cfg(not(target_arch = "wasm32"))]
    cvar: Condvar,
}

impl HostWakeHub {
    /// Returns whether `id` was allocated by a [`HostWakeHub`] (as opposed to
    /// an embedder-owned `HostTaskId`).
    #[must_use]
    pub const fn is_native_id(id: u64) -> bool {
        id >= NATIVE_TASK_ID_BASE
    }

    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    fn lock(&self) -> MutexGuard<'_, WakeInner> {
        self.inner.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Snapshots the current monotonic version of `key` before checking the
    /// underlying resource state.
    #[must_use]
    pub fn version(&self, key: HostWakeKey) -> u64 {
        self.lock().versions.get(&key).copied().unwrap_or(0)
    }

    /// Advances `key`'s version and wakes every waiter registered on `key`.
    pub fn notify(&self, key: HostWakeKey) {
        let woke = {
            let mut inner = self.lock();
            let entry = inner.versions.entry(key).or_insert(0);
            *entry = entry.wrapping_add(1);
            let matching: Vec<u64> = inner
                .waiters
                .iter()
                .filter_map(|(&id, w)| (w.key == Some(key)).then_some(id))
                .collect();
            for id in &matching {
                inner.waiters.remove(id);
                inner.ready.push_back(*id);
            }
            if !inner.ready.is_empty() {
                self.any_ready.store(true, Ordering::Release);
            }
            self.refresh_deadline_flag(&inner);
            !matching.is_empty()
        };
        #[cfg(not(target_arch = "wasm32"))]
        if woke {
            self.cvar.notify_all();
        }
        #[cfg(target_arch = "wasm32")]
        let _ = woke;
    }

    /// Wakes every waiter associated with `device_id` (device open, readbacks,
    /// and submissions) on device close or terminal loss.
    pub fn notify_device(&self, device_id: i64) {
        let woke = {
            let mut inner = self.lock();
            let matching: Vec<(u64, HostWakeKey)> = inner
                .waiters
                .iter()
                .filter_map(|(&id, w)| {
                    let key = w.key?;
                    let hit = matches!(
                        key,
                        HostWakeKey::GpuDevice(d)
                            | HostWakeKey::GpuReadback(d, _)
                            | HostWakeKey::GpuSubmission(d, _)
                            if d == device_id
                    );
                    hit.then_some((id, key))
                })
                .collect();
            let dev_key = HostWakeKey::GpuDevice(device_id);
            let entry = inner.versions.entry(dev_key).or_insert(0);
            *entry = entry.wrapping_add(1);
            for (id, key) in &matching {
                if *key != dev_key {
                    let e = inner.versions.entry(*key).or_insert(0);
                    *e = e.wrapping_add(1);
                }
                inner.waiters.remove(id);
                inner.ready.push_back(*id);
            }
            if !inner.ready.is_empty() {
                self.any_ready.store(true, Ordering::Release);
            }
            self.refresh_deadline_flag(&inner);
            !matching.is_empty()
        };
        #[cfg(not(target_arch = "wasm32"))]
        if woke {
            self.cvar.notify_all();
        }
        #[cfg(target_arch = "wasm32")]
        let _ = woke;
    }

    /// Wakes a thread blocked inside [`Self::wait_timeout`] (e.g. on host interrupt).
    pub fn notify_interrupt(&self) {
        #[cfg(not(target_arch = "wasm32"))]
        self.cvar.notify_all();
    }

    /// Registers a waiter for `key` if `key`'s version has not advanced since
    /// `seen_version`. Returns [`HostWaitAction::Ready`] if a notification
    /// raced with the caller's readiness check.
    #[must_use]
    pub fn register_if_unchanged(
        &self,
        key: HostWakeKey,
        seen_version: u64,
        deadline_ns: Option<u64>,
    ) -> HostWaitAction {
        let mut inner = self.lock();
        let current = inner.versions.get(&key).copied().unwrap_or(0);
        if current != seen_version {
            return HostWaitAction::Ready;
        }
        let id = Self::alloc_id(&mut inner);
        inner.waiters.insert(
            id,
            Waiter {
                key: Some(key),
                deadline_ns,
            },
        );
        if deadline_ns.is_some() {
            self.has_deadlines.store(true, Ordering::Release);
        }
        HostWaitAction::Park(id)
    }

    /// Allocates a fresh opaque key ID for [`HostWakeKey::External`].
    #[must_use]
    pub fn alloc_external_key(&self) -> u64 {
        let mut inner = self.lock();
        let key = inner.next_external_key;
        inner.next_external_key = key.wrapping_add(1).max(1);
        key
    }

    /// Registers a timer-only waiter that becomes ready once `now_ns >= deadline_ns`.
    #[must_use]
    pub fn register_deadline(&self, deadline_ns: u64) -> u64 {
        let mut inner = self.lock();
        let id = Self::alloc_id(&mut inner);
        inner.waiters.insert(
            id,
            Waiter {
                key: None,
                deadline_ns: Some(deadline_ns),
            },
        );
        self.has_deadlines.store(true, Ordering::Release);
        id
    }

    /// Registers an indefinite waiter (used by mock/recording hosts where only
    /// explicit cancellation wakes the parked fiber).
    #[must_use]
    pub fn register_indefinite(&self) -> u64 {
        let mut inner = self.lock();
        let id = Self::alloc_id(&mut inner);
        inner.waiters.insert(
            id,
            Waiter {
                key: None,
                deadline_ns: None,
            },
        );
        id
    }

    /// Cancels a previously registered waiter (safe to call if already woken).
    pub fn cancel(&self, id: u64) {
        let mut inner = self.lock();
        inner.waiters.remove(&id);
        inner.ready.retain(|&ready_id| ready_id != id);
        if inner.ready.is_empty() {
            self.any_ready.store(false, Ordering::Release);
        }
        self.refresh_deadline_flag(&inner);
    }

    /// Returns whether any waiter belongs to this hub (active or already signaled).
    #[must_use]
    pub fn contains(&self, id: u64) -> bool {
        let inner = self.lock();
        inner.waiters.contains_key(&id) || inner.ready.contains(&id)
    }

    /// Drains every waiter that has been signaled or whose `deadline_ns <= now_ns`.
    pub fn drain_ready(&self, now_ns: u64) -> Vec<u64> {
        if !self.any_ready.load(Ordering::Acquire) && !self.has_deadlines.load(Ordering::Acquire) {
            return Vec::new();
        }
        let mut inner = self.lock();
        if self.has_deadlines.load(Ordering::Acquire) {
            let expired: Vec<u64> = inner
                .waiters
                .iter()
                .filter_map(|(&id, w)| w.deadline_ns.filter(|&d| d <= now_ns).map(|_| id))
                .collect();
            for id in expired {
                inner.waiters.remove(&id);
                inner.ready.push_back(id);
            }
            self.refresh_deadline_flag(&inner);
        }
        let out: Vec<u64> = inner.ready.drain(..).collect();
        self.any_ready.store(false, Ordering::Release);
        out
    }

    /// Returns the earliest deadline among active waiters, if any.
    #[must_use]
    pub fn earliest_deadline_ns(&self) -> Option<u64> {
        if !self.has_deadlines.load(Ordering::Acquire) {
            return None;
        }
        self.lock()
            .waiters
            .values()
            .filter_map(|w| w.deadline_ns)
            .min()
    }

    /// Blocks up to `max_wait` until a waiter becomes ready or an interrupt fires.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn wait_timeout(&self, max_wait: Duration) {
        if self.any_ready.load(Ordering::Acquire) || max_wait.is_zero() {
            return;
        }
        let guard = self.lock();
        if !guard.ready.is_empty() {
            return;
        }
        let _ = self
            .cvar
            .wait_timeout(guard, max_wait)
            .unwrap_or_else(PoisonError::into_inner);
    }

    fn alloc_id(inner: &mut WakeInner) -> u64 {
        let id = inner.next_id;
        inner.next_id = id.checked_add(1).unwrap_or(NATIVE_TASK_ID_BASE);
        id
    }

    fn refresh_deadline_flag(&self, inner: &WakeInner) {
        let any = inner.waiters.values().any(|w| w.deadline_ns.is_some());
        self.has_deadlines.store(any, Ordering::Release);
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::thread;
    use std::time::{Duration, Instant};

    use super::{HostWaitAction, HostWakeHub, HostWakeKey};

    #[test]
    fn lost_wakeup_prevented_by_version_snapshot() {
        let hub = HostWakeHub::new();
        let key = HostWakeKey::WindowInput(7);
        let seen = hub.version(key);
        hub.notify(key);
        assert_eq!(
            hub.register_if_unchanged(key, seen, None),
            HostWaitAction::Ready
        );
    }

    #[test]
    fn concurrent_notify_wakes_blocked_waiter_promptly() {
        let hub = Arc::new(HostWakeHub::new());
        let key = HostWakeKey::GpuDevice(3);
        let seen = hub.version(key);
        let HostWaitAction::Park(id) = hub.register_if_unchanged(key, seen, None) else {
            panic!("expected park");
        };
        let producer = Arc::clone(&hub);
        let start = Instant::now();
        let handle = thread::spawn(move || {
            thread::sleep(Duration::from_millis(5));
            producer.notify(key);
        });
        hub.wait_timeout(Duration::from_secs(2));
        let elapsed = start.elapsed();
        handle.join().expect("producer join");
        assert!(
            elapsed < Duration::from_millis(250),
            "expected prompt wake, took {elapsed:?}"
        );
        assert_eq!(hub.drain_ready(0), vec![id]);
        assert!(hub.drain_ready(0).is_empty());
    }

    #[test]
    fn cancel_removes_pending_and_signaled_waiter() {
        let hub = HostWakeHub::new();
        let key = HostWakeKey::WindowReady(1);
        let seen = hub.version(key);
        let HostWaitAction::Park(id) = hub.register_if_unchanged(key, seen, None) else {
            panic!("expected park");
        };
        hub.cancel(id);
        hub.notify(key);
        assert!(hub.drain_ready(0).is_empty());
    }

    #[test]
    fn deadline_expires_waiter_without_notify() {
        let hub = HostWakeHub::new();
        let key = HostWakeKey::GpuReadback(1, 2);
        let seen = hub.version(key);
        let HostWaitAction::Park(id) = hub.register_if_unchanged(key, seen, Some(100)) else {
            panic!("expected park");
        };
        assert!(hub.drain_ready(99).is_empty());
        assert_eq!(hub.earliest_deadline_ns(), Some(100));
        assert_eq!(hub.drain_ready(100), vec![id]);
        assert_eq!(hub.earliest_deadline_ns(), None);
    }
}
