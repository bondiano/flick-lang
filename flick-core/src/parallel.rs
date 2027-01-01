//! Work spread over the available cores, its results in the order of its
//! items. wasm32 has no threads, so everything runs in turn there.

/// `f` of each item, in order, spread over the available cores.
#[cfg(not(target_arch = "wasm32"))]
pub fn parallel<T: Send>(items: &[usize], f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[cfg(test)]
    if let Some(seed) = schedule::SEED.get() {
        return schedule::in_turn(items, &[], seed, f);
    }
    let next = AtomicUsize::new(0);
    let take = || Some(next.fetch_add(1, Ordering::Relaxed)).filter(|&k| k < items.len());
    let left = || items.len().saturating_sub(next.load(Ordering::Relaxed));
    spread(items.len(), &take, &left, &|k| f(items[k]))
}

/// [`parallel`] for items of which some wait for others: `f` of one starts
/// when that of those `before` it is done. An item comes after all that it
/// waits for; what is not among the items is not waited for.
#[cfg(not(target_arch = "wasm32"))]
pub fn parallel_after<T: Send>(
    items: &[usize],
    before: &[Vec<usize>],
    f: impl Fn(usize) -> T + Sync,
) -> Vec<T> {
    #[cfg(test)]
    if let Some(seed) = schedule::SEED.get() {
        return schedule::in_turn(items, before, seed, f);
    }
    let queue = after::Queue::new(items, before);
    spread(items.len(), &|| queue.take(), &|| queue.left(), &|k| {
        let _done = queue.done(k);
        f(items[k])
    })
}

/// `f` of the places `0..count`, as the threads `take` them, in order. `left`
/// is how many more threads would find work now.
#[cfg(not(target_arch = "wasm32"))]
fn spread<T: Send>(
    count: usize,
    take: &(impl Fn() -> Option<usize> + Sync),
    left: &impl Fn() -> usize,
    f: &(impl Fn(usize) -> T + Sync),
) -> Vec<T> {
    use std::sync::mpsc::{self, RecvTimeoutError};
    use std::time::Duration;
    use std::{iter, panic, thread};

    use crate::world::{current_world, enter_world};
    // the checker recurses deeply, like on the main thread
    const STACK: usize = 8 << 20;
    /// How many threads there are, and how long they work before there are
    /// more. They wait for each other when they ask the system for memory, so
    /// a few are done with light work before many have started.
    const STEPS: [(usize, Duration); 3] = [
        (6, Duration::from_millis(2)),
        (16, Duration::from_millis(20)),
        (usize::MAX, Duration::ZERO),
    ];
    let workers = thread::available_parallelism()
        .map_or(1, usize::from)
        .min(count);
    if workers <= 1 {
        return iter::from_fn(take).map(f).collect();
    }
    // each worker checks against the built-in modules of this thread's world
    let world = current_world();
    let mut results: Vec<(usize, T)> = thread::scope(|scope| {
        let (done, one_done) = mpsc::channel();
        let spawn = |_| {
            let done = done.clone();
            thread::Builder::new()
                .stack_size(STACK)
                .spawn_scoped(scope, move || {
                    enter_world(world);
                    reserve_heap();
                    let results: Vec<_> = iter::from_fn(take).map(|k| (k, f(k))).collect();
                    // a thread that waits for none hears nothing
                    let _ = done.send(());
                    results
                })
                .expect("spawn a checker thread")
        };
        let mut handles = Vec::new();
        for (threads, alone) in STEPS {
            let more = threads.min(workers) - handles.len();
            handles.extend((0..more.min(left())).map(spawn));
            // a thread is done once there is nothing left to take
            if one_done.recv_timeout(alone) != Err(RecvTimeoutError::Timeout) {
                break;
            }
        }
        handles
            .into_iter()
            .flat_map(|h| h.join().unwrap_or_else(|e| panic::resume_unwind(e)))
            .collect()
    });
    results.sort_unstable_by_key(|(k, _)| *k);
    results.into_iter().map(|(_, t)| t).collect()
}

/// Orders of work that threads could come to, each again at will.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) mod schedule {
    use std::cell::Cell;
    use std::hash::{DefaultHasher, Hash, Hasher};

    thread_local! {
        pub(super) static SEED: Cell<Option<u64>> = const { Cell::new(None) };
    }

    /// `f` with the work of this thread done by it alone, in an order that
    /// `seed` chooses; as always without one.
    pub(crate) fn scheduled<T>(seed: Option<u64>, f: impl FnOnce() -> T) -> T {
        let before = SEED.replace(seed);
        let result = f();
        SEED.set(before);
        result
    }

    pub(super) fn in_turn<T>(
        items: &[usize],
        before: &[Vec<usize>],
        seed: u64,
        f: impl Fn(usize) -> T,
    ) -> Vec<T> {
        let mut left: Vec<usize> = (0..items.len()).collect();
        let mut done = Vec::new();
        while !left.is_empty() {
            let waits = |place: usize| {
                let first = before.get(items[place]).into_iter().flatten();
                (first.copied()).any(|item| left.iter().any(|&place| items[place] == item))
            };
            let ready: Vec<usize> = (0..left.len()).filter(|&at| !waits(left[at])).collect();
            let mut choice = DefaultHasher::new();
            (seed, left.len()).hash(&mut choice);
            let choice = choice.finish() % ready.len() as u64;
            let place = left.swap_remove(ready[usize::try_from(choice).expect("an index")]);
            done.push((place, f(items[place])));
        }
        done.sort_unstable_by_key(|(place, _)| *place);
        done.into_iter().map(|(_, result)| result).collect()
    }
}

/// Items that wait for others.
#[cfg(not(target_arch = "wasm32"))]
mod after {
    use std::cmp::Reverse;
    use std::collections::{BinaryHeap, HashMap};
    use std::sync::{Condvar, Mutex, MutexGuard, PoisonError};

    /// The places of the items to work on, the first that can start first.
    pub(super) struct Queue {
        state: Mutex<State>,
        changed: Condvar,
        /// The places that wait for each place.
        after: Vec<Vec<usize>>,
    }

    struct State {
        ready: BinaryHeap<Reverse<usize>>,
        /// How many others each place still waits for.
        waits: Vec<usize>,
        /// How many places no thread has taken.
        left: usize,
    }

    /// Ends the work on a place, also when it panics: no thread waits for
    /// one that is gone.
    pub(super) struct Done<'q>(&'q Queue, usize);

    impl Queue {
        pub(super) fn new(items: &[usize], before: &[Vec<usize>]) -> Self {
            let places: HashMap<usize, usize> = (items.iter().enumerate())
                .map(|(place, &item)| (item, place))
                .collect();
            let mut after = vec![Vec::new(); items.len()];
            let mut waits = vec![0; items.len()];
            for (place, &item) in items.iter().enumerate() {
                for first in before[item].iter().filter_map(|item| places.get(item)) {
                    after[*first].push(place);
                    waits[place] += 1;
                }
            }
            let ready = (0..items.len()).filter(|&place| waits[place] == 0);
            Self {
                state: Mutex::new(State {
                    ready: ready.map(Reverse).collect(),
                    waits,
                    left: items.len(),
                }),
                changed: Condvar::new(),
                after,
            }
        }

        fn lock(&self) -> MutexGuard<'_, State> {
            self.state.lock().unwrap_or_else(PoisonError::into_inner)
        }

        /// The next place, once there is one that waits for nothing.
        pub(super) fn take(&self) -> Option<usize> {
            let mut state = self.lock();
            while state.left > 0 {
                if let Some(Reverse(place)) = state.ready.pop() {
                    state.left -= 1;
                    if state.left == 0 {
                        self.changed.notify_all();
                    }
                    return Some(place);
                }
                state = (self.changed.wait(state)).unwrap_or_else(PoisonError::into_inner);
            }
            None
        }

        pub(super) fn left(&self) -> usize {
            self.lock().left
        }

        pub(super) fn done(&self, place: usize) -> Done<'_> {
            Done(self, place)
        }
    }

    impl Drop for Done<'_> {
        fn drop(&mut self) {
            let Self(queue, place) = self;
            let mut state = queue.lock();
            for &next in &queue.after[*place] {
                state.waits[next] -= 1;
                if state.waits[next] == 0 {
                    state.ready.push(Reverse(next));
                    queue.changed.notify_one();
                }
            }
        }
    }
}

/// Gives the heap of this thread room to grow in. glibc asks the system for
/// it page by page, and each such call holds the lock that the page faults of
/// all threads wait for: 28 threads that decode do the work of three. No
/// memory is used before something is written to it.
#[cfg(not(target_arch = "wasm32"))]
pub fn reserve_heap() {
    use std::hint::black_box;

    const ROOM: usize = 24 << 20;
    if cfg!(all(target_os = "linux", target_env = "gnu")) {
        // malloc maps a block as large as this apart from the heap until the
        // first is free again
        for _ in 0..2 {
            let mut room = Vec::<u8>::new();
            // without the room the work is only slower
            let _ = room.try_reserve_exact(ROOM);
            drop(black_box(room));
        }
    }
}

#[cfg(target_arch = "wasm32")]
pub fn parallel<T>(items: &[usize], f: impl Fn(usize) -> T) -> Vec<T> {
    items.iter().map(|&i| f(i)).collect()
}

/// Drops `value` on another thread: the trees and IR of a compilation are
/// some hundred thousand allocations, and nobody waits for their end.
#[cfg(not(target_arch = "wasm32"))]
pub fn drop_apart<T: Send + 'static>(value: T) {
    use std::thread;
    // a thread that cannot start drops the value here
    let _ = thread::Builder::new()
        .name("drop".into())
        .spawn(move || drop(value));
}

#[cfg(target_arch = "wasm32")]
pub fn drop_apart<T>(value: T) {
    drop(value);
}

#[cfg(target_arch = "wasm32")]
pub fn parallel_after<T>(items: &[usize], _: &[Vec<usize>], f: impl Fn(usize) -> T) -> Vec<T> {
    parallel(items, f)
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use std::panic::{self, AssertUnwindSafe};
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::thread;

    use super::schedule::scheduled;
    use super::{parallel, parallel_after};
    use crate::world::{MAX, World, current_world, enter_world};

    #[test]
    fn workers_work_in_the_world_of_their_caller() {
        let world = World(MAX - 1);
        enter_world(world);
        let items: Vec<usize> = (0..64).collect();
        let seen = parallel(&items, |_| current_world());
        enter_world(World::FIRST);
        assert!(seen.iter().all(|w| *w == world), "{seen:?}");
    }

    /// Each item waits for a few of those before it.
    fn waiting(count: usize) -> Vec<Vec<usize>> {
        let before = |i: usize| (1..4).filter_map(move |n| i.checked_sub(n * n + i % 5));
        (0..count).map(|i| before(i).collect()).collect()
    }

    #[test]
    fn an_item_starts_once_those_before_it_are_done() {
        let before = waiting(300);
        // every seventh is no item of this run, so nothing waits for it
        let items: Vec<usize> = (0..300).filter(|i| i % 7 != 0).collect();
        let expected: Vec<(usize, bool)> = items.iter().map(|&i| (i, true)).collect();
        let orders = [None, Some(1), Some(1), Some(2)].map(|seed| {
            let done: Vec<AtomicBool> = before.iter().map(|_| AtomicBool::new(false)).collect();
            let order = Mutex::new(Vec::new());
            let work = || {
                parallel_after(&items, &before, |i| {
                    let waits = before[i].iter().filter(|first| *first % 7 != 0);
                    let ready = waits.copied().all(|i| done[i].load(Ordering::SeqCst));
                    thread::yield_now();
                    assert!(!done[i].swap(true, Ordering::SeqCst), "{i} twice");
                    order.lock().expect("the order").push(i);
                    (i, ready)
                })
            };
            assert_eq!(scheduled(seed, work), expected, "{seed:?}");
            order.into_inner().expect("the order")
        });
        assert_eq!(orders[1], orders[2], "a seed gives one order");
        assert_ne!(orders[1], orders[3]);
        assert_ne!(orders[1], items);
    }

    #[test]
    fn work_that_panics_leaves_no_thread_waiting() {
        let before = waiting(100);
        let items: Vec<usize> = (0..100).collect();
        let work = || parallel_after(&items, &before, |i| assert_ne!(i, 40, "forty"));
        assert!(panic::catch_unwind(AssertUnwindSafe(work)).is_err());
    }
}
