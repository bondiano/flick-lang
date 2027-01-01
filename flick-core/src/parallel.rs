//! Work spread over the available cores, its results in the order of its
//! items. wasm32 has no threads, so everything runs in turn there.

/// `f` of each item, in order, spread over the available cores.
#[cfg(not(target_arch = "wasm32"))]
pub fn parallel<T: Send>(items: &[usize], f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    use std::panic;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::mpsc::{self, RecvTimeoutError, Sender};
    use std::thread;
    use std::time::Duration;

    use crate::world::{current_world, enter_world};
    // the checker recurses deeply, like on the main thread
    const STACK: usize = 8 << 20;
    /// Threads wait for each other when they ask the system for memory, so a
    /// few are done with light work before many have started.
    const FEW: usize = 6;
    /// Work that takes longer gets all cores.
    const LIGHT: Duration = Duration::from_millis(2);
    let workers = thread::available_parallelism()
        .map_or(1, usize::from)
        .min(items.len());
    if workers <= 1 {
        return items.iter().map(|&i| f(i)).collect();
    }
    let next = AtomicUsize::new(0);
    // each worker checks against the built-in modules of this thread's world
    let world = current_world();
    let mut results: Vec<(usize, T)> = thread::scope(|scope| {
        let spawn = |working: Option<Sender<()>>| {
            let (next, f) = (&next, &f);
            thread::Builder::new()
                .stack_size(STACK)
                .spawn_scoped(scope, move || {
                    let _working = working;
                    enter_world(world);
                    reserve_heap();
                    let mut done = Vec::new();
                    loop {
                        let k = next.fetch_add(1, Ordering::Relaxed);
                        let Some(&i) = items.get(k) else {
                            return done;
                        };
                        done.push((k, f(i)));
                    }
                })
                .expect("spawn a checker thread")
        };
        let (working, all_done) = mpsc::channel();
        let mut handles: Vec<_> = (0..workers.min(FEW))
            .map(|_| spawn(Some(working.clone())))
            .collect();
        drop(working);
        if workers > FEW && all_done.recv_timeout(LIGHT) == Err(RecvTimeoutError::Timeout) {
            let left = items.len().saturating_sub(next.load(Ordering::Relaxed));
            handles.extend((FEW..workers).take(left).map(|_| spawn(None)));
        }
        handles
            .into_iter()
            .flat_map(|h| h.join().unwrap_or_else(|e| panic::resume_unwind(e)))
            .collect()
    });
    results.sort_unstable_by_key(|(k, _)| *k);
    results.into_iter().map(|(_, t)| t).collect()
}

/// Gives the heap of this thread room to grow in. glibc asks the system for
/// it page by page, and each such call holds the lock that the page faults of
/// all threads wait for: 28 threads that decode do the work of three.
#[cfg(not(target_arch = "wasm32"))]
fn reserve_heap() {
    use std::array;
    use std::hint::black_box;

    // malloc maps larger blocks apart from the heap
    const BLOCK: usize = 100 << 10;
    const BLOCKS: usize = 80;
    if cfg!(all(target_os = "linux", target_env = "gnu")) {
        let blocks: [Vec<u8>; BLOCKS] = array::from_fn(|_| Vec::with_capacity(BLOCK));
        drop(black_box(blocks));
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

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::parallel;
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
}
