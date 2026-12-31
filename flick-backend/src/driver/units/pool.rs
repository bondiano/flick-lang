//! Jobs that share nothing but what they lead to, on a few threads.

use std::sync::{Condvar, Mutex, MutexGuard, PoisonError};
use std::{mem, thread};

use super::ENCODE_STACK;

/// More threads than this wait for memory rather than for a processor.
const THREADS: usize = 16;

struct Queue<T> {
    ready: Vec<usize>,
    seen: Vec<bool>,
    running: usize,
    done: Vec<Option<T>>,
}

/// The results of the jobs `0..count`, in that order.
pub(super) fn all<T: Send>(count: usize, run: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let done = reached(count, (0..count).collect(), |at| (run(at), Vec::new()));
    done.into_iter().flatten().collect()
}

/// The results of the jobs among `0..count` that `roots` lead to, each by its
/// number. A job gives its result and those it leads to.
pub(super) fn reached<T: Send>(
    count: usize,
    roots: Vec<usize>,
    run: impl Fn(usize) -> (T, Vec<usize>) + Sync,
) -> Vec<Option<T>> {
    let mut seen = vec![false; count];
    let mut ready: Vec<_> = (roots.into_iter())
        .filter(|&at| !mem::replace(&mut seen[at], true))
        .collect();
    // the last is taken first
    ready.reverse();
    let queue = Mutex::new(Queue {
        ready,
        seen,
        running: 0,
        done: (0..count).map(|_| None).collect(),
    });
    let changed = Condvar::new();
    let threads = thread::available_parallelism().map_or(1, usize::from);
    thread::scope(|scope| {
        for _ in 0..threads.min(THREADS).min(count) {
            thread::Builder::new()
                .stack_size(ENCODE_STACK)
                .spawn_scoped(scope, || work(&queue, &changed, &run))
                .expect("a thread for the units of a build");
        }
    });
    let queue = queue.into_inner().unwrap_or_else(PoisonError::into_inner);
    queue.done
}

fn work<T>(queue: &Mutex<Queue<T>>, changed: &Condvar, run: &impl Fn(usize) -> (T, Vec<usize>)) {
    let mut held = lock(queue);
    loop {
        let Some(at) = held.ready.pop() else {
            if held.running == 0 {
                return;
            }
            held = changed.wait(held).unwrap_or_else(PoisonError::into_inner);
            continue;
        };
        held.running += 1;
        drop(held);
        let ending = Ending { queue, changed };
        let (result, next) = run(at);
        held = lock(queue);
        held.done[at] = Some(result);
        for at in next {
            if !mem::replace(&mut held.seen[at], true) {
                held.ready.push(at);
            }
        }
        drop(held);
        drop(ending);
        held = lock(queue);
    }
}

/// Ends a job, also one that panics: the others would wait for it.
struct Ending<'a, T> {
    queue: &'a Mutex<Queue<T>>,
    changed: &'a Condvar,
}

impl<T> Drop for Ending<'_, T> {
    fn drop(&mut self) {
        lock(self.queue).running -= 1;
        self.changed.notify_all();
    }
}

fn lock<T>(queue: &Mutex<Queue<T>>) -> MutexGuard<'_, Queue<T>> {
    queue.lock().unwrap_or_else(PoisonError::into_inner)
}

#[cfg(test)]
mod tests {
    use super::{all, reached};

    #[test]
    fn jobs_run_once_and_only_when_led_to() {
        assert_eq!(
            all(100, |at| at * 2),
            (0..100).map(|n| n * 2).collect::<Vec<_>>()
        );
        assert!(all(0, |at| at).is_empty());
        // each even number leads to the next two of its kind
        let next = |at: usize| [at + 2, at + 4].into_iter().filter(|&n| n < 50).collect();
        let done = reached(50, vec![0, 0], |at| (at, next(at)));
        let even: Vec<_> = (0..50).map(|n| (n % 2 == 0).then_some(n)).collect();
        assert_eq!(done, even);
    }

    #[test]
    #[should_panic(expected = "a scoped thread panicked")]
    fn a_job_that_panics_stops_the_build() {
        all(20, |at| assert_ne!(at, 7));
    }
}
