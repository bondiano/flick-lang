//! How long a thread ran, which is less than what passed when it waited.

use std::time::Duration;

/// The time this thread has run so far, where the system says it.
#[cfg(unix)]
pub(super) fn thread_time() -> Option<Duration> {
    let time = rustix::time::clock_gettime(rustix::time::ClockId::ThreadCPUTime);
    Duration::try_from(time).ok()
}

#[cfg(not(unix))]
pub(super) fn thread_time() -> Option<Duration> {
    None
}

#[cfg(all(test, unix))]
mod tests {
    use std::hint::black_box;
    use std::thread;
    use std::time::{Duration, Instant};

    use super::thread_time;

    /// How long `work` took, and how long its thread ran.
    fn measured(work: impl FnOnce()) -> (Duration, Duration) {
        let (started, before) = (Instant::now(), thread_time().expect("a clock"));
        work();
        let ran = thread_time().expect("a clock") - before;
        (started.elapsed(), ran)
    }

    fn busy(time: Duration) {
        let before = thread_time().expect("a clock");
        while thread_time().expect("a clock") - before < time {
            black_box(0);
        }
    }

    #[test]
    fn two_threads_at_once_run_longer_than_what_passes_and_a_sleeping_one_does_not() {
        let time = Duration::from_millis(40);
        let workers: Vec<_> = [(); 2]
            .map(|()| thread::spawn(move || measured(|| busy(time))))
            .into();
        for worker in workers {
            let (passed, ran) = worker.join().expect("a worker");
            assert!(ran >= time && passed >= ran, "{ran:?} of {passed:?}");
        }
        let (passed, ran) = measured(|| thread::sleep(time));
        assert!(passed >= time && ran < time, "{ran:?} of {passed:?}");
    }
}
