//! How long a thread ran, which is less than what passed when it waited.

use std::time::Duration;

#[cfg(unix)]
use rustix::time::{ClockId, clock_gettime};

/// The time this thread has run so far, where the system says it.
#[cfg(unix)]
pub(super) fn thread_time() -> Option<Duration> {
    Duration::try_from(clock_gettime(ClockId::ThreadCPUTime)).ok()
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

    fn ran_since(before: Duration) -> Duration {
        thread_time().expect("a clock").saturating_sub(before)
    }

    /// How long `work` took, and how long its thread ran.
    fn measured(work: impl FnOnce()) -> (Duration, Duration) {
        let (started, before) = (Instant::now(), ran_since(Duration::ZERO));
        work();
        let ran = ran_since(before);
        (started.elapsed(), ran)
    }

    fn busy(time: Duration) {
        let before = ran_since(Duration::ZERO);
        while ran_since(before) < time {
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
