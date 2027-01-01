//! The end of a REPL whose terminal is gone.
//!
//! The event source below the editor and the full-screen views reads the end of
//! a terminal again and again and never returns. A process that gets `SIGHUP`
//! has ended by then; one that ignores it, as under `nohup`, is ended here.

#[cfg(unix)]
pub(super) use unix::or_hangup;

#[cfg(not(unix))]
pub(super) fn or_hangup<T>(read: impl FnOnce() -> T) -> T {
    read()
}

#[cfg(unix)]
mod unix {
    use std::sync::Once;
    use std::sync::atomic::AtomicUsize;
    use std::sync::atomic::Ordering::SeqCst;
    use std::thread::{Builder, JoinHandle, sleep};
    use std::time::Duration;
    use std::{io, process};

    use rustix::event::{PollFd, PollFlags, poll};
    use rustix::io::Errno;

    /// How many reads of the terminal are open.
    static READING: AtomicUsize = AtomicUsize::new(0);
    static WATCHED: Once = Once::new();

    /// Runs `read`, which waits for keys. The process ends, as at the end of its
    /// input, when the terminal is gone by then or goes away meanwhile.
    pub fn or_hangup<T>(read: impl FnOnce() -> T) -> T {
        // Without a thread the terminal is read as before.
        WATCHED.call_once(|| drop(watch()));
        READING.fetch_add(1, SeqCst);
        let answer = read();
        READING.fetch_sub(1, SeqCst);
        answer
    }

    fn watch() -> io::Result<JoinHandle<()>> {
        Builder::new().name("repl-hangup".into()).spawn(|| {
            let stdin = io::stdin();
            let mut ends = [PollFd::new(&stdin, PollFlags::empty())];
            while poll(&mut ends, None) == Err(Errno::INTR) {}
            if !ends[0].revents().contains(PollFlags::HUP) {
                return;
            }
            // A phrase that runs is left to end.
            while READING.load(SeqCst) == 0 {
                sleep(Duration::from_millis(100));
            }
            process::exit(0);
        })
    }
}
