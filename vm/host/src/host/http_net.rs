//! Readiness waits of the native HTTP server's threads: `poll` over their
//! sockets and a wake pipe on Unix, short sleeps elsewhere.

use std::io;
#[cfg(unix)]
use std::io::{ErrorKind, Read as _, Write as _};
#[cfg(unix)]
use std::os::fd::AsFd;
#[cfg(unix)]
use std::os::unix::net::UnixStream;
use std::thread;
use std::time::Duration;

#[cfg(unix)]
use rustix::event::{PollFd, PollFlags, Timespec, poll};

/// How long a thread with nothing to do sleeps where it cannot `poll`.
#[cfg(not(unix))]
const IDLE_SLEEP: Duration = Duration::from_millis(1);

/// Wakes a thread blocked in [`wait`]: another thread sends it a connection,
/// a reply or a stop.
#[derive(Debug)]
pub(super) struct Waker {
    #[cfg(unix)]
    tx: UnixStream,
    #[cfg(unix)]
    rx: UnixStream,
}

impl Waker {
    pub(super) fn new() -> io::Result<Self> {
        #[cfg(unix)]
        {
            let (tx, rx) = UnixStream::pair()?;
            tx.set_nonblocking(true)?;
            rx.set_nonblocking(true)?;
            Ok(Self { tx, rx })
        }
        #[cfg(not(unix))]
        {
            Ok(Self {})
        }
    }

    pub(super) fn wake(&self) {
        // A full pipe already holds a wake-up, so a failed write loses none.
        #[cfg(unix)]
        let _ = (&self.tx).write(&[1]);
    }

    #[cfg(unix)]
    fn drain(&self) {
        let mut sink = [0u8; 64];
        loop {
            match (&self.rx).read(&mut sink) {
                Ok(0) => return,
                Ok(_) => {}
                Err(err) if err.kind() == ErrorKind::Interrupted => {}
                Err(_) => return,
            }
        }
    }
}

/// What a thread waits for: sockets to read, sockets to write.
#[cfg(unix)]
pub(super) struct Interest<'a> {
    pub(super) read: Vec<&'a dyn AsFd>,
    pub(super) write: Vec<&'a dyn AsFd>,
}

#[cfg(not(unix))]
pub(super) struct Interest<'a> {
    pub(super) read: Vec<&'a dyn std::any::Any>,
    pub(super) write: Vec<&'a dyn std::any::Any>,
}

impl Interest<'_> {
    pub(super) const fn new() -> Self {
        Self {
            read: Vec::new(),
            write: Vec::new(),
        }
    }
}

/// Blocks until a socket of `interest` is ready, `waker` is woken, or
/// `timeout` passes.
pub(super) fn wait(waker: &Waker, interest: &Interest<'_>, timeout: Duration) {
    #[cfg(unix)]
    {
        let mut fds = Vec::with_capacity(1 + interest.read.len() + interest.write.len());
        fds.push(PollFd::new(&waker.rx, PollFlags::IN));
        for fd in &interest.read {
            fds.push(PollFd::from_borrowed_fd(fd.as_fd(), PollFlags::IN));
        }
        for fd in &interest.write {
            fds.push(PollFd::from_borrowed_fd(fd.as_fd(), PollFlags::OUT));
        }
        let timeout = Timespec::try_from(timeout).unwrap_or_default();
        if poll(&mut fds, Some(&timeout)).is_err() {
            thread::sleep(Duration::from_millis(1));
        }
        waker.drain();
    }
    #[cfg(not(unix))]
    {
        let _ = (waker, interest);
        thread::sleep(timeout.min(IDLE_SLEEP));
    }
}
