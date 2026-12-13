//! A worker thread of a native HTTP listener: it owns the sockets the
//! acceptor assigned it, frames HTTP/1.x requests under the head, body and
//! inactivity limits, and runs each request on its private VM or hands it
//! to the owner VM.

use std::io::{ErrorKind, Read as _, Write as _};
use std::mem;
use std::net::{Shutdown, TcpStream};
use std::sync::Arc;
use std::sync::atomic::Ordering;
use std::sync::mpsc::{self, Receiver, TryRecvError, TrySendError};
use std::time::{Duration, Instant};

use super::http_net::{Interest, Waker, wait};
use super::http_parse::{ParsedHttpRequest, head_complete, try_parse_http_request};
use super::http_server::{CallbackVm, OwnerRequest, Reply, Shared, count_worker_request};
use super::http_values::ResponseParts;

/// A request head must arrive within this time of its first byte, and the
/// first request of a connection within this time of the connection.
pub(crate) const HEAD_TIMEOUT: Duration = Duration::from_secs(2);
/// A request body must arrive within this time of its head.
pub(crate) const BODY_TIMEOUT: Duration = Duration::from_secs(10);
/// A request body may not pause longer than this between bytes.
pub(crate) const BODY_IDLE_TIMEOUT: Duration = Duration::from_secs(2);
/// How long a closing connection drains what its peer still sends, so the
/// peer reads the last response before the socket goes.
const LINGER: Duration = Duration::from_secs(1);
/// The longest a worker blocks before it checks its timers again.
const TICK: Duration = Duration::from_millis(50);
const READ_CHUNK: usize = 16 * 1024;

const BAD_REQUEST: &[u8] =
    b"HTTP/1.1 400 Bad Request\r\ncontent-length: 0\r\nconnection: close\r\n\r\n";
const REQUEST_TIMEOUT: &[u8] =
    b"HTTP/1.1 408 Request Timeout\r\ncontent-length: 0\r\nconnection: close\r\n\r\n";
const SERVICE_UNAVAILABLE: &[u8] =
    b"HTTP/1.1 503 Service Unavailable\r\ncontent-length: 0\r\nconnection: close\r\n\r\n";

/// A socket the acceptor hands a worker.
pub(super) enum NewConn {
    Serve(TcpStream, String),
    /// Over the connection limit, answered already: only drained.
    Rejected(TcpStream),
}

enum State {
    /// Waiting for a request: its head clock started then (an idle
    /// keep-alive connection waits without one), its head complete then, and
    /// its last bytes then.
    Reading {
        since: Option<Instant>,
        head: Option<Instant>,
        last: Instant,
    },
    Ready(ParsedHttpRequest),
    /// Its request runs on this worker's VM.
    Busy,
    /// Its request runs on the owner VM.
    Owner(Receiver<ResponseParts>, bool),
    Writing {
        keep_alive: bool,
    },
    Lingering(Instant),
    Done,
}

struct Conn {
    stream: TcpStream,
    remote: String,
    counted: bool,
    buf: Vec<u8>,
    out: Vec<u8>,
    sent: usize,
    state: State,
}

impl Conn {
    fn reading(since: Option<Instant>, now: Instant) -> State {
        State::Reading {
            since,
            head: None,
            last: now,
        }
    }

    fn respond(&mut self, wire: Vec<u8>, keep_alive: bool) {
        self.out = wire;
        self.sent = 0;
        self.state = State::Writing { keep_alive };
    }

    fn fail(&mut self, wire: &[u8]) {
        self.respond(wire.to_vec(), false);
    }

    /// Reads what the peer sent; `true` at its end of stream.
    fn fill(&mut self, progressed: &mut bool) -> bool {
        let mut scratch = [0u8; READ_CHUNK];
        loop {
            match self.stream.read(&mut scratch) {
                Ok(0) => return true,
                Ok(n) => {
                    *progressed = true;
                    if !matches!(self.state, State::Lingering(_)) {
                        self.buf.extend_from_slice(&scratch[..n]);
                    }
                    if n < scratch.len() {
                        return false;
                    }
                }
                Err(err) if err.kind() == ErrorKind::Interrupted => {}
                Err(err) if err.kind() == ErrorKind::WouldBlock => return false,
                Err(_) => return true,
            }
        }
    }

    fn flush(&mut self, progressed: &mut bool) -> Result<bool, ()> {
        while self.sent < self.out.len() {
            match self.stream.write(&self.out[self.sent..]) {
                Ok(0) => return Err(()),
                Ok(n) => {
                    self.sent += n;
                    *progressed = true;
                }
                Err(err) if err.kind() == ErrorKind::Interrupted => {}
                Err(err) if err.kind() == ErrorKind::WouldBlock => return Ok(false),
                Err(_) => return Err(()),
            }
        }
        Ok(true)
    }

    /// Advances the connection; `stopping` closes it once it has no request.
    fn service(&mut self, now: Instant, stopping: bool, progressed: &mut bool) {
        match mem::replace(&mut self.state, State::Done) {
            State::Reading { since, head, last } => {
                self.read_request(now, stopping, since, head, last, progressed);
            }
            State::Owner(rx, keep_alive) => match rx.try_recv() {
                Ok(parts) => {
                    *progressed = true;
                    self.respond(parts.wire(keep_alive && !stopping), keep_alive && !stopping);
                }
                Err(TryRecvError::Empty) => self.state = State::Owner(rx, keep_alive),
                Err(TryRecvError::Disconnected) => *progressed = true,
            },
            State::Writing { keep_alive } => match self.flush(progressed) {
                Ok(false) => self.state = State::Writing { keep_alive },
                Ok(true) if keep_alive && !stopping => {
                    self.out = Vec::new();
                    self.state = Self::reading(None, now);
                    // A pipelined request may be buffered already.
                    if !self.buf.is_empty() {
                        self.service(now, stopping, progressed);
                    }
                }
                Ok(true) => {
                    let _ = self.stream.shutdown(Shutdown::Write);
                    self.state = State::Lingering(now + LINGER);
                }
                Err(()) => {}
            },
            State::Lingering(until) => {
                if !self.fill(progressed) && now < until {
                    self.state = State::Lingering(until);
                }
            }
            other => self.state = other,
        }
    }

    fn read_request(
        &mut self,
        now: Instant,
        stopping: bool,
        mut since: Option<Instant>,
        mut head: Option<Instant>,
        mut last: Instant,
        progressed: &mut bool,
    ) {
        let before = self.buf.len();
        let eof = self.fill(progressed);
        if self.buf.len() > before {
            last = now;
            since.get_or_insert(now);
        }
        if head.is_none() && head_complete(&self.buf) {
            head = Some(now);
        }
        match try_parse_http_request(&mut self.buf) {
            Ok(Some(request)) => {
                *progressed = true;
                self.state = State::Ready(request);
            }
            // Closing cancels a partial request; an idle one just closes.
            Ok(None) if eof || stopping => {}
            Ok(None) => match (head, since) {
                (None, Some(since)) if now.duration_since(since) >= HEAD_TIMEOUT => {
                    if !self.buf.is_empty() {
                        self.fail(REQUEST_TIMEOUT);
                    }
                }
                (Some(at), _)
                    if now.duration_since(at) >= BODY_TIMEOUT
                        || now.duration_since(last) >= BODY_IDLE_TIMEOUT =>
                {
                    self.fail(REQUEST_TIMEOUT);
                }
                _ => self.state = State::Reading { since, head, last },
            },
            Err(_) => self.fail(BAD_REQUEST),
        }
    }
}

/// The state of a worker thread.
pub(super) struct Worker {
    shared: Arc<Shared>,
    index: usize,
    new_conns: Receiver<NewConn>,
    waker: Arc<Waker>,
    conns: Vec<Conn>,
}

impl Worker {
    pub(super) fn new(
        shared: Arc<Shared>,
        index: usize,
        new_conns: Receiver<NewConn>,
        waker: Arc<Waker>,
    ) -> Self {
        Self {
            shared,
            index,
            new_conns,
            waker,
            conns: Vec::new(),
        }
    }

    pub(super) fn run(mut self) {
        let mut vm: Option<Box<dyn CallbackVm>> = None;
        let mut generation = None;
        loop {
            let now = Instant::now();
            if self.shared.expired(now) {
                break;
            }
            if generation != Some(self.shared.generation()) {
                generation = Some(self.shared.generation());
                vm = self.shared.callbacks().and_then(|factory| factory.start());
            }
            let mut progressed = self.take_new(now);
            let stopping = self.shared.stopping();
            self.service_all(now, stopping, &mut progressed);
            for index in 0..self.conns.len() {
                if matches!(self.conns[index].state, State::Ready(_)) {
                    progressed = true;
                    self.dispatch(index, vm.as_deref_mut());
                }
            }
            self.reap();
            if stopping && self.conns.is_empty() {
                break;
            }
            if !progressed {
                self.wait();
            }
        }
        for conn in mem::take(&mut self.conns) {
            self.close(&conn);
        }
    }

    fn take_new(&mut self, now: Instant) -> bool {
        let mut any = false;
        while let Ok(conn) = self.new_conns.try_recv() {
            any = true;
            let (stream, remote, counted, state) = match conn {
                NewConn::Serve(stream, remote) => {
                    (stream, remote, true, Conn::reading(Some(now), now))
                }
                NewConn::Rejected(stream) => {
                    (stream, String::new(), false, State::Lingering(now + LINGER))
                }
            };
            self.conns.push(Conn {
                stream,
                remote,
                counted,
                buf: Vec::new(),
                out: Vec::new(),
                sent: 0,
                state,
            });
        }
        any
    }

    fn service_all(&mut self, now: Instant, stopping: bool, progressed: &mut bool) {
        for conn in &mut self.conns {
            conn.service(now, stopping, progressed);
        }
    }

    /// Keeps the other connections going while a callback runs on this
    /// worker's VM; `false` once the grace period of a stop has run out.
    fn between(&mut self) -> bool {
        let now = Instant::now();
        let mut progressed = self.take_new(now);
        let stopping = self.shared.stopping();
        self.service_all(now, stopping, &mut progressed);
        !self.shared.expired(now)
    }

    fn dispatch(&mut self, index: usize, vm: Option<&mut (dyn CallbackVm + 'static)>) {
        let State::Ready(request) = mem::replace(&mut self.conns[index].state, State::Busy) else {
            return;
        };
        let keep_alive = request.keep_alive;
        let remote = self.conns[index].remote.clone();
        let Some(vm) = vm else {
            self.hand_to_owner(index, request, remote, keep_alive);
            return;
        };
        let served = vm.serve(request, &remote, &mut || self.between());
        let keep_alive = keep_alive && !self.shared.stopping();
        let conn = &mut self.conns[index];
        match served {
            Some(parts) => {
                count_worker_request();
                conn.respond(parts.wire(keep_alive), keep_alive);
            }
            None => conn.state = State::Done,
        }
    }

    fn hand_to_owner(
        &mut self,
        index: usize,
        request: ParsedHttpRequest,
        remote: String,
        keep_alive: bool,
    ) {
        let (tx, rx) = mpsc::channel();
        // Counted first: the owner may answer before `try_send` returns.
        self.shared.owner_waiting.fetch_add(1, Ordering::AcqRel);
        let sent = self.shared.inbox.try_send(OwnerRequest {
            parsed: request,
            remote,
            reply: Reply::new(tx, Arc::clone(&self.waker)),
        });
        let conn = &mut self.conns[index];
        match sent {
            Ok(()) => conn.state = State::Owner(rx, keep_alive),
            Err(err) => {
                self.shared.owner_waiting.fetch_sub(1, Ordering::AcqRel);
                match err {
                    TrySendError::Full(_) => conn.fail(SERVICE_UNAVAILABLE),
                    TrySendError::Disconnected(_) => conn.state = State::Done,
                }
            }
        }
    }

    fn reap(&mut self) {
        let mut index = 0;
        while index < self.conns.len() {
            if matches!(self.conns[index].state, State::Done) {
                let conn = self.conns.swap_remove(index);
                self.close(&conn);
            } else {
                index += 1;
            }
        }
    }

    fn close(&self, conn: &Conn) {
        let _ = conn.stream.shutdown(Shutdown::Both);
        if conn.counted {
            self.shared.live.fetch_sub(1, Ordering::AcqRel);
        }
        self.shared.loads[self.index].fetch_sub(1, Ordering::Relaxed);
    }

    fn wait(&self) {
        let mut interest = Interest::new();
        for conn in &self.conns {
            match conn.state {
                State::Reading { .. } | State::Lingering(_) => interest.read.push(&conn.stream),
                State::Writing { .. } => interest.write.push(&conn.stream),
                _ => {}
            }
        }
        wait(&self.waker, &interest, TICK);
    }
}
