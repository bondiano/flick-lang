//! Listeners the VM owns. Each has an acceptor thread, up to four worker
//! threads that own its sockets, and a bounded inbox of the requests the
//! owner VM runs. A worker runs a request on its private VM when the owner
//! certified the server's callback, and hands it to the owner otherwise.

use std::fmt;
use std::io::{self, ErrorKind, Write as _};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::mpsc::{self, Receiver, Sender, SyncSender};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use super::http_net::{Interest, Waker, wait};
use super::http_parse::ParsedHttpRequest;
use super::http_values::ResponseParts;
use super::http_worker::{NewConn, Worker};

/// Live connections of one listener; one more is answered 503 and closed.
pub(crate) const MAX_CONNECTIONS: usize = 128;
/// Worker threads of one listener, at most.
pub(crate) const MAX_WORKERS: usize = 4;
/// Requests waiting for the owner VM; one more is answered 503.
pub(crate) const INBOX_CAPACITY: usize = 128;
/// How long closing waits for running requests when the options name none.
const DEFAULT_GRACE: Duration = Duration::from_secs(20);
const SERVICE_UNAVAILABLE: &[u8] =
    b"HTTP/1.1 503 Service Unavailable\r\ncontent-length: 0\r\nconnection: close\r\n\r\n";

static OWNER_REQUESTS: AtomicU64 = AtomicU64::new(0);
static WORKER_REQUESTS: AtomicU64 = AtomicU64::new(0);
static LIVE_THREADS: AtomicUsize = AtomicUsize::new(0);
static LEAKED_WORKER_HEAPS: AtomicU64 = AtomicU64::new(0);

/// What the native HTTP servers of this process did so far.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HttpCounters {
    /// Requests the owner VM answered.
    pub owner_requests: u64,
    /// Requests a worker VM answered.
    pub worker_requests: u64,
    /// Acceptor and worker threads still running.
    pub live_threads: usize,
    /// Worker VMs whose heap held objects when they stopped.
    pub leaked_worker_heaps: u64,
}

/// The counters of every native HTTP server of this process.
#[must_use]
pub fn http_counters() -> HttpCounters {
    HttpCounters {
        owner_requests: OWNER_REQUESTS.load(Ordering::Relaxed),
        worker_requests: WORKER_REQUESTS.load(Ordering::Relaxed),
        live_threads: LIVE_THREADS.load(Ordering::Relaxed),
        leaked_worker_heaps: LEAKED_WORKER_HEAPS.load(Ordering::Relaxed),
    }
}

pub(super) fn count_worker_request() {
    WORKER_REQUESTS.fetch_add(1, Ordering::Relaxed);
}

pub(crate) fn count_leaked_worker_heap() {
    LEAKED_WORKER_HEAPS.fetch_add(1, Ordering::Relaxed);
}

/// A private VM of a worker thread that runs a certified callback.
pub(crate) trait CallbackVm {
    /// The response of the callback to `request`. `between` runs between
    /// instruction batches and answers `false` to cancel the callback;
    /// `None` when it was cancelled or failed.
    fn serve(
        &mut self,
        request: ParsedHttpRequest,
        remote: &str,
        between: &mut dyn FnMut() -> bool,
    ) -> Option<ResponseParts>;
}

/// Starts the private VM of a worker from the owner's certified snapshot.
pub(crate) trait CallbackFactory: Send + Sync + fmt::Debug {
    fn start(&self) -> Option<Box<dyn CallbackVm>>;
}

/// The owner's answer to a request a worker handed it.
pub(super) struct Reply {
    tx: Sender<ResponseParts>,
    waker: Arc<Waker>,
}

impl Reply {
    pub(super) fn new(tx: Sender<ResponseParts>, waker: Arc<Waker>) -> Self {
        Self { tx, waker }
    }

    pub(super) fn send(self, parts: ResponseParts) {
        OWNER_REQUESTS.fetch_add(1, Ordering::Relaxed);
        let _ = self.tx.send(parts);
    }
}

impl fmt::Debug for Reply {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Reply")
    }
}

impl Drop for Reply {
    // A reply dropped unsent closes its connection; the worker must hear of it.
    fn drop(&mut self) {
        self.waker.wake();
    }
}

pub(super) struct OwnerRequest {
    pub(super) parsed: ParsedHttpRequest,
    pub(super) remote: String,
    pub(super) reply: Reply,
}

/// What the threads of one listener share.
pub(super) struct Shared {
    stopping: AtomicBool,
    aborted: AtomicBool,
    deadline: OnceLock<Instant>,
    grace: Duration,
    pub(super) live: AtomicUsize,
    /// Requests handed to the owner and not answered yet.
    pub(super) owner_waiting: AtomicUsize,
    pub(super) inbox: SyncSender<OwnerRequest>,
    callbacks: Mutex<Option<Arc<dyn CallbackFactory>>>,
    generation: AtomicU64,
    pub(super) loads: Vec<AtomicUsize>,
}

impl Shared {
    pub(super) fn stopping(&self) -> bool {
        self.stopping.load(Ordering::Acquire)
    }

    /// Whether the grace period of a stop has run out.
    pub(super) fn expired(&self, now: Instant) -> bool {
        self.aborted.load(Ordering::Acquire) || self.deadline.get().is_some_and(|d| now >= *d)
    }

    pub(super) fn generation(&self) -> u64 {
        self.generation.load(Ordering::Acquire)
    }

    pub(super) fn callbacks(&self) -> Option<Arc<dyn CallbackFactory>> {
        self.callbacks.lock().ok().and_then(|slot| slot.clone())
    }
}

/// A listening server: its threads and the owner's end of its inbox.
pub(crate) struct HttpServer {
    shared: Arc<Shared>,
    inbox: Option<Receiver<OwnerRequest>>,
    wakers: Vec<Arc<Waker>>,
    threads: Vec<JoinHandle<()>>,
    pub(super) local: SocketAddr,
}

impl HttpServer {
    /// Starts the threads of `listener`; `callbacks` runs requests on the
    /// workers when the owner certified the server's callback.
    pub(super) fn start(
        listener: TcpListener,
        grace: Option<Duration>,
        callbacks: Option<Arc<dyn CallbackFactory>>,
    ) -> io::Result<Self> {
        listener.set_nonblocking(true)?;
        let local = listener.local_addr()?;
        let workers = thread::available_parallelism().map_or(1, |n| n.get().min(MAX_WORKERS));
        let (inbox_tx, inbox_rx) = mpsc::sync_channel(INBOX_CAPACITY);
        let shared = Arc::new(Shared {
            stopping: AtomicBool::new(false),
            aborted: AtomicBool::new(false),
            deadline: OnceLock::new(),
            grace: grace.unwrap_or(DEFAULT_GRACE),
            live: AtomicUsize::new(0),
            owner_waiting: AtomicUsize::new(0),
            inbox: inbox_tx,
            callbacks: Mutex::new(callbacks),
            generation: AtomicU64::new(0),
            loads: (0..workers).map(|_| AtomicUsize::new(0)).collect(),
        });
        let mut server = Self {
            shared: Arc::clone(&shared),
            inbox: Some(inbox_rx),
            wakers: Vec::new(),
            threads: Vec::new(),
            local,
        };
        let mut conn_txs = Vec::with_capacity(workers);
        for index in 0..workers {
            let (tx, rx) = mpsc::channel();
            let waker = Arc::new(Waker::new()?);
            let worker = Worker::new(Arc::clone(&shared), index, rx, Arc::clone(&waker));
            server.spawn(format!("flick-http-worker-{index}"), move || worker.run())?;
            conn_txs.push((tx, Arc::clone(&waker)));
            server.wakers.push(waker);
        }
        let waker = Arc::new(Waker::new()?);
        let acceptor_waker = Arc::clone(&waker);
        server.spawn("flick-http-accept".to_owned(), move || {
            accept_loop(&listener, &shared, &acceptor_waker, &conn_txs);
        })?;
        server.wakers.push(waker);
        Ok(server)
    }

    fn spawn(&mut self, name: String, body: impl FnOnce() + Send + 'static) -> io::Result<()> {
        LIVE_THREADS.fetch_add(1, Ordering::Relaxed);
        let spawned = thread::Builder::new().name(name).spawn(move || {
            body();
            LIVE_THREADS.fetch_sub(1, Ordering::Relaxed);
        });
        match spawned {
            Ok(handle) => {
                self.threads.push(handle);
                Ok(())
            }
            Err(err) => {
                LIVE_THREADS.fetch_sub(1, Ordering::Relaxed);
                self.finish();
                Err(err)
            }
        }
    }

    /// The next request the workers handed to the owner, if any.
    pub(super) fn next_request(&self) -> Option<OwnerRequest> {
        self.inbox.as_ref()?.try_recv().ok()
    }

    pub(super) fn answered(&self) {
        self.shared.owner_waiting.fetch_sub(1, Ordering::AcqRel);
    }

    /// Stops accepting and reading new requests; the grace period starts
    /// with the first call.
    pub(super) fn stop(&self) {
        let _ = self.shared.deadline.set(Instant::now() + self.shared.grace);
        self.shared.stopping.store(true, Ordering::Release);
        self.wake_all();
    }

    /// Whether requests the owner took still run within the grace period.
    pub(super) fn draining(&self) -> bool {
        self.shared.owner_waiting.load(Ordering::Acquire) > 0
            && !self.shared.expired(Instant::now())
    }

    /// Hands every new request to the owner from now on: the callback the
    /// workers run is not the one the server serves anymore.
    pub(super) fn decertify(&self) {
        if let Ok(mut slot) = self.shared.callbacks.lock() {
            *slot = None;
        }
        self.shared.generation.fetch_add(1, Ordering::AcqRel);
        self.wake_all();
    }

    fn wake_all(&self) {
        for waker in &self.wakers {
            waker.wake();
        }
    }

    /// Drops the requests the owner did not take, so their connections
    /// close, and waits for the threads: workers finish what they run until
    /// the grace period ends and cancel the rest.
    pub(super) fn finish(&mut self) {
        self.stop();
        drop(self.inbox.take());
        self.wake_all();
        for handle in self.threads.drain(..) {
            let _ = handle.join();
        }
    }
}

impl fmt::Debug for HttpServer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HttpServer")
            .field("local", &self.local)
            .finish_non_exhaustive()
    }
}

impl Drop for HttpServer {
    // A server the program did not close, as after a fault, gets no grace.
    fn drop(&mut self) {
        if !self.threads.is_empty() {
            self.shared.aborted.store(true, Ordering::Release);
        }
        self.finish();
    }
}

fn accept_loop(
    listener: &TcpListener,
    shared: &Shared,
    waker: &Waker,
    workers: &[(Sender<NewConn>, Arc<Waker>)],
) {
    while !shared.stopping() {
        match listener.accept() {
            Ok((stream, peer)) => assign(shared, workers, stream, &peer),
            Err(err) if err.kind() == ErrorKind::WouldBlock => {
                let mut interest = Interest::new();
                interest.read.push(listener);
                wait(waker, &interest, Duration::from_millis(250));
            }
            Err(err) if err.kind() == ErrorKind::Interrupted => {}
            // Out of descriptors and the like: let connections close first.
            Err(_) => thread::sleep(Duration::from_millis(10)),
        }
    }
}

/// Assigns a new socket to the least loaded worker, once: a socket over the
/// connection limit is answered 503 and only drained there.
fn assign(
    shared: &Shared,
    workers: &[(Sender<NewConn>, Arc<Waker>)],
    mut stream: TcpStream,
    peer: &SocketAddr,
) {
    if stream.set_nonblocking(true).is_err() {
        return;
    }
    let _ = stream.set_nodelay(true);
    let index = (0..workers.len())
        .min_by_key(|&i| shared.loads[i].load(Ordering::Relaxed))
        .unwrap_or(0);
    let conn = if shared.live.load(Ordering::Acquire) >= MAX_CONNECTIONS {
        let _ = stream.write(SERVICE_UNAVAILABLE);
        let _ = stream.shutdown(Shutdown::Write);
        NewConn::Rejected(stream)
    } else {
        shared.live.fetch_add(1, Ordering::AcqRel);
        NewConn::Serve(stream, peer.ip().to_string())
    };
    shared.loads[index].fetch_add(1, Ordering::Relaxed);
    let (tx, waker) = &workers[index];
    if tx.send(conn).is_ok() {
        waker.wake();
    }
}
