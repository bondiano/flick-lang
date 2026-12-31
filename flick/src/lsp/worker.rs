//! The analysis worker: document changes are analyzed off the message loop,
//! so a long analysis never holds up a request the editor sends meanwhile.
//!
//! A change is debounced for up to [`DEBOUNCE`], or until a request needs
//! the pending analysis. Only the last job of each
//! context in that window is analyzed. Each job carries a generation; the
//! server publishes a result only when it is still the latest one asked for
//! its context, so an old revision never overwrites newer diagnostics. A
//! newer job of a context also stops the analysis of the one before it, at
//! the next module it comes to; the modules that one did check stay in the
//! cache.

use std::collections::{HashMap, HashSet};
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::mpsc::{self, Receiver, Sender};
use std::thread;
use std::time::{Duration, Instant};

use super::machines::{Drawn, Request, draw};
use super::{Caches, Context, Snapshot, analyze};

/// How long changes to the same context are collected before analyzing.
const DEBOUNCE: Duration = Duration::from_millis(15);

/// One revision of one document to analyze, over the open buffers.
pub(super) struct Job {
    pub path: PathBuf,
    pub context: Context,
    pub docs: HashMap<PathBuf, String>,
    pub generation: u64,
    /// Set once a newer job of the context makes this one useless.
    pub stop: Arc<AtomicBool>,
}

/// An analysis of one revision.
pub(super) struct Done {
    pub path: PathBuf,
    pub context: Context,
    pub generation: u64,
    pub snapshot: Snapshot,
}

enum Task {
    Analyze(Job),
    /// Read the machines of a file.
    Draw(Request),
    /// A request is waiting for pending analysis. End this debounce window.
    Flush,
    /// Forget the cached modules of a context, or of every context.
    Clear(Option<Context>),
    /// Forget the cached modules of every context outside this set.
    Retain(HashSet<Context>),
    /// Report how many contexts are cached, for the tests to observe reuse.
    #[allow(dead_code)]
    Sync(Sender<()>),
    /// Unwinds the thread, for the tests of a worker that died.
    #[cfg(test)]
    Panic,
    Stop,
}

/// Callback invoked on the analysis worker right after a finished snapshot is queued.
pub(super) type Wake = Arc<dyn Fn() + Send + Sync>;

/// The thread that analyzes changes; drop it to let the thread end.
pub(super) struct Worker {
    tasks: Sender<Task>,
    done: Receiver<Done>,
    drawn: Receiver<Drawn>,
    /// What stops the last job of each context.
    stops: HashMap<Context, Arc<AtomicBool>>,
    #[allow(dead_code)]
    len: Arc<AtomicUsize>,
}

impl Worker {
    pub fn with_wake(wake: Option<Wake>) -> Self {
        let (tasks, received) = mpsc::channel();
        let (finished, done) = mpsc::channel();
        let (answered, drawn) = mpsc::channel();
        let len = Arc::new(AtomicUsize::new(0));
        thread::Builder::new()
            .name("flick-lsp-analysis".to_owned())
            .spawn({
                let len = len.clone();
                move || run(received, finished, answered, len, wake)
            })
            .expect("the analysis thread starts");
        Worker {
            tasks,
            done,
            drawn,
            stops: HashMap::new(),
            len,
        }
    }

    /// Queues a revision; the worker analyzes the last one queued per context.
    pub fn submit(&mut self, job: Job) {
        let stop = Arc::clone(&job.stop);
        if let Some(before) = self.stops.insert(job.context.clone(), stop) {
            before.store(true, Ordering::Relaxed);
        }
        // a dead worker is noticed when `poll` finds its results disconnected
        let _ = self.tasks.send(Task::Analyze(job));
    }

    pub fn draw(&self, request: Request) {
        let _ = self.tasks.send(Task::Draw(request));
    }

    /// The machines of a file, if a request for them is done.
    pub fn drawn(&self) -> Option<Drawn> {
        self.drawn.try_recv().ok()
    }

    pub fn flush(&self) {
        let _ = self.tasks.send(Task::Flush);
    }

    /// Forgets cached modules: one context's, or all of them.
    pub fn clear(&self, context: Option<Context>) {
        let _ = self.tasks.send(Task::Clear(context));
    }

    /// Forgets the cached modules of every context outside `kept`.
    pub fn retain(&mut self, kept: HashSet<Context>) {
        self.stops.retain(|context, _| kept.contains(context));
        let _ = self.tasks.send(Task::Retain(kept));
    }

    /// A finished analysis, if one is waiting.
    pub fn try_recv(&self) -> Result<Done, mpsc::TryRecvError> {
        self.done.try_recv()
    }

    /// A finished analysis, waiting at most `timeout` for one.
    pub fn recv_timeout(&self, timeout: Duration) -> Result<Done, mpsc::RecvTimeoutError> {
        self.done.recv_timeout(timeout)
    }

    /// How many contexts the worker still caches.
    #[allow(dead_code)]
    pub fn cache_len(&self) -> usize {
        self.len.load(Ordering::Relaxed)
    }

    /// Waits until the worker has applied every queued clear, for the tests.
    #[cfg(test)]
    pub fn synchronize(&self) {
        let (ack, done) = mpsc::channel();
        let _ = self.tasks.send(Task::Sync(ack));
        let _ = done.recv_timeout(Duration::from_secs(30));
    }

    /// Makes the analysis thread panic, as a defect in the checker would.
    #[cfg(test)]
    pub fn crash(&self) {
        let _ = self.tasks.send(Task::Panic);
    }
}

impl Drop for Worker {
    fn drop(&mut self) {
        let _ = self.tasks.send(Task::Stop);
    }
}

#[allow(clippy::needless_pass_by_value)]
fn run(
    tasks: Receiver<Task>,
    done: Sender<Done>,
    drawn: Sender<Drawn>,
    len: Arc<AtomicUsize>,
    wake: Option<Wake>,
) {
    let mut caches = Caches::new();
    // submission order, so the newest buffers are the last published
    let mut queued: Vec<Job> = Vec::new();
    let mut asked: Vec<Request> = Vec::new();
    loop {
        match tasks.recv() {
            Ok(Task::Analyze(job)) => queue(&mut queued, job),
            Ok(Task::Draw(request)) => asked.push(request),
            Ok(Task::Flush) => continue,
            Ok(Task::Clear(context)) => {
                clear(&mut caches, context);
                len.store(caches.len(), Ordering::Relaxed);
                continue;
            }
            Ok(Task::Retain(kept)) => {
                caches.retain(|context, _| kept.contains(context));
                len.store(caches.len(), Ordering::Relaxed);
                continue;
            }
            Ok(Task::Sync(ack)) => {
                len.store(caches.len(), Ordering::Relaxed);
                let _ = ack.send(());
                continue;
            }
            #[cfg(test)]
            Ok(Task::Panic) => panic!("the analysis thread crashed"),
            Ok(Task::Stop) | Err(_) => return,
        }
        // collect the changes that follow closely: a burst of keystrokes is
        // one analysis of the text they end at
        let deadline = Instant::now() + DEBOUNCE;
        while asked.is_empty() {
            let left = deadline.saturating_duration_since(Instant::now());
            if left.is_zero() {
                break;
            }
            match tasks.recv_timeout(left) {
                Ok(Task::Analyze(job)) => queue(&mut queued, job),
                Ok(Task::Draw(request)) => asked.push(request),
                Ok(Task::Flush) => break,
                Ok(Task::Clear(context)) => {
                    clear(&mut caches, context);
                    len.store(caches.len(), Ordering::Relaxed);
                }
                Ok(Task::Retain(kept)) => {
                    caches.retain(|context, _| kept.contains(context));
                    len.store(caches.len(), Ordering::Relaxed);
                }
                Ok(Task::Sync(ack)) => {
                    len.store(caches.len(), Ordering::Relaxed);
                    let _ = ack.send(());
                }
                #[cfg(test)]
                Ok(Task::Panic) => panic!("the analysis thread crashed"),
                Ok(Task::Stop) | Err(mpsc::RecvTimeoutError::Disconnected) => return,
                Err(mpsc::RecvTimeoutError::Timeout) => break,
            }
        }
        for job in queued.drain(..) {
            if !matches!(job.context, Context::Builtin(_)) {
                let cache = caches.entry(job.context.clone()).or_default();
                cache.stop_by(Some(Arc::clone(&job.stop)));
            }
            let mut snapshot = analyze(&job.docs, &job.path, &mut caches);
            // what else reads the cache is not of this job
            if let Some(cache) = caches.get_mut(&job.context) {
                cache.stop_by(None);
            }
            snapshot.drop_compilation();
            len.store(caches.len(), Ordering::Relaxed);
            // a part of an analysis, or one of a text that is gone
            if job.stop.load(Ordering::Relaxed) {
                continue;
            }
            let finished = Done {
                path: job.path,
                context: job.context,
                generation: job.generation,
                snapshot,
            };
            if done.send(finished).is_err() {
                return;
            }
            if let Some(wake) = &wake {
                wake();
            }
        }
        // after the diagnostics, which are of the same text or a newer one
        for request in asked.drain(..) {
            let answer = draw(&mut caches, request);
            len.store(caches.len(), Ordering::Relaxed);
            if drawn.send(answer).is_err() {
                return;
            }
            if let Some(wake) = &wake {
                wake();
            }
        }
    }
}

/// Queues `job` last: a newer revision of a context supersedes the queued one.
fn queue(queued: &mut Vec<Job>, job: Job) {
    if let Some(index) = queued
        .iter()
        .position(|queued| queued.context == job.context)
    {
        queued.remove(index);
    }
    queued.push(job);
}

fn clear(caches: &mut Caches, context: Option<Context>) {
    match context {
        Some(context) => {
            caches.remove(&context);
        }
        None => caches.clear(),
    }
}

#[cfg(test)]
mod tests {
    use std::env;

    use super::*;

    fn job(path: &str, project: &str, generation: u64) -> Job {
        Job {
            path: PathBuf::from(path),
            context: Context::Project(PathBuf::from(project)),
            docs: HashMap::new(),
            generation,
            stop: Arc::default(),
        }
    }

    #[test]
    fn a_deferred_request_ends_the_debounce_before_the_next_edit() {
        use std::io;

        use super::super::Server;
        use serde_json::json;

        // Feed the worker a complete burst before it starts, without relying
        // on a scheduling delay shorter than the debounce.
        let mut server = Server::new(Box::new(io::sink()));
        let (tasks, received) = mpsc::channel();
        server.worker.tasks = tasks;
        let path = env::temp_dir().join("flick-lsp-debounce/A.fl");
        server
            .docs
            .insert(path.clone(), "module A exposing (..)\n".into());
        server.refresh(&path);
        let requested = server.generation;
        server.defer(json!(1), "workspace/symbol", json!({ "query": "A" }));
        // the next edit, too late to stop the analysis of this one
        let next = Job {
            context: Context::of(&server.docs, &path),
            docs: server.docs.clone(),
            path,
            generation: requested + 1,
            stop: Arc::default(),
        };
        for task in [Task::Analyze(next), Task::Stop] {
            server.worker.tasks.send(task).expect("worker connected");
        }

        let (finished, done) = mpsc::channel();
        run(received, finished, mpsc::channel().0, Arc::default(), None);
        let generations: Vec<_> = done.try_iter().map(|job| job.generation).collect();
        assert_eq!(generations, [requested]);
    }

    /// A newer job stops the one before it even when that one has begun, and
    /// the cache it worked on serves the newer one.
    #[test]
    fn a_newer_job_of_a_context_ends_the_one_before_it() {
        let (tasks, received) = mpsc::channel();
        let mut worker = Worker::with_wake(None);
        worker.tasks = tasks;
        let text = |n: u64| format!("module A exposing (x)\n\nx : Int\nlet x = {n}\n");
        let project = env::temp_dir().join("flick-lsp-superseded");
        let of = |name: &str, n: u64| {
            let path = project.join(name).join("A.fl");
            let manifest = project.join(name).join("flick.toml");
            Job {
                context: Context::Project(project.join(name)),
                docs: HashMap::from([
                    (path.clone(), text(n)),
                    (
                        manifest,
                        "schema-version = 1\n[project]\nkind = \"lib\"\nsource-dir = \".\"\n"
                            .into(),
                    ),
                ]),
                path,
                generation: n,
                stop: Arc::default(),
            }
        };
        for (name, generation) in [("one", 1), ("other", 2), ("one", 3)] {
            worker.submit(of(name, generation));
            // the worker takes each job alone
            worker.flush();
        }
        let _ = worker.tasks.send(Task::Stop);
        let (finished, done) = mpsc::channel();
        run(received, finished, mpsc::channel().0, Arc::default(), None);
        let done: Vec<_> = done.try_iter().collect();
        let generations: Vec<u64> = done.iter().map(|job| job.generation).collect();
        assert_eq!(generations, [2, 3]);
        for job in &done {
            let analysis = &job.snapshot.analysis;
            assert!(analysis.diagnostics.is_empty());
            assert_eq!(analysis.modules.len(), 1);
        }
    }

    #[test]
    fn a_sibling_edit_supersedes_the_queued_project_but_keeps_another_project() {
        let mut queued = Vec::new();
        queue(&mut queued, job("a", "project", 1));
        queue(&mut queued, job("b", "other", 1));
        queue(&mut queued, job("c", "project", 2));

        let order: Vec<_> = queued
            .iter()
            .map(|job| (job.path.to_string_lossy().into_owned(), job.generation))
            .collect();
        assert_eq!(
            order,
            [("b".to_owned(), 1), ("c".to_owned(), 2)],
            "a burst of changes analyzes the last overlay of each project once"
        );
    }
}
