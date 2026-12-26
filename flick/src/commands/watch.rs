//! What `--watch` and `dev` follow: the files of a project, a snapshot of
//! their state, and the wait for the next change.
//!
//! The snapshot alone decides whether something changed. A notification of
//! the file system only says when to look, so one that is lost, late or
//! about another file costs time and never a wrong build.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::mpsc::{Receiver, RecvTimeoutError, sync_channel};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant, SystemTime};
use std::{fs, mem, thread};

use flick_core::project::{self, Project};
use flick_core::source::SourceMap;
use notify::event::{AccessKind, AccessMode};
use notify::{Event, EventKind, RecommendedWatcher, RecursiveMode, Watcher as _};

use crate::args::GlobalArguments;
use crate::sources::FsHost;

/// How often a waiting loop looks at signals and at its child, and how often
/// it walks the tree while nothing announces changes.
const TICK: Duration = Duration::from_millis(200);

/// How often it walks the tree once a notification announced a change, in
/// case a later one is lost.
const RECHECK: Duration = Duration::from_secs(2);

/// The pause between two snapshots that must agree, without notifications.
const PAUSE: Duration = Duration::from_millis(50);

/// The time without a notification after which a save counts as written.
const QUIET: Duration = Duration::from_millis(10);

/// The source and test roots and the configuration of the project; `None`
/// while its configuration does not load.
fn project_roots(global: &GlobalArguments, proofs: bool) -> Option<Vec<PathBuf>> {
    let host = FsHost::new();
    let explicit = global.project.as_deref().map(Path::new);
    let project = project::discover(&host, &mut SourceMap::default(), &host.cwd, explicit)
        .ok()
        .flatten()?;
    let mut roots = watched_roots(&project);
    let proof_root = project.proof_root();
    if proofs && proof_root.is_dir() {
        roots.push(proof_root);
    }
    Some(roots)
}

/// What a watch of `project` follows: its roots, its configuration and the
/// libraries it depends on by path.
pub fn watched_roots(project: &Project) -> Vec<PathBuf> {
    // shortcut: only direct path dependencies are watched, add theirs when a workspace nests libraries
    let libraries = project
        .config
        .dependencies
        .iter()
        .filter_map(|d| Some(project::normalize(&project.root.join(d.path()?))));
    [
        project.source_root(),
        project.test_root(),
        project.root.join(project::CONFIG_FILE),
    ]
    .into_iter()
    .chain(libraries)
    .collect()
}

/// Per-path filesystem state, independent of the newest timestamp in the tree.
#[derive(Debug, PartialEq, Eq)]
pub struct WatchSnapshot(Vec<WatchedPath>);

#[derive(Debug, PartialEq, Eq)]
struct WatchedPath {
    path: PathBuf,
    modified: Option<SystemTime>,
    size: u64,
    directory: bool,
}

/// Captures changes, additions and removals even when another file is future-dated.
pub(super) fn watch_snapshot(paths: &[PathBuf]) -> WatchSnapshot {
    fn capture(path: &Path, out: &mut Vec<WatchedPath>) {
        let Ok(meta) = fs::metadata(path) else {
            return;
        };
        let directory = meta.is_dir();
        // Vite writes these beside the source on the first page load.
        // Watching their creation would restart the server during the first RPC.
        if !directory && path.as_os_str().as_encoded_bytes().ends_with(b".d.fl.ts") {
            return;
        }
        // Children already record membership. Directory metadata also changes
        // when an ignored declaration is added or removed.
        out.push(WatchedPath {
            path: path.to_path_buf(),
            modified: if directory {
                None
            } else {
                meta.modified().ok()
            },
            size: if directory { 0 } else { meta.len() },
            directory,
        });
        if directory && let Ok(entries) = fs::read_dir(path) {
            for entry in entries.flatten() {
                capture(&entry.path(), out);
            }
        }
    }
    let mut out = Vec::new();
    for path in paths {
        capture(path, &mut out);
    }
    out.sort_unstable_by(|a, b| a.path.cmp(&b.path));
    WatchSnapshot(out)
}

/// The snapshot once two in a row agree: a save that truncates a file and
/// then writes it is one change, not a build of each state. A file that
/// keeps changing (a log in a watched directory) ends the wait after about
/// a second, with the latest snapshot.
pub(super) fn settle(paths: &[PathBuf], mut pause: impl FnMut()) -> WatchSnapshot {
    let mut last = watch_snapshot(paths);
    for _ in 0..20 {
        pause();
        let now = watch_snapshot(paths);
        if now == last {
            break;
        }
        last = now;
    }
    last
}

/// Notifications that something in the followed directories changed. The
/// channel holds one, so a burst is one wake and nothing queues up.
struct Hints {
    woken: Receiver<()>,
    /// `None` in a test that sends the notifications itself.
    source: Option<RecommendedWatcher>,
    followed: BTreeMap<PathBuf, RecursiveMode>,
    /// The paths whose changes count, by each name the system may use.
    wanted: Arc<Mutex<Vec<PathBuf>>>,
}

impl Hints {
    fn new() -> Option<Self> {
        let (wake, woken) = sync_channel(1);
        let wanted = Arc::<Mutex<Vec<PathBuf>>>::default();
        let about = Arc::clone(&wanted);
        let source = notify::recommended_watcher(move |event: notify::Result<Event>| {
            // an error may stand for lost events: only a walk can tell
            if event.is_ok_and(|e| !concerns(&e, &about)) {
                return;
            }
            let _ = wake.try_send(());
        })
        .ok()?;
        Some(Self {
            woken,
            source: Some(source),
            followed: BTreeMap::new(),
            wanted,
        })
    }

    /// Follows `roots` and nothing else; `Err` when the system refuses, such
    /// as at its limit of watches.
    fn follow(&mut self, roots: &[PathBuf]) -> notify::Result<()> {
        let Some(source) = &mut self.source else {
            return Ok(());
        };
        let real = roots.iter().filter_map(|r| r.canonicalize().ok());
        let names = roots.iter().cloned().chain(real).collect();
        *self.wanted.lock().unwrap_or_else(PoisonError::into_inner) = names;
        let mut places = BTreeMap::new();
        for root in roots {
            if root.is_dir() {
                places.insert(root.clone(), RecursiveMode::Recursive);
            } else if let Some(parent) = root.parent().filter(|p| p.is_dir()) {
                // an editor replaces a file by renaming another over it, and a
                // missing root may appear: both are changes of the directory
                places
                    .entry(parent.to_path_buf())
                    .or_insert(RecursiveMode::NonRecursive);
            }
        }
        for gone in self.followed.keys().filter(|p| !places.contains_key(*p)) {
            let _ = source.unwatch(gone);
        }
        for (path, mode) in &places {
            if self.followed.get(path) != Some(mode) {
                source.watch(path, *mode)?;
            }
        }
        self.followed = places;
        Ok(())
    }
}

/// Whether an event may be a change of a wanted path.
fn concerns(event: &Event, wanted: &Mutex<Vec<PathBuf>>) -> bool {
    let read = match event.kind {
        // walking and compiling the tree opens its files: those events would
        // wake the loop for ever
        EventKind::Access(kind) => kind != AccessKind::Close(AccessMode::Write),
        _ => false,
    };
    let wanted = wanted.lock().unwrap_or_else(PoisonError::into_inner);
    // a file beside `flick.toml`, such as the log of this command, may change
    // all the time
    let ours = |path: &PathBuf| wanted.iter().any(|w| path.starts_with(w));
    !read && (event.need_rescan() || event.paths.is_empty() || event.paths.iter().any(ours))
}

/// Waits for the changes of a project's files.
pub struct Watcher<'a> {
    /// The roots now; `None` while the configuration does not load.
    find: Box<dyn Fn() -> Option<Vec<PathBuf>> + 'a>,
    roots: Vec<PathBuf>,
    hints: Option<Hints>,
    /// A notification came that no walk has answered.
    hinted: bool,
    /// The last change came with a notification. Until one does, as on a
    /// network drive that sends none, the tree is walked at every tick.
    announced: bool,
    /// The last walk; `None` when the next look must walk.
    walked: Option<Instant>,
}

impl<'a> Watcher<'a> {
    /// Follows the project of `global`, with its proofs when `proofs`; the
    /// working directory while there is none.
    pub fn of_project(global: &'a GlobalArguments, proofs: bool) -> Self {
        Self::new(
            move || project_roots(global, proofs),
            vec![FsHost::new().cwd],
        )
    }

    /// Follows the roots `find` gives, looked up again after every change,
    /// and `roots` until it gives some.
    pub fn new(find: impl Fn() -> Option<Vec<PathBuf>> + 'a, roots: Vec<PathBuf>) -> Self {
        Self::with_hints(find, roots, Hints::new())
    }

    fn with_hints(
        find: impl Fn() -> Option<Vec<PathBuf>> + 'a,
        roots: Vec<PathBuf>,
        hints: Option<Hints>,
    ) -> Self {
        Self {
            find: Box::new(find),
            roots,
            hints,
            hinted: false,
            announced: false,
            walked: None,
        }
    }

    /// Follows the notifications `woken` receives, which nothing else sends.
    #[cfg(test)]
    pub(super) fn hinted_by(roots: Vec<PathBuf>, woken: Receiver<()>) -> Self {
        let hints = Hints {
            woken,
            source: None,
            followed: BTreeMap::new(),
            wanted: Arc::default(),
        };
        Self::with_hints(|| None, roots, Some(hints))
    }

    /// Whether the last change came with a notification.
    #[cfg(test)]
    pub(super) fn announced(&self) -> bool {
        self.announced
    }

    /// Whether a notification comes in time.
    #[cfg(test)]
    pub(super) fn woken_within(&self, time: Duration) -> bool {
        (self.hints.as_ref()).is_some_and(|h| h.woken.recv_timeout(time).is_ok())
    }

    /// The state of the files once a save in progress has ended.
    pub fn settled(&mut self) -> WatchSnapshot {
        let mut found = (self.find)();
        loop {
            if let Some(roots) = found {
                self.roots = roots;
            }
            let snapshot = self.settled_roots();
            // the save may have been of the configuration that gave the roots
            found = (self.find)();
            if found.as_ref().is_none_or(|roots| *roots == self.roots) {
                self.walked = None;
                return snapshot;
            }
        }
    }

    fn settled_roots(&mut self) -> WatchSnapshot {
        // followed before the first snapshot: no change falls between the two
        if let Some(hints) = &mut self.hints
            && hints.follow(&self.roots).is_err()
        {
            self.hints = None;
        }
        let (hints, announced) = (&self.hints, &mut self.announced);
        settle(&self.roots, || match hints {
            // the walk may have found a change before its notification came
            Some(hints) => {
                *announced = *announced || heard(&hints.woken, PAUSE);
                if *announced {
                    quiet(&hints.woken);
                }
            }
            None => thread::sleep(PAUSE),
        })
    }

    /// Whether the files differ from `seen`. The first look after
    /// [`Self::settled`] walks the tree, so a write during a build counts;
    /// later ones do on a notification, or when a walk is due.
    pub fn changed(&mut self, seen: &WatchSnapshot) -> bool {
        self.hinted |= (self.hints.as_ref()).is_some_and(|h| h.woken.try_recv().is_ok());
        let every = if self.announced { RECHECK } else { TICK };
        if !self.hinted && self.walked.is_some_and(|at| at.elapsed() < every) {
            return false;
        }
        let hinted = mem::take(&mut self.hinted);
        self.walked = Some(Instant::now());
        if watch_snapshot(&self.roots) == *seen {
            return false;
        }
        self.announced = hinted;
        if !hinted && let Some(hints) = &mut self.hints {
            // a directory that was replaced took its watch along
            hints.followed.clear();
        }
        true
    }

    /// Waits for a notification, a tick at most.
    pub fn pause(&mut self) {
        match &self.hints {
            Some(hints) => self.hinted |= heard(&hints.woken, TICK),
            None => thread::sleep(TICK),
        }
    }
}

/// Whether a notification comes within `time`, all of which passes when none
/// can come any more.
fn heard(woken: &Receiver<()>, time: Duration) -> bool {
    match woken.recv_timeout(time) {
        Ok(()) => true,
        Err(RecvTimeoutError::Timeout) => false,
        Err(RecvTimeoutError::Disconnected) => {
            thread::sleep(time);
            false
        }
    }
}

/// Waits until no notification comes for [`QUIET`], [`PAUSE`] at most.
fn quiet(woken: &Receiver<()>) {
    let end = Instant::now() + PAUSE;
    while Instant::now() < end && heard(woken, QUIET) {}
}
