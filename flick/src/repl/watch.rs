//! Background file watcher for `flick repl --watch`.
//!
//! Polls project source directories and `:load`ed files for edits, invokes
//! `:reload` (hot-swapping type-compatible definitions into the live VM
//! session), and emits a concise one-line status summary via a thread-safe
//! sink (typically `reedline::ExternalPrinter`) without disturbing the active
//! input line.

use std::collections::BTreeMap;
use std::fs;
use std::hash::{DefaultHasher, Hasher};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant, SystemTime};

use flick_core::diagnostics::Diagnostic;
use flick_core::repl::{DependentPhrase, IncompatibleDef, ProjectRevision};
use reedline::ExternalPrinter;
use serde_json::{Value, json};

use super::engine::{ReloadMode, ReloadOutcome, WatchReloadHandle};
use super::watch_trace;

/// Default poll interval for `--watch`. One poll stats and hashes every
/// watched file: about 12 µs for a three-module project and about 1 ms for
/// the 195 files (1.1 MB) of `packages/std` in a release build.
const POLL_INTERVAL: Duration = Duration::from_millis(40);

/// How often reedline prints what the watcher sent while the prompt waits;
/// its default is 100 ms. An idle tick only drains an empty channel.
pub(super) const PRINTER_POLL: Duration = Duration::from_millis(20);

/// Quiet settle window after detecting a change so multi-write saves finish.
const SETTLE_WINDOW: Duration = Duration::from_millis(120);

/// Thread-safe callback delivering watch status lines to the terminal
/// (typically `reedline::ExternalPrinter::print`) or a test collector.
pub type WatchPrinter = Arc<dyn Fn(String) + Send + Sync>;

/// How an accepted reload updated the live REPL session.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReloadKind {
    /// Compatible definitions were hot-swapped in place.
    HotSwap,
    /// A full reload rebuilt the session and replayed declarations.
    FullReload,
}

/// Structured event published by [`ReplWatcher`] when a watched change
/// produces a new accepted revision, an incompatible edit, or a reload error.
///
/// Unchanged saves (`ReloadOutcome::Unchanged`) and duplicate already-reported
/// compile errors produce `None` from [`WatchEvent::from_outcome`] and publish
/// zero events.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WatchEvent {
    /// A reload committed a new accepted project revision.
    Accepted {
        revision: ProjectRevision,
        kind: ReloadKind,
        #[allow(dead_code)]
        changed_modules: Vec<String>,
        #[allow(dead_code)]
        reused_modules: Vec<String>,
        summary: String,
        notices: Vec<String>,
    },
    /// One or more definitions changed incompatibly; the previously accepted
    /// revision stays active until a full reload is confirmed.
    Incompatible {
        incompatible: Vec<IncompatibleDef>,
        #[allow(dead_code)]
        dependent_phrases: Vec<DependentPhrase>,
        report: String,
    },
    /// Reload failed (compile, lowering, or VM initialization error); the
    /// previously accepted revision stays active.
    Error {
        #[allow(dead_code)]
        diagnostics: Vec<Diagnostic>,
        message: String,
    },
}

impl WatchEvent {
    /// Converts a [`ReloadOutcome`] into a publishable [`WatchEvent`].
    ///
    /// Returns `None` for unchanged saves and duplicate already-reported errors
    /// so neither the terminal sink nor structured consumers receive noise.
    #[must_use]
    pub fn from_outcome(outcome: ReloadOutcome) -> Option<Self> {
        match outcome {
            ReloadOutcome::Unchanged => None,
            ReloadOutcome::HotSwapped {
                revision,
                changed_modules,
                reused_modules,
                summary,
            } => Some(Self::Accepted {
                revision,
                kind: ReloadKind::HotSwap,
                changed_modules,
                reused_modules,
                summary,
                notices: Vec::new(),
            }),
            ReloadOutcome::FullReloaded {
                revision,
                changed_modules,
                reused_modules,
                summary,
                notices,
            } => Some(Self::Accepted {
                revision,
                kind: ReloadKind::FullReload,
                changed_modules,
                reused_modules,
                summary,
                notices,
            }),
            ReloadOutcome::NeedsConfirmation {
                incompatible,
                dependent_phrases,
                report,
            } => Some(Self::Incompatible {
                incompatible,
                dependent_phrases,
                report,
            }),
            ReloadOutcome::Error {
                diagnostics,
                message,
                already_reported,
            } => (!already_reported).then_some(Self::Error {
                diagnostics,
                message,
            }),
        }
    }
}

/// Thread-safe callback receiving structured [`WatchEvent`]s from [`ReplWatcher`].
pub type WatchEventSink = Arc<dyn Fn(WatchEvent) + Send + Sync>;

/// Shared dynamic list of watched roots and files updated after `:load`.
pub type WatchPathList = Arc<Mutex<Vec<PathBuf>>>;

/// Creates a [`WatchPrinter`] backed by `reedline::ExternalPrinter` so watch
/// notices print cleanly above the active prompt without breaking user input.
#[must_use]
pub fn external_printer_sink(printer: &ExternalPrinter<String>) -> WatchPrinter {
    let sender = printer.sender();
    Arc::new(move |line| {
        let _ = sender.send(line);
    })
}

/// Combines the discovered project root (if any) and tracked `:load`ed file
/// paths into a deduplicated list of roots for [`ReplWatcher`].
#[must_use]
pub fn build_watch_roots(project_root: Option<&Path>, tracked: Vec<PathBuf>) -> Vec<PathBuf> {
    let mut roots = Vec::new();
    if let Some(root) = project_root {
        roots.push(root.to_path_buf());
    }
    for path in tracked {
        if !roots.contains(&path) {
            roots.push(path);
        }
    }
    roots
}

/// Running background watcher thread that stops cleanly on [`Drop`].
pub struct ReplWatcher {
    stop: Arc<AtomicBool>,
    paths: WatchPathList,
    handle: Option<JoinHandle<()>>,
}

impl ReplWatcher {
    /// Spawns a watcher thread over `initial_roots`, triggering `reload` on any
    /// file modification, bumping `session_epoch` after successful reloads, and
    /// printing one-line summaries through `printer`.
    pub fn spawn(
        initial_roots: Vec<PathBuf>,
        reload: WatchReloadHandle,
        session_epoch: Arc<AtomicU64>,
        printer: WatchPrinter,
    ) -> Self {
        Self::spawn_with_listener(initial_roots, reload, session_epoch, printer, None)
    }

    /// Like [`Self::spawn`], optionally forwarding structured [`WatchEvent`]s
    /// to `on_event`.
    pub fn spawn_with_listener(
        initial_roots: Vec<PathBuf>,
        reload: WatchReloadHandle,
        session_epoch: Arc<AtomicU64>,
        printer: WatchPrinter,
        on_event: Option<WatchEventSink>,
    ) -> Self {
        Self::spawn_with_timings_and_listener(
            initial_roots,
            reload,
            session_epoch,
            printer,
            on_event,
            POLL_INTERVAL,
            SETTLE_WINDOW,
        )
    }

    #[cfg(test)]
    pub(crate) fn spawn_with_timings(
        initial_roots: Vec<PathBuf>,
        reload: WatchReloadHandle,
        session_epoch: Arc<AtomicU64>,
        printer: WatchPrinter,
        poll_interval: Duration,
        settle_window: Duration,
    ) -> Self {
        Self::spawn_with_timings_and_listener(
            initial_roots,
            reload,
            session_epoch,
            printer,
            None,
            poll_interval,
            settle_window,
        )
    }

    pub(crate) fn spawn_with_timings_and_listener(
        initial_roots: Vec<PathBuf>,
        reload: WatchReloadHandle,
        session_epoch: Arc<AtomicU64>,
        printer: WatchPrinter,
        on_event: Option<WatchEventSink>,
        poll_interval: Duration,
        settle_window: Duration,
    ) -> Self {
        let stop = Arc::new(AtomicBool::new(false));
        let paths: WatchPathList = Arc::new(Mutex::new(initial_roots));
        let initial_baseline = snapshot_paths(&paths);
        let thread_stop = Arc::clone(&stop);
        let thread_paths = Arc::clone(&paths);
        let handle = thread::Builder::new()
            .name("flick-repl-watch".to_owned())
            .spawn(move || {
                watch_loop(
                    &thread_stop,
                    &thread_paths,
                    initial_baseline,
                    &reload,
                    &session_epoch,
                    &printer,
                    on_event.as_ref(),
                    poll_interval,
                    settle_window,
                );
            })
            .ok();
        Self {
            stop,
            paths,
            handle,
        }
    }

    /// Updates the watched paths (for example after `:load <file>`).
    pub fn set_paths(&self, next: Vec<PathBuf>) {
        if let Ok(mut guard) = self.paths.lock() {
            *guard = next;
        }
    }
}

impl Drop for ReplWatcher {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Release);
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
        }
    }
}

type Snapshot = BTreeMap<PathBuf, (u64, SystemTime, u64)>;

#[expect(clippy::too_many_arguments, reason = "background watcher poll loop")]
fn watch_loop(
    stop: &AtomicBool,
    paths: &WatchPathList,
    mut baseline: Snapshot,
    reload: &WatchReloadHandle,
    session_epoch: &AtomicU64,
    printer: &WatchPrinter,
    on_event: Option<&WatchEventSink>,
    poll_interval: Duration,
    settle_window: Duration,
) {
    while !stop.load(Ordering::Acquire) {
        thread::sleep(poll_interval);
        if stop.load(Ordering::Acquire) {
            break;
        }
        let current = snapshot_paths(paths);
        if current == baseline {
            continue;
        }
        let detected = Instant::now();
        watch_trace::emit("detected", || Value::Null);
        // Wait for rapid editor saves to settle.
        let settled = wait_until_settled(stop, paths, current, settle_window);
        if stop.load(Ordering::Acquire) {
            break;
        }
        watch_trace::phase("debounce", detected, || Value::Null);
        baseline = settled;
        let outcome = reload(ReloadMode::HotSwap);
        watch_trace::emit("reloaded", || json!({ "outcome": outcome_name(&outcome) }));
        let Some(event) = WatchEvent::from_outcome(outcome) else {
            continue;
        };
        publish_watch_event(event, session_epoch, printer, on_event);
        watch_trace::emit("printed", || Value::Null);
    }
}

const fn outcome_name(outcome: &ReloadOutcome) -> &'static str {
    match outcome {
        ReloadOutcome::Unchanged => "unchanged",
        ReloadOutcome::HotSwapped { .. } => "hot-swapped",
        ReloadOutcome::FullReloaded { .. } => "full-reloaded",
        ReloadOutcome::NeedsConfirmation { .. } => "needs-confirmation",
        ReloadOutcome::Error { .. } => "error",
    }
}

fn publish_watch_event(
    event: WatchEvent,
    session_epoch: &AtomicU64,
    printer: &WatchPrinter,
    on_event: Option<&WatchEventSink>,
) {
    match &event {
        WatchEvent::Accepted {
            revision,
            kind,
            summary,
            notices,
            ..
        } => {
            let _ = (revision, kind);
            for note in notices {
                printer(note.clone());
            }
            printer(format!("[watch] {summary}"));
            session_epoch.fetch_add(1, Ordering::Release);
        }
        WatchEvent::Incompatible {
            incompatible,
            report,
            ..
        } => {
            let detail = if incompatible.is_empty() {
                report
                    .lines()
                    .next()
                    .unwrap_or("incompatible change")
                    .to_owned()
            } else {
                let names: Vec<String> = incompatible
                    .iter()
                    .map(|d| format!("{}.{}", d.module, d.name))
                    .collect();
                format!(
                    "cannot hot-swap incompatible change(s): {}",
                    names.join(", ")
                )
            };
            printer(format!(
                "[watch] {detail} — run `:reload` to review or `:reload!` for full reload"
            ));
        }
        WatchEvent::Error { message, .. } => {
            printer(format!(
                "[watch] reload failed (kept previous version):\n{message}"
            ));
        }
    }
    if let Some(sink) = on_event {
        sink(event);
    }
}

fn wait_until_settled(
    stop: &AtomicBool,
    paths: &WatchPathList,
    mut latest: Snapshot,
    settle_window: Duration,
) -> Snapshot {
    for _ in 0..8 {
        if stop.load(Ordering::Acquire) {
            break;
        }
        thread::sleep(settle_window);
        let next = snapshot_paths(paths);
        if next == latest {
            return next;
        }
        latest = next;
    }
    latest
}

fn snapshot_paths(paths: &WatchPathList) -> Snapshot {
    let roots = paths.lock().map_or_else(|_| Vec::new(), |g| g.clone());
    let mut out = BTreeMap::new();
    for root in &roots {
        collect_entries(root, &mut out);
    }
    out
}

fn collect_entries(path: &Path, out: &mut Snapshot) {
    let Ok(meta) = fs::metadata(path) else {
        return;
    };
    if meta.is_file() {
        let is_watched_file = path
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("fl"))
            || path
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n == "flick.toml");
        if is_watched_file {
            let mtime = meta.modified().unwrap_or(SystemTime::UNIX_EPOCH);
            let hash = hash_file_contents(path);
            out.insert(path.to_path_buf(), (meta.len(), mtime, hash));
        }
        return;
    }
    if !meta.is_dir() {
        return;
    }
    let Ok(entries) = fs::read_dir(path) else {
        return;
    };
    for entry in entries.flatten() {
        let child = entry.path();
        let name = child.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if name.starts_with('.') || name == "target" || name == "dist" {
            continue;
        }
        collect_entries(&child, out);
    }
}

fn hash_file_contents(path: &Path) -> u64 {
    let Ok(bytes) = fs::read(path) else {
        return 0;
    };
    let mut hasher = DefaultHasher::new();
    hasher.write(&bytes);
    hasher.finish()
}

#[cfg(test)]
#[path = "watch_tests.rs"]
mod tests;
