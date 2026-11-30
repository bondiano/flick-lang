//! Background file watcher for `flick repl --watch`.
//!
//! Polls project source directories and `:load`ed files for edits, invokes
//! `:reload` (hot-swapping type-compatible definitions into the live VM
//! session), and emits a concise one-line status summary via a thread-safe
//! sink (typically `reedline::ExternalPrinter`) without disturbing the active
//! input line.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, SystemTime};

use reedline::ExternalPrinter;

use super::engine::{ReloadMode, ReloadOutcome, WatchReloadHandle};

/// Default poll interval for `--watch`.
const POLL_INTERVAL: Duration = Duration::from_millis(80);

/// Quiet settle window after detecting a change so multi-write saves finish.
const SETTLE_WINDOW: Duration = Duration::from_millis(120);

/// Thread-safe callback delivering watch status lines to the terminal
/// (typically `reedline::ExternalPrinter::print`) or a test collector.
pub type WatchPrinter = Arc<dyn Fn(String) + Send + Sync>;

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
        Self::spawn_with_timings(
            initial_roots,
            reload,
            session_epoch,
            printer,
            POLL_INTERVAL,
            SETTLE_WINDOW,
        )
    }

    pub(crate) fn spawn_with_timings(
        initial_roots: Vec<PathBuf>,
        reload: WatchReloadHandle,
        session_epoch: Arc<AtomicU64>,
        printer: WatchPrinter,
        poll_interval: Duration,
        settle_window: Duration,
    ) -> Self {
        let stop = Arc::new(AtomicBool::new(false));
        let paths: WatchPathList = Arc::new(Mutex::new(initial_roots));
        let thread_stop = Arc::clone(&stop);
        let thread_paths = Arc::clone(&paths);
        let handle = thread::Builder::new()
            .name("flick-repl-watch".to_owned())
            .spawn(move || {
                watch_loop(
                    &thread_stop,
                    &thread_paths,
                    &reload,
                    &session_epoch,
                    &printer,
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

fn watch_loop(
    stop: &AtomicBool,
    paths: &WatchPathList,
    reload: &WatchReloadHandle,
    session_epoch: &AtomicU64,
    printer: &WatchPrinter,
    poll_interval: Duration,
    settle_window: Duration,
) {
    let mut baseline = snapshot_paths(paths);
    while !stop.load(Ordering::Acquire) {
        thread::sleep(poll_interval);
        if stop.load(Ordering::Acquire) {
            break;
        }
        let current = snapshot_paths(paths);
        if current == baseline {
            continue;
        }
        // Wait for rapid editor saves to settle.
        let settled = wait_until_settled(stop, paths, current, settle_window);
        if stop.load(Ordering::Acquire) {
            break;
        }
        baseline = settled;
        match reload(ReloadMode::HotSwap) {
            ReloadOutcome::Unchanged => {}
            ReloadOutcome::HotSwapped { summary } => {
                session_epoch.fetch_add(1, Ordering::Release);
                printer(format!("[watch] {summary}"));
            }
            ReloadOutcome::FullReloaded { summary, notices } => {
                session_epoch.fetch_add(1, Ordering::Release);
                for note in notices {
                    printer(note);
                }
                printer(format!("[watch] {summary}"));
            }
            ReloadOutcome::NeedsConfirmation { report } => {
                let first = report.lines().next().unwrap_or("incompatible change");
                printer(format!(
                    "[watch] {first} — run `:reload` to review or `:reload!` for full reload"
                ));
            }
            ReloadOutcome::Error {
                message,
                already_reported,
            } => {
                if !already_reported {
                    printer(format!(
                        "[watch] reload failed (kept previous version):\n{message}"
                    ));
                }
            }
        }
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
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in &bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    h
}

#[cfg(test)]
#[path = "watch_tests.rs"]
mod tests;
