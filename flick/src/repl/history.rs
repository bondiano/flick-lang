//! Per-project persistent deduplicating REPL history backed by JSON Lines.
//!
//! History lives under the user data directory keyed by a SHA-256 hash of the
//! canonical project root (or a shared global file outside projects). Corrupt
//! history files are moved aside with a warning instead of failing startup.

use std::collections::VecDeque;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::{env, fs, io, str};

use flick_core::project::CONFIG_FILE;
use reedline::{
    CommandLineSearch, History, HistoryItem, HistoryItemId, HistorySessionId, ReedlineError,
    ReedlineErrorVariants, Result as ReedlineResult, SearchDirection, SearchQuery,
};
use sha2::{Digest, Sha256};

use crate::saved;

/// Default maximum number of distinct history entries retained per file.
pub const DEFAULT_HISTORY_CAPACITY: usize = 10_000;

/// Resolves the user data directory for Flick (`FLICK_DATA_DIR`, `XDG_DATA_HOME/flick`,
/// platform default on Windows/macOS, or `$HOME/.local/share/flick`).
pub fn data_dir() -> Option<PathBuf> {
    if let Some(dir) = env::var_os("FLICK_DATA_DIR").filter(|d| !d.is_empty()) {
        return Some(PathBuf::from(dir));
    }
    if let Some(dir) = env::var_os("XDG_DATA_HOME").filter(|d| !d.is_empty()) {
        return Some(PathBuf::from(dir).join("flick"));
    }
    if cfg!(windows) {
        return env::var_os("LOCALAPPDATA")
            .or_else(|| env::var_os("APPDATA"))
            .filter(|d| !d.is_empty())
            .map(|dir| PathBuf::from(dir).join("flick"));
    }
    if cfg!(target_os = "macos") {
        return env::var_os("HOME").filter(|h| !h.is_empty()).map(|home| {
            PathBuf::from(home)
                .join("Library")
                .join("Application Support")
                .join("flick")
        });
    }
    env::var_os("HOME").filter(|h| !h.is_empty()).map(|home| {
        PathBuf::from(home)
            .join(".local")
            .join("share")
            .join("flick")
    })
}

/// Finds the nearest enclosing Flick project root containing `flick.toml`, canonicalized.
pub fn find_project_root(start: &Path) -> Option<PathBuf> {
    let mut current = if start.is_file() {
        start.parent()?.to_path_buf()
    } else {
        start.to_path_buf()
    };
    loop {
        if current.join(CONFIG_FILE).is_file() {
            return Some(fs::canonicalize(&current).unwrap_or(current));
        }
        if !current.pop() {
            return None;
        }
    }
}

/// Computes the history file path inside `base_dir` for `project_root` (or global when `None`).
pub fn history_path_in(base_dir: &Path, project_root: Option<&Path>) -> PathBuf {
    let repl_dir = base_dir.join("repl");
    let Some(root) = project_root else {
        return repl_dir.join("history-global.jsonl");
    };
    let canonical = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let hash = hash_path(&canonical);
    repl_dir.join(format!("history-{hash}.jsonl"))
}

/// Computes the default history file path for `project_root` under [`data_dir`].
pub fn history_path(project_root: Option<&Path>) -> Option<PathBuf> {
    data_dir().map(|dir| history_path_in(&dir, project_root))
}

fn hash_path(path: &Path) -> String {
    let mut hasher = Sha256::new();
    hasher.update(path.to_string_lossy().as_bytes());
    let digest = hasher.finalize();
    let mut hex = String::with_capacity(16);
    for byte in &digest[..8] {
        let _ = write!(hex, "{byte:02x}");
    }
    hex
}

/// Deduplicating, file-backed REPL history implementing [`reedline::History`].
#[derive(Debug)]
pub struct ReplHistory {
    capacity: usize,
    entries: VecDeque<String>,
    path: Option<PathBuf>,
    dirty: bool,
}

impl ReplHistory {
    /// Opens or creates a history store at `path`.
    ///
    /// If the existing file is unreadable or corrupt, it is renamed aside to a
    /// `.corrupt` sibling and a warning message is returned instead of failing.
    pub fn open(path: &Path, capacity: usize) -> (Self, Option<String>) {
        let mut history = Self {
            capacity,
            entries: VecDeque::new(),
            path: Some(path.to_path_buf()),
            dirty: false,
        };
        let bytes = match fs::read(path) {
            Ok(bytes) => bytes,
            Err(err) if err.kind() == io::ErrorKind::NotFound => return (history, None),
            Err(err) => {
                let warn = format!(
                    "warning: could not read REPL history `{}`: {err}",
                    path.display()
                );
                return (history, Some(warn));
            }
        };
        match parse_jsonl(&bytes) {
            Ok(loaded) => {
                for entry in loaded {
                    history.push_dedup(entry);
                }
                (history, None)
            }
            Err(reason) => {
                let warning = quarantine_corrupt_file(path, &reason);
                (history, Some(warning))
            }
        }
    }

    /// Creates an in-memory history store (fallback when no user data dir exists).
    pub fn in_memory(capacity: usize) -> Self {
        Self {
            capacity,
            entries: VecDeque::new(),
            path: None,
            dirty: false,
        }
    }

    /// Returns all retained entries from oldest to newest.
    #[cfg(test)]
    pub fn entries(&self) -> Vec<String> {
        self.entries.iter().cloned().collect()
    }

    fn push_dedup(&mut self, entry: String) -> Option<HistoryItemId> {
        if self.capacity == 0 || matches!(entry.trim(), "" | ":q" | ":quit") {
            return None;
        }
        if let Some(pos) = self.entries.iter().position(|existing| existing == &entry) {
            self.entries.remove(pos);
        }
        if self.entries.len() >= self.capacity {
            self.entries.pop_front();
        }
        self.entries.push_back(entry);
        self.dirty = true;
        i64::try_from(self.entries.len() - 1)
            .ok()
            .map(HistoryItemId::new)
    }

    fn item(id: Option<HistoryItemId>, command_line: String) -> HistoryItem {
        HistoryItem {
            id,
            start_timestamp: None,
            command_line,
            session_id: None,
            hostname: None,
            cwd: None,
            duration: None,
            exit_status: None,
            more_info: None,
        }
    }
}

fn parse_jsonl(bytes: &[u8]) -> Result<Vec<String>, String> {
    if bytes.contains(&0) {
        return Err("contains NUL bytes".to_owned());
    }
    let text = str::from_utf8(bytes).map_err(|err| format!("invalid UTF-8: {err}"))?;
    let mut out = Vec::new();
    for (idx, line) in text.lines().enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        let entry: String = serde_json::from_str(line)
            .map_err(|err| format!("invalid entry on line {}: {err}", idx + 1))?;
        out.push(entry);
    }
    Ok(out)
}

fn quarantine_corrupt_file(path: &Path, reason: &str) -> String {
    let backup = next_corrupt_backup_path(path);
    match fs::rename(path, &backup) {
        Ok(()) => format!(
            "warning: corrupt REPL history `{}` ({reason}); moved aside to `{}`",
            path.display(),
            backup.display()
        ),
        Err(err) => format!(
            "warning: corrupt REPL history `{}` ({reason}); failed to move aside: {err}",
            path.display()
        ),
    }
}

fn next_corrupt_backup_path(path: &Path) -> PathBuf {
    let base = path.as_os_str();
    let mut candidate = base.to_owned();
    candidate.push(".corrupt");
    let first = PathBuf::from(candidate);
    if !first.exists() {
        return first;
    }
    for n in 1u32.. {
        let mut numbered = base.to_owned();
        numbered.push(format!(".corrupt.{n}"));
        let candidate = PathBuf::from(numbered);
        if !candidate.exists() {
            return candidate;
        }
    }
    first
}

impl History for ReplHistory {
    fn save(&mut self, h: HistoryItem) -> ReedlineResult<HistoryItem> {
        let entry = h.command_line;
        let id = self.push_dedup(entry.clone());
        Ok(Self::item(id, entry))
    }

    fn load(&self, id: HistoryItemId) -> ReedlineResult<HistoryItem> {
        let idx = usize::try_from(id.0).map_err(|_| {
            ReedlineError(ReedlineErrorVariants::OtherHistoryError(
                "history id out of range",
            ))
        })?;
        let line = self.entries.get(idx).ok_or(ReedlineError(
            ReedlineErrorVariants::OtherHistoryError("history item does not exist"),
        ))?;
        Ok(Self::item(Some(id), line.clone()))
    }

    fn count(&self, query: SearchQuery) -> ReedlineResult<i64> {
        let found = self.search(query)?;
        Ok(i64::try_from(found.len()).unwrap_or(i64::MAX))
    }

    fn search(&self, query: SearchQuery) -> ReedlineResult<Vec<HistoryItem>> {
        if query.start_time.is_some() || query.end_time.is_some() {
            return Err(ReedlineError(
                ReedlineErrorVariants::HistoryFeatureUnsupported {
                    history: "ReplHistory",
                    feature: "filtering by time",
                },
            ));
        }
        if query.filter.hostname.is_some()
            || query.filter.cwd_exact.is_some()
            || query.filter.cwd_prefix.is_some()
            || query.filter.exit_successful.is_some()
        {
            return Err(ReedlineError(
                ReedlineErrorVariants::HistoryFeatureUnsupported {
                    history: "ReplHistory",
                    feature: "filtering by extra info",
                },
            ));
        }

        let len = i64::try_from(self.entries.len()).unwrap_or(i64::MAX);
        if len == 0 {
            return Ok(Vec::new());
        }
        let (start, end) = match query.direction {
            SearchDirection::Backward => (query.end_id.map(|e| e.0), query.start_id.map(|e| e.0)),
            SearchDirection::Forward => (query.start_id.map(|e| e.0), query.end_id.map(|e| e.0)),
        };
        let min_id = start.map_or(0, |id| id.saturating_add(1));
        let max_id = end.map_or(len - 1, |id| id.saturating_sub(1));
        if max_id < 0 || min_id > max_id || min_id >= len {
            return Ok(Vec::new());
        }

        let min_idx = usize::try_from(min_id.max(0)).unwrap_or(0);
        let max_idx = usize::try_from(max_id.min(len - 1)).unwrap_or(self.entries.len() - 1);
        let span = max_idx - min_idx + 1;
        let limit = query
            .limit
            .and_then(|l| usize::try_from(l).ok())
            .map_or(span, |l| l.min(span));

        let matches = |(idx, cmd): (usize, &String)| -> Option<HistoryItem> {
            let text_ok = match &query.filter.command_line {
                Some(CommandLineSearch::Prefix(p)) => cmd.starts_with(p),
                Some(CommandLineSearch::Substring(s)) => cmd.contains(s),
                Some(CommandLineSearch::Exact(e)) => cmd == e,
                None => true,
            };
            if !text_ok {
                return None;
            }
            let id = i64::try_from(idx).ok().map(HistoryItemId::new);
            Some(Self::item(id, cmd.clone()))
        };

        let slice = self.entries.iter().enumerate().skip(min_idx).take(span);
        let results = match query.direction {
            SearchDirection::Backward => slice.rev().filter_map(matches).take(limit).collect(),
            SearchDirection::Forward => slice.filter_map(matches).take(limit).collect(),
        };
        Ok(results)
    }

    fn update(
        &mut self,
        _id: HistoryItemId,
        _updater: &dyn Fn(HistoryItem) -> HistoryItem,
    ) -> ReedlineResult<()> {
        Err(ReedlineError(
            ReedlineErrorVariants::HistoryFeatureUnsupported {
                history: "ReplHistory",
                feature: "updating entries",
            },
        ))
    }

    fn clear(&mut self) -> ReedlineResult<()> {
        self.entries.clear();
        self.dirty = false;
        if let Some(path) = &self.path
            && let Err(err) = fs::remove_file(path)
            && err.kind() != io::ErrorKind::NotFound
        {
            return Err(ReedlineError(ReedlineErrorVariants::IOError(err)));
        }
        Ok(())
    }

    fn delete(&mut self, _h: HistoryItemId) -> ReedlineResult<()> {
        Err(ReedlineError(
            ReedlineErrorVariants::HistoryFeatureUnsupported {
                history: "ReplHistory",
                feature: "removing entries",
            },
        ))
    }

    fn sync(&mut self) -> io::Result<()> {
        if !self.dirty {
            return Ok(());
        }
        let Some(path) = &self.path else {
            self.dirty = false;
            return Ok(());
        };
        let mut out = String::new();
        for entry in &self.entries {
            let line = serde_json::to_string(entry).map_err(io::Error::other)?;
            out.push_str(&line);
            out.push('\n');
        }
        saved::write(path, out.as_bytes())?;
        self.dirty = false;
        Ok(())
    }

    fn session(&self) -> Option<HistorySessionId> {
        None
    }
}

impl Drop for ReplHistory {
    fn drop(&mut self) {
        let _ = self.sync();
    }
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::{env, process};

    use reedline::{CommandLineSearch, History, HistoryItem, SearchQuery};

    use super::{ReplHistory, find_project_root, history_path_in};

    static COUNTER: AtomicU64 = AtomicU64::new(0);

    fn temp_dir(label: &str) -> PathBuf {
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!("flick-repl-hist-{label}-{}-{id}", process::id()));
        fs::create_dir_all(&dir).expect("create temp dir");
        dir
    }

    fn item(line: &str) -> HistoryItem {
        HistoryItem::from_command_line(line)
    }

    #[test]
    fn per_project_isolation_and_global_fallback() {
        let base = temp_dir("iso");
        let data = base.join("data");
        let proj_a = base.join("proj-a");
        let proj_b = base.join("proj-b");
        fs::create_dir_all(&proj_a).expect("proj a");
        fs::create_dir_all(&proj_b).expect("proj b");
        fs::write(proj_a.join("flick.toml"), "").expect("manifest a");
        fs::write(proj_b.join("flick.toml"), "").expect("manifest b");

        let root_a = find_project_root(&proj_a).expect("root a");
        let root_b = find_project_root(&proj_b).expect("root b");
        let path_a = history_path_in(&data, Some(&root_a));
        let path_b = history_path_in(&data, Some(&root_b));
        let path_global = history_path_in(&data, None);

        assert_ne!(path_a, path_b);
        assert_ne!(path_a, path_global);
        assert!(path_global.ends_with("history-global.jsonl"));

        let (mut hist_a, _) = ReplHistory::open(&path_a, 100);
        hist_a.save(item("let a = 1")).expect("save a");
        hist_a.sync().expect("sync a");

        let (hist_b, _) = ReplHistory::open(&path_b, 100);
        assert!(hist_b.entries().is_empty());

        let (hist_a_reloaded, _) = ReplHistory::open(&path_a, 100);
        assert_eq!(hist_a_reloaded.entries(), ["let a = 1"]);

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn deduplicates_and_persists_multiline_entries() {
        let dir = temp_dir("dedup");
        let path = dir.join("history.jsonl");
        let multi = "let f x =\n  x + 1";

        {
            let (mut hist, warn) = ReplHistory::open(&path, 100);
            assert!(warn.is_none());
            hist.save(item("1 + 1")).expect("save 1");
            hist.save(item(multi)).expect("save multi");
            hist.save(item("1 + 1")).expect("save dup");
            hist.save(item("   ")).expect("skip blank");
            assert_eq!(hist.entries(), [multi, "1 + 1"]);
        }

        let (hist, warn) = ReplHistory::open(&path, 100);
        assert!(warn.is_none());
        assert_eq!(hist.entries(), [multi, "1 + 1"]);

        // Substring search (Ctrl-R) and prefix search (inline hints).
        let sub = hist
            .search(SearchQuery::everything(
                reedline::SearchDirection::Backward,
                None,
            ))
            .expect("all");
        assert_eq!(sub.len(), 2);
        assert_eq!(sub[0].command_line, "1 + 1");

        let mut query = SearchQuery::everything(reedline::SearchDirection::Backward, None);
        query.filter.command_line = Some(CommandLineSearch::Substring("let f".to_owned()));
        let found = hist.search(query).expect("substring search");
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].command_line, multi);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn corrupt_history_file_is_moved_aside_with_warning() {
        let dir = temp_dir("corrupt");
        let path = dir.join("history.jsonl");
        fs::write(&path, b"\xff\xfenot valid history\x00").expect("write corrupt");

        let (mut hist, warn) = ReplHistory::open(&path, 100);
        assert!(
            warn.as_deref()
                .is_some_and(|w| w.contains("corrupt") && w.contains(".corrupt")),
            "expected corrupt-file warning, got {warn:?}"
        );
        assert!(hist.entries().is_empty());
        assert!(!path.exists(), "original corrupt file should be moved");
        assert!(
            dir.join("history.jsonl.corrupt").exists(),
            "backup file should exist"
        );

        // Fresh entries write cleanly to the original path after quarantine.
        hist.save(item("42")).expect("save after recovery");
        hist.sync().expect("sync after recovery");
        let (reloaded, warn2) = ReplHistory::open(&path, 100);
        assert!(warn2.is_none());
        assert_eq!(reloaded.entries(), ["42"]);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn skips_persisting_quit_commands() {
        let dir = temp_dir("skip-quit");
        let path = dir.join("history.jsonl");

        {
            let (mut hist, warn) = ReplHistory::open(&path, 100);
            assert!(warn.is_none());
            hist.save(item("let x = 1")).expect("save let");
            hist.save(item(":q")).expect("skip :q");
            hist.save(item(":quit")).expect("skip :quit");
            hist.save(item("  :q  ")).expect("skip padded :q");
            assert_eq!(hist.entries(), ["let x = 1"]);
        }

        let (reloaded, warn) = ReplHistory::open(&path, 100);
        assert!(warn.is_none());
        assert_eq!(reloaded.entries(), ["let x = 1"]);

        let _ = fs::remove_dir_all(&dir);
    }
}
