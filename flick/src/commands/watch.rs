//! What `--watch` and `dev` follow: the files of a project and a snapshot of
//! their state.

use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};
use std::{fs, thread};

use flick_core::project::{self, Project};
use flick_core::source::SourceMap;

use crate::args::GlobalArguments;
use crate::sources::FsHost;

/// The source and test roots and the configuration of the project.
pub fn watched(global: &GlobalArguments) -> Vec<PathBuf> {
    let host = FsHost::new();
    let explicit = global.project.as_deref().map(Path::new);
    match project::discover(&host, &mut SourceMap::default(), &host.cwd, explicit) {
        Ok(Some(project)) => watched_roots(&project),
        _ => vec![host.cwd],
    }
}

/// Like [`watched`], also watching the project's proof root for `flick prove --watch`.
pub fn watched_with_proofs(global: &GlobalArguments) -> Vec<PathBuf> {
    let host = FsHost::new();
    let explicit = global.project.as_deref().map(Path::new);
    match project::discover(&host, &mut SourceMap::default(), &host.cwd, explicit) {
        Ok(Some(project)) => {
            let mut roots = watched_roots(&project);
            let proof_root = project.proof_root();
            if proof_root.is_dir() {
                roots.push(proof_root);
            }
            roots
        }
        _ => vec![host.cwd],
    }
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
pub fn watch_snapshot(paths: &[PathBuf]) -> WatchSnapshot {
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
pub fn settled_snapshot(paths: &[PathBuf]) -> WatchSnapshot {
    settle(paths, || thread::sleep(Duration::from_millis(50)))
}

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
