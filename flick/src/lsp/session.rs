//! The language server in this process, for a client that asks one question
//! at a time and does not say when files change. Requests go through
//! [`Server::request`], as an editor's do, against the text the kept
//! analysis read, so an answer never mixes two states of a file.

use std::collections::hash_map::DefaultHasher;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs;
use std::hash::{Hash, Hasher};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::RecvTimeoutError;
use std::time::Duration;

use flick_core::diagnostics::Diagnostic;
use flick_core::project::{self, lock};
use flick_core::source::SourceMap;
use flick_core::types::builtin_sources;
use serde_json::{Value, json};

use super::requests::Reply;
use super::{
    Context, Server, Snapshot, builtin_index, canonical, features, members, overlay, protocol,
};
use crate::sources;

/// How often a wait for an analysis looks whether its question is cancelled.
const TICK: Duration = Duration::from_millis(10);

/// Why a question has no reply.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stop {
    Cancelled,
    /// The server panicked; its log says where.
    Panicked,
}

/// Hashes of the text an analysis read, if one did, and of what the disk
/// holds, if anything.
#[derive(Clone, Copy, PartialEq, Eq)]
struct State {
    read: Option<u64>,
    disk: Option<u64>,
}

pub struct Session {
    pub(super) server: Server,
    /// The directory of the workspace or project.
    root: PathBuf,
    /// The files as the last [`Session::sync`] found them.
    files: BTreeMap<PathBuf, State>,
}

impl Session {
    pub fn new(root: PathBuf) -> Self {
        let mut server = Server::with_wake(Box::new(io::sink()), None);
        server.writes = false;
        Self {
            server,
            root,
            files: BTreeMap::new(),
        }
    }

    /// Drops the analyses, which a panic may have left half-built.
    pub fn reset(&mut self) {
        self.server.reset();
    }

    /// Reads `text` instead of the file `path`, or the file again.
    pub fn buffer(&mut self, path: &Path, text: Option<&str>) {
        let method = match text {
            Some(_) => "textDocument/didOpen",
            None => "textDocument/didClose",
        };
        let document = json!({ "uri": protocol::uri_of(path), "text": text });
        self.server
            .notify(method, &json!({ "textDocument": document }));
    }

    pub fn is_open(&self, path: &Path) -> bool {
        self.server.docs.contains_key(path)
    }

    /// Tells the server which files are no longer what its analyses read, as
    /// an editor that watches them does.
    pub fn sync(&mut self) {
        let files = self.states();
        let changed: Vec<Value> = (files.iter())
            .filter(|(path, now)| {
                let before = self.files.get(*path);
                match now.read {
                    // code generated under the name of a file differs from it
                    // after every analysis: that is one change, not many
                    Some(_) => now.read != now.disk && before != Some(now),
                    None => before.and_then(|before| before.disk) != now.disk,
                }
            })
            .map(|(path, _)| json!({ "uri": protocol::uri_of(path) }))
            .collect();
        self.files = files;
        if !changed.is_empty() {
            let params = json!({ "changes": changed });
            (self.server).notify("workspace/didChangeWatchedFiles", &params);
        }
    }

    // shortcut: reads every known file for each answer, compare times and
    // sizes first when a project is large enough for that to show
    fn states(&self) -> BTreeMap<PathBuf, State> {
        let docs = &self.server.docs;
        let open: HashSet<PathBuf> = docs.keys().map(|path| canonical(path)).collect();
        let mut files = BTreeMap::new();
        let mut add = |path: PathBuf, read: Option<&str>| {
            if !open.is_empty() && open.contains(&canonical(&path)) {
                return;
            }
            let state = files.entry(path).or_insert_with_key(|path| State {
                read: None,
                disk: (fs::read(path).ok()).map(|bytes| hash(&String::from_utf8_lossy(&bytes))),
            });
            // of two analyses, the one that differs from the disk counts
            if state.read.is_none() || state.read == state.disk {
                state.read = read.map(hash).or(state.read);
            }
        };
        let analyzed = self.server.snapshots.keys().filter_map(|c| match c {
            Context::Project(dir) => Some(dir.clone()),
            _ => None,
        });
        let dirs: BTreeSet<PathBuf> = self.projects().into_iter().chain(analyzed).collect();
        for dir in dirs {
            add(dir.join(project::CONFIG_FILE), None);
            add(dir.join(lock::LOCK_FILE), None);
            let host = overlay(docs);
            let found = project::discover(&host, &mut SourceMap::default(), &dir, None);
            for file in (found.ok().flatten().iter()).flat_map(sources::project_files) {
                add(file, None);
            }
        }
        for snapshot in self.server.snapshots.values() {
            for source in snapshot.sources.files() {
                add(PathBuf::from(&source.path), Some(&source.text));
            }
        }
        files
    }

    /// The directories of the project, or of the members of the workspace,
    /// at the root; none when there is no manifest.
    pub fn projects(&self) -> Vec<PathBuf> {
        let docs = &self.server.docs;
        let config = self.root.join(project::CONFIG_FILE);
        let own = || (docs.contains_key(&config) || config.is_file()).then(|| self.root.clone());
        let Some(workspace) = members::find(docs, &self.root) else {
            return own().into_iter().collect();
        };
        let root = workspace.manifest.project.is_some().then(own).flatten();
        let mut dirs: Vec<PathBuf> = (workspace.members.iter())
            .map(|member| canonical(member))
            .filter(|member| member.starts_with(&self.root))
            .chain(root)
            .collect();
        dirs.sort();
        dirs.dedup();
        dirs
    }

    /// The manifests of the other members of the workspace that compile the
    /// project of `path`.
    pub fn dependents(&self, path: &Path) -> Vec<PathBuf> {
        let docs = &self.server.docs;
        let Context::Project(dir) = Context::of(docs, path) else {
            return Vec::new();
        };
        (members::dependents(docs, &dir).into_iter())
            .map(|member| canonical(&member).join(project::CONFIG_FILE))
            .collect()
    }

    /// Why the manifest of the project of `path` does not read: its modules
    /// are then analyzed with the settings of no project.
    pub fn unread(&self, path: &Path) -> Option<(SourceMap, Diagnostic)> {
        let host = overlay(&self.server.docs);
        let mut sources = SourceMap::default();
        let found = project::discover(&host, &mut sources, path.parent()?, None);
        Some((sources, found.err()?))
    }

    /// The current analysis of the project of `path`, a module or a manifest.
    pub fn snapshot(&mut self, path: &Path, cancelled: &AtomicBool) -> Result<Arc<Snapshot>, Stop> {
        self.settle(cancelled)?;
        if self.kept(path).is_none() {
            self.server.refresh(path);
            self.settle(cancelled)?;
        }
        let snapshot = match self.kept(path) {
            Some(snapshot) => snapshot,
            // the analysis thread died, as an editor's requests see it too
            None => (self.server)
                .guarded(|server| server.snapshot_arc_for(path))
                .ok_or(Stop::Panicked)?,
        };
        snapshot.enter();
        Ok(snapshot)
    }

    fn kept(&self, path: &Path) -> Option<Arc<Snapshot>> {
        let context = Context::of(&self.server.docs, path);
        let source = path.extension().is_some_and(|e| e == "fl");
        (self.server.snapshots.get(&context))
            .filter(|snapshot| !source || snapshot.file(path).is_some())
            .map(Arc::clone)
    }

    /// Waits for the analyses the last changes asked for.
    fn settle(&mut self, cancelled: &AtomicBool) -> Result<(), Stop> {
        self.server.worker.flush();
        loop {
            if cancelled.load(Ordering::Relaxed) {
                return Err(Stop::Cancelled);
            }
            if self.server.pending.is_empty() {
                return Ok(());
            }
            match self.server.worker.recv_timeout(TICK) {
                Ok(done) => {
                    self.server.guarded(|server| server.publish(done));
                }
                Err(RecvTimeoutError::Timeout) => {}
                // starts another thread
                Err(RecvTimeoutError::Disconnected) => {
                    self.server.guarded(Server::poll);
                }
            }
        }
    }

    /// The manifest of the project `path` is in, or `path` itself in none.
    pub fn manifest_of(&self, path: &Path) -> PathBuf {
        match Context::of(&self.server.docs, path) {
            Context::Project(dir) => dir.join(project::CONFIG_FILE),
            _ => path.to_path_buf(),
        }
    }

    /// The diagnostics `snapshot` answers for: another project reports those
    /// of its own files.
    pub fn reported<'a>(&self, snapshot: &'a Snapshot) -> Vec<&'a Diagnostic> {
        (snapshot.analysis.diagnostics.iter())
            .filter(|d| {
                d.span.is_none_or(|span| {
                    let path = Path::new(&snapshot.sources.get(span.file).path);
                    path.file_name().is_some_and(|n| n == project::CONFIG_FILE)
                        || Context::of(&self.server.docs, path) == snapshot.context
                })
            })
            .collect()
    }

    /// The reply to a request about the document at `path`, which `snapshot`
    /// analyzed.
    pub fn request(
        &mut self,
        snapshot: &Snapshot,
        path: &Path,
        method: &str,
        mut params: Value,
    ) -> Result<Reply, Stop> {
        params["textDocument"] = json!({ "uri": protocol::uri_of(path) });
        // for a file that is not open the server would read the disk, which
        // may have changed since the analysis
        let text = snapshot.file(path).map(|f| &snapshot.sources.get(f).text);
        let closed = !self.is_open(path);
        if let Some(text) = text.filter(|_| closed) {
            self.server.docs.insert(path.to_path_buf(), text.clone());
        }
        let reply = (self.server).guarded(|server| server.request(method, &params));
        if closed {
            self.server.docs.remove(path);
        }
        reply.ok_or(Stop::Panicked)
    }

    /// The text of `path` as the answers mean it: the buffer, what an
    /// analysis read, or the file.
    pub fn text(&self, path: &Path) -> Option<String> {
        if let Some(text) = self.server.docs.get(path) {
            return Some(text.clone());
        }
        let source = (self.server.snapshots.values())
            .flat_map(|snapshot| snapshot.sources.files())
            .find(|source| Path::new(&source.path) == path);
        source.map_or_else(|| fs::read_to_string(path).ok(), |s| Some(s.text.clone()))
    }
}

/// `workspace/symbol` over the analyses of the projects.
pub fn symbols(snapshots: &[Arc<Snapshot>], query: &str) -> Vec<Value> {
    let mut found: Vec<Value> = (snapshots.iter())
        .flat_map(|snapshot| {
            snapshot.enter();
            features::symbols(snapshot, query)
        })
        .collect();
    // a member that compiles another one lists its symbols too
    let mut seen = HashSet::new();
    found.retain(|symbol| seen.insert(symbol["location"].to_string()));
    found
}

/// Names what `snapshots` read: equal for equal texts under equal paths.
pub fn revision(snapshots: &[Arc<Snapshot>]) -> String {
    let texts: BTreeMap<&str, &str> = (snapshots.iter())
        .flat_map(|snapshot| snapshot.sources.files())
        .map(|source| (source.path.as_str(), source.text.as_str()))
        .collect();
    format!("{:016x}", hash(&texts))
}

/// The built-in module whose source a location gives as `path`.
pub fn builtin(path: &Path) -> Option<&'static str> {
    builtin_index(path).map(|index| builtin_sources()[index].0)
}

fn hash<T: Hash + ?Sized>(value: &T) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}
