//! Loading source files into a `SourceMap`, with read and UTF-8 failures as
//! diagnostics.

use std::collections::HashMap;
use std::fs::DirEntry;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::{env, fs, io};

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::plugin::Expander;
use flick_core::plugin::reach::Outside;
#[cfg(feature = "wasm-backends")]
use flick_core::project::Foreign;
#[cfg(feature = "wasm-backends")]
use flick_core::project::config::BackendEnvironment;
#[cfg(feature = "wasm-backends")]
use flick_core::project::target::Wanted;
use flick_core::project::{self, BackendTags, Host, Project, is_companion};
use flick_core::project::{Compilation, ResolvedEnvironment};
use flick_core::source::{FileId, SourceMap};

#[cfg(feature = "wasm-backends")]
use crate::backends;
use crate::backends::options;
use crate::{fetch, plugins, stdlib, vm};

mod snapshot;

/// The file system, with paths shown relative to the working directory.
pub struct FsHost {
    pub cwd: PathBuf,
    load_backends: bool,
    snapshot: Option<snapshot::Snapshot>,
    /// Texts that stand for files on disk, by normalized path.
    edits: HashMap<PathBuf, String>,
    /// The Git revision whose files `cwd` holds, when they are not the
    /// working tree's.
    revision: Option<String>,
}

impl FsHost {
    pub fn new() -> Self {
        FsHost {
            cwd: env::current_dir().unwrap_or_default(),
            load_backends: true,
            edits: HashMap::new(),
            snapshot: None,
            revision: None,
        }
    }

    pub fn snapshot() -> Self {
        Self::snapshot_in(env::current_dir().unwrap_or_default())
    }

    pub fn snapshot_in(cwd: PathBuf) -> Self {
        Self {
            snapshot: Some(snapshot::Snapshot::default()),
            ..Self::in_dir(cwd)
        }
    }

    /// Rooted at `tree`, the files of `revision`: their paths are shown as
    /// `git show` takes them, since the working tree has others there.
    pub fn of_revision(tree: PathBuf, revision: String) -> Self {
        Self {
            revision: Some(revision),
            ..Self::in_dir(tree)
        }
    }

    pub fn has_edits(&self) -> bool {
        !self.edits.is_empty()
    }

    pub fn inputs_current(&self) -> bool {
        self.snapshot
            .as_ref()
            .is_none_or(snapshot::Snapshot::current)
    }

    /// A hash of what a [snapshot](Self::snapshot) read, by paths from `top`.
    pub fn digest(&self, top: &Path) -> Option<String> {
        self.snapshot.as_ref().map(|s| s.digest(top))
    }

    /// This host, reading `edits` (by normalized path) instead of those files.
    #[must_use]
    pub fn with_edits(mut self, edits: HashMap<PathBuf, String>) -> Self {
        self.edits = edits;
        self
    }

    /// A host for frontend-only commands (`inspect --emit iface`, `build --inputs`)
    /// that must never load or cache `[build.backend]` WebAssembly components.
    pub fn without_backends() -> Self {
        Self::without_backends_in(env::current_dir().unwrap_or_default())
    }

    /// Rooted at an explicit working directory with backend loading enabled.
    pub fn in_dir(cwd: PathBuf) -> Self {
        FsHost {
            cwd,
            load_backends: true,
            edits: HashMap::new(),
            snapshot: None,
            revision: None,
        }
    }

    /// Like [`FsHost::without_backends`], rooted at an explicit working directory.
    pub fn without_backends_in(cwd: PathBuf) -> Self {
        FsHost {
            cwd,
            load_backends: false,
            edits: HashMap::new(),
            snapshot: None,
            revision: None,
        }
    }

    /// Directories the project's backend treats as installed package trees,
    /// returning none when backend loading is disabled on this host.
    #[cfg_attr(not(feature = "wasm-backends"), allow(clippy::unused_self))]
    pub fn skip_dirs(&self, project: Option<&Project>) -> Vec<String> {
        #[cfg(feature = "wasm-backends")]
        if !self.load_backends {
            return Vec::new();
        }
        skip_dirs(project)
    }
}

impl Host for FsHost {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        let resolved;
        let path = if path
            .file_name()
            .is_some_and(|name| name == project::lock::LOCK_FILE)
            && let Some(root) = path.parent()
        {
            resolved = fetch::lock_path(root);
            resolved.as_path()
        } else {
            path
        };
        match self.edits.get(&project::normalize(&self.cwd.join(path))) {
            Some(text) => Ok(text.clone().into_bytes()),
            None => self
                .snapshot
                .as_ref()
                .map_or_else(|| fs::read(path), |s| s.read(path)),
        }
    }

    fn display(&self, path: &Path) -> String {
        match (path.strip_prefix(&self.cwd), &self.revision) {
            (Ok(inside), Some(revision)) => format!("{revision}:{}", inside.display()),
            (Ok(inside), None) => inside.display().to_string(),
            (Err(_), _) => path.display().to_string(),
        }
    }

    fn plugin(&self, package: &str, component: Option<&Path>) -> Result<Arc<dyn Expander>, String> {
        plugins::plugin(package, component)
    }

    fn cached(&self, key: &[u8]) -> Option<Vec<u8>> {
        plugins::cached(key)
    }

    fn save(&self, key: &[u8], value: &[u8]) {
        plugins::save(key, value);
    }

    fn outside(&self) -> Option<Arc<dyn Outside>> {
        Some(plugins::outside(false))
    }

    /// The `std` the run built in, as [`stdlib`] chose it: its other modules
    /// come from there too.
    fn std_override(&self) -> Option<PathBuf> {
        stdlib::std_dir()
    }

    fn official_package_override(
        &self,
        name: &str,
        source: &project::config::Source,
    ) -> Option<(PathBuf, bool)> {
        stdlib::official_source_dir(&self.cwd, name, source)
    }

    #[cfg(feature = "wasm-backends")]
    fn foreign(&self, project: &Project) -> Foreign {
        if self.load_backends {
            backends::foreign(project)
        } else {
            Foreign::default()
        }
    }

    #[cfg(feature = "wasm-backends")]
    fn verify(&self, project: &Project, wanted: &[Wanted]) -> Vec<Diagnostic> {
        if self.load_backends {
            backends::verify(project, wanted, false)
        } else {
            Vec::new()
        }
    }

    #[cfg(feature = "wasm-backends")]
    fn stages_by_class(&self, project: &Project) -> bool {
        if self.load_backends {
            backends::stages_by_class(project)
        } else {
            backends::stages_by_class_cached(project)
        }
    }

    #[cfg(feature = "wasm-backends")]
    fn handles_service(
        &self,
        project: &Project,
        environment: &BackendEnvironment,
        service: &str,
    ) -> Option<bool> {
        if self.load_backends {
            backends::handles_service(project, environment, service)
        } else {
            None
        }
    }

    fn backend_tags(&self, project: &Project) -> Vec<BackendTags> {
        options::project_backend_tags(project, self.load_backends)
    }

    fn loads_backends(&self) -> bool {
        self.load_backends
    }

    fn check_target(
        &self,
        project: &Project,
        compilation: &Compilation,
        sources: &mut SourceMap,
        environment: &ResolvedEnvironment,
        stages_by_class: bool,
    ) -> Vec<Diagnostic> {
        if environment.backend_id == options::OFFICIAL_VM {
            return vm::check::check_target(project, compilation);
        }
        #[cfg(feature = "wasm-backends")]
        if self.load_backends {
            return backends::check_target_for_project(
                project,
                compilation,
                sources,
                environment,
                stages_by_class,
            );
        }
        #[cfg(not(feature = "wasm-backends"))]
        let _ = (project, sources, stages_by_class);
        Vec::new()
    }

    fn checks_programs(&self, backend: &str) -> bool {
        options::checks_programs(backend)
    }
}

pub fn load(sources: &mut SourceMap, path: &str) -> Result<FileId, Diagnostic> {
    let bytes = fs::read(path).map_err(|err| {
        Diagnostic::new(
            codes::P001,
            Severity::Error,
            format!("cannot read `{path}`: {err}"),
        )
    })?;
    added(sources.add_bytes(path, bytes))
}

/// Reads stdin, shown in diagnostics as `path`.
pub fn load_stdin(sources: &mut SourceMap, path: &str) -> Result<FileId, Diagnostic> {
    let mut bytes = Vec::new();
    io::stdin().read_to_end(&mut bytes).map_err(|err| {
        Diagnostic::new(
            codes::P001,
            Severity::Error,
            format!("cannot read stdin: {err}"),
        )
    })?;
    added(sources.add_bytes(path, bytes))
}

fn added((file, utf8): (FileId, Option<Diagnostic>)) -> Result<FileId, Diagnostic> {
    utf8.map_or(Ok(file), Err)
}

/// Directories the project's backend treats as installed package trees.
pub fn skip_dirs(project: Option<&Project>) -> Vec<String> {
    #[cfg(feature = "wasm-backends")]
    {
        project.map_or_else(Vec::new, backends::package_dirs)
    }
    #[cfg(not(feature = "wasm-backends"))]
    {
        let _ = project;
        Vec::new()
    }
}

/// `.fl` files under `path` in a stable order, but test companions
/// (`Users.test.fl`), which only `flick test` and `flick fmt` read; a file
/// path is kept as given.
pub fn source_files(path: &str, out: &mut Vec<String>) {
    source_files_skipping(path, &[], out);
}

/// The modules under the source, test and proof roots of `project`, as an
/// analysis of the whole project reads them.
pub fn project_files(project: &Project) -> Vec<PathBuf> {
    let skip = skip_dirs(Some(project));
    let mut files = Vec::new();
    for root in [
        project.source_root(),
        project.test_root(),
        project.proof_root(),
    ] {
        if root.is_dir() {
            source_files_skipping(&root.to_string_lossy(), &skip, &mut files);
        }
    }
    files.into_iter().map(PathBuf::from).collect()
}

/// Like [`source_files`], skipping top-level directory names in `skip`.
pub fn source_files_skipping(path: &str, skip: &[String], out: &mut Vec<String>) {
    walk(path, skip, out, &|p| !is_companion(p));
}

/// [`source_files`] with the test companions, skipping directory names in `skip`.
pub fn all_files_skipping(path: &str, skip: &[String], out: &mut Vec<String>) {
    walk(path, skip, out, &|_| true);
}

/// The test companions under `path`, in a stable order, skipping `skip`.
pub fn companions_skipping(path: &str, skip: &[String], out: &mut Vec<String>) {
    walk(path, skip, out, &is_companion);
}

/// The files `flick test` reads besides a project's sources: the modules of
/// its test root and the test companions under its source root.
#[cfg(feature = "vm")]
pub fn test_files(project: &Project) -> Vec<PathBuf> {
    let skip = skip_dirs(Some(project));
    let mut found = Vec::new();
    let (tests, sources) = (project.test_root(), project.source_root());
    if tests.is_dir() {
        source_files_skipping(&tests.to_string_lossy(), &skip, &mut found);
    }
    if sources.is_dir() {
        companions_skipping(&sources.to_string_lossy(), &skip, &mut found);
    }
    found
        .iter()
        .map(|f| project::normalize(Path::new(f)))
        .collect()
}

fn walk(path: &str, skip: &[String], out: &mut Vec<String>, keep: &dyn Fn(&Path) -> bool) {
    let Ok(entries) = fs::read_dir(path) else {
        out.push(path.to_owned());
        return;
    };
    // the listing says what a file is, but not whether a directory opens
    let is_dir = |entry: &DirEntry| {
        let is_file = entry.file_type().is_ok_and(|kind| kind.is_file());
        !is_file && entry.path().is_dir()
    };
    let mut entries: Vec<_> = (entries.flatten())
        .map(|entry| (entry.path(), is_dir(&entry)))
        .collect();
    entries.sort();
    for (entry, is_dir) in entries {
        let name = entry.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if is_dir && !name.starts_with('.') && !skip.iter().any(|s| s == name) {
            walk(&entry.to_string_lossy(), skip, out, keep);
        } else if entry.extension().is_some_and(|e| e == "fl") && keep(&entry) {
            out.push(entry.to_string_lossy().into_owned());
        }
    }
}

#[cfg(all(test, unix))]
mod tests {
    use std::fs::{self, Permissions};
    use std::os::unix::fs::PermissionsExt;
    use std::{env, process};

    use super::all_files_skipping;

    #[test]
    fn a_directory_that_does_not_open_hides_those_in_it() {
        let at = env::temp_dir().join(format!("flick-closed-directory-{}", process::id()));
        let _ = fs::remove_dir_all(&at);
        let locked = at.join("locked");
        fs::create_dir_all(locked.join("inner")).expect("directories");
        fs::write(at.join("A.fl"), "").expect("a file");
        fs::set_permissions(&locked, Permissions::from_mode(0o600)).expect("closed");
        let mut files = Vec::new();
        all_files_skipping(&at.to_string_lossy(), &[], &mut files);
        fs::set_permissions(&locked, Permissions::from_mode(0o700)).expect("open again");
        fs::remove_dir_all(&at).expect("the directory goes");
        assert_eq!(files, [at.join("A.fl").to_string_lossy()]);
    }
}
