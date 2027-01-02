//! Two states of one project that a command compares: the commit a revision
//! names, read into a directory of the run's own, and the working tree.
//! Neither changes the user's files, index, branches or worktrees.

use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;
use std::{env, fs, io, thread};

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::implicit_packages::is_implicit_package;
use flick_core::project::config::Dependency;
use flick_core::project::{self, CONFIG_FILE, Project};
#[cfg(feature = "wasm-backends")]
use flick_core::project::{Host, lock::LOCK_FILE};
use flick_core::source::SourceMap;
use flick_core::world::{current_world, enter_world};
use semver::Version;

#[cfg(feature = "wasm-backends")]
use crate::backends;
use crate::command::Outcome;
use crate::commands::select;
use crate::sources::FsHost;
use crate::{child, fetch, stdlib};

#[cfg(test)]
mod tests;

/// How many times the working tree is read before its edits are an error.
const ATTEMPTS: usize = 3;

pub fn failure(message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(codes::P025, Severity::Error, message)
}

/// A project as one commit has it. The commit is looked up once, so a branch
/// or tag that moves later changes nothing.
pub struct Baseline {
    /// What the user named it by.
    revision: String,
    commit: String,
    /// The path of the project from the top of the repository.
    path: PathBuf,
    scratch: Scratch,
}

impl Baseline {
    pub fn open(project: &Project, revision: &str) -> Result<Self, Diagnostic> {
        let commit = commit_of(&project.root, revision)?;
        // its own line end is all git adds to a path
        let prefix = git(&project.root, &["rev-parse", "--show-prefix"]).map_err(failure)?;
        let path = PathBuf::from(prefix);
        let scratch = Scratch::new()
            .map_err(|e| failure(format!("cannot create a temporary directory: {e}")))?;
        let baseline = Baseline {
            revision: revision.to_owned(),
            commit,
            path,
            scratch,
        };
        let tree = baseline.tree();
        fs::create_dir(&tree)
            .map_err(|e| failure(format!("cannot create `{}`: {e}", tree.display())))?;
        // An index of its own: the commit gets no worktree that the
        // repository would list, and no checkout hook runs.
        run(git_in(&project.root)
            .args(["read-tree", "-m", "-u", "--no-sparse-checkout"])
            .arg(&baseline.commit)
            .env("GIT_INDEX_FILE", baseline.scratch.path().join("index"))
            .env("GIT_WORK_TREE", &tree))
        .map_err(failure)?;
        #[cfg(feature = "wasm-backends")]
        baseline.link_packages(project);
        Ok(baseline)
    }

    pub fn revision(&self) -> &str {
        &self.revision
    }

    /// The full hash.
    pub fn commit(&self) -> &str {
        &self.commit
    }

    /// The directory of the project, which the commit may lack.
    pub fn root(&self) -> PathBuf {
        self.tree().join(&self.path)
    }

    /// Whether the commit asks for the packages of the target's package
    /// manager that the working tree has installed. `host` reads the latter.
    #[cfg(feature = "wasm-backends")]
    pub fn isolated(&self, project: &Project, host: &FsHost) -> bool {
        let manifests = backends::package_manifests(project);
        let trees = [&*self.tree(), &project.root];
        same_packages(trees, &self.path, host, &manifests)
    }

    /// The path of the project from the top of the repository.
    pub fn path(&self) -> &Path {
        &self.path
    }

    /// The files of the commit.
    fn tree(&self) -> PathBuf {
        self.scratch.path().join("tree")
    }

    /// The packages of the target's package manager are in no commit, so the
    /// working tree's stand for them.
    #[cfg(feature = "wasm-backends")]
    fn link_packages(&self, project: &Project) {
        let (from, to) = (&project.root, self.root());
        for dir in backends::package_dirs(project) {
            let installed = from.join(&dir);
            if installed.is_dir() {
                link(&installed, &to.join(&dir));
            }
        }
    }

    /// What `load` makes of the project at the path it is given, with the
    /// packages the commit declares and locks, `std` among them.
    pub fn load<T>(
        &self,
        load: impl FnOnce(&FsHost, &Path) -> Result<T, Outcome>,
    ) -> Result<T, Outcome> {
        let root = self.root();
        let host = FsHost::of_revision(self.tree(), self.revision.clone());
        let manifest = self.path.join(CONFIG_FILE);
        if !root.join(CONFIG_FILE).is_file() {
            let message = format!("`{}` has no `{}`", self.revision, manifest.display());
            return Err(failure(message).into());
        }
        let mut sources = SourceMap::default();
        let project = match project::discover(&host, &mut sources, &host.cwd, Some(&root)) {
            Ok(project) => project,
            Err(diagnostic) => {
                return Err(Outcome {
                    sources,
                    diagnostics: vec![diagnostic],
                });
            }
        };
        let declared = project.iter().flat_map(|p| p.config.dependencies.clone());
        if let Some(message) = self.unpinned(&root, declared.collect()) {
            return Err(failure(message).into());
        }
        let outer = current_world();
        let loaded = stdlib::enter_project(project.as_ref(), &root)
            .map_err(|message| Diagnostic::new(codes::P034, Severity::Error, message).into())
            .and_then(|_| load(&host, &root));
        enter_world(outer);
        loaded.map_err(|mut outcome| {
            if outcome.diagnostics.iter().any(|d| d.code == codes::P034) {
                outcome.diagnostics.push(failure(format!(
                    "`{0}` needs packages that are not installed: run `flick install` in a checkout of it, such as `git worktree add ../baseline {0}` makes",
                    self.revision
                )));
            }
            outcome
        })
    }

    /// What is wrong with the first library that a manifest names by a path
    /// out of the commit: its files there now are no part of the revision.
    fn unpinned(&self, root: &Path, dependencies: Vec<Dependency>) -> Option<String> {
        let tree = self.tree();
        let mut seen = vec![root.to_path_buf()];
        let mut pending = vec![(root.to_path_buf(), dependencies)];
        while let Some((dir, dependencies)) = pending.pop() {
            for dependency in dependencies {
                let Some(path) = dependency.path() else {
                    continue;
                };
                if is_implicit_package(&dependency.name) && stdlib::overridden() {
                    continue;
                }
                let library = project::normalize(&dir.join(path));
                // a link in the commit may lead out too
                let real = library.canonicalize().ok().zip(tree.canonicalize().ok());
                if !library.starts_with(&tree) || real.is_some_and(|(l, t)| !l.starts_with(t)) {
                    return Some(format!(
                        "`{}` takes `{}` from `{path}`, which is outside the repository: the commit does not say what was there",
                        self.revision, dependency.name
                    ));
                }
                if !seen.contains(&library) {
                    seen.push(library.clone());
                    let theirs = fetch::manifest(&library).map_or_default(|c| c.dependencies);
                    pending.push((library, theirs));
                }
            }
        }
        None
    }
}

/// Whether the project at `path` of `tree` has the package manifests of the one
/// at `root`, and every lock file: that of a workspace is in a directory above.
/// `host` reads all of `root`, also after a difference: a digest is of them.
#[cfg(feature = "wasm-backends")]
fn same_packages(
    [tree, root]: [&Path; 2],
    path: &Path,
    host: &FsHost,
    manifests: &[String],
) -> bool {
    let same = |old: &Path, new: &Path, name: &Path| {
        host.read(&new.join(name)).ok() == fs::read(old.join(name)).ok()
    };
    // no backend says how its package manager names one
    let locks = |dir: &Path| -> Vec<PathBuf> {
        let names = fs::read_dir(dir).into_iter().flatten().flatten();
        (names.map(|entry| PathBuf::from(entry.file_name())))
            .filter(|name| name.to_string_lossy().contains("lock") && *name != *LOCK_FILE)
            .collect()
    };
    // as git does, which says what `path` is
    let root = &root.canonicalize().unwrap_or_else(|_| root.to_path_buf());
    let own = tree.join(path);
    let mut all = true;
    for name in manifests {
        all &= same(&own, root, name.as_ref());
    }
    for (path, new) in path.ancestors().zip(root.ancestors()) {
        let old = tree.join(path);
        for name in locks(&old).iter().chain(&locks(new)) {
            all &= same(&old, new, name);
        }
    }
    all
}

/// The commit that is checked out in the repository around `dir`, if any.
pub fn head(dir: &Path) -> Option<String> {
    commit_of(dir, "HEAD").ok()
}

/// Whether the repository around `dir` has a change its commit does not have,
/// also a file it does not track.
pub fn changed(dir: &Path) -> Result<bool, Diagnostic> {
    // would write what it learns of the files to the index
    let status = ["--no-optional-locks", "status", "--porcelain"];
    let files = git(dir, &[&status[..], &["--untracked-files=normal"]].concat());
    files.map(|files| !files.is_empty()).map_err(failure)
}

/// What `load` makes of the project at `root` in the working tree, with every
/// file as it was at one moment: an edit meanwhile starts it again.
pub fn working_tree<T>(
    root: &Path,
    load: impl Fn(&FsHost, &Path) -> Result<T, Outcome>,
) -> Result<T, Outcome> {
    // reads what is there, unlike the host of the load
    let files = || {
        let explicit = root.to_string_lossy();
        let mut sources = SourceMap::default();
        select(&FsHost::new(), &mut sources, Some(&explicit), &[]).map(|(_, files)| files)
    };
    for _ in 0..ATTEMPTS {
        let host = FsHost::snapshot();
        let before = files();
        let loaded = load(&host, root);
        if host.inputs_current() && files().ok() == before.ok() {
            return loaded;
        }
    }
    Err(failure("the files of the project kept changing while they were read: run it again").into())
}

/// The hash of the commit `revision` names in the repository of `dir`.
fn commit_of(dir: &Path, revision: &str) -> Result<String, Diagnostic> {
    let find = |name: &str| git(dir, &["rev-parse", "--verify", "--quiet", name]);
    // git would read it as an option
    let named = if revision.starts_with('-') {
        Err(String::new())
    } else {
        // a hash names an object whether it is there or not
        find(revision).and_then(|object| find(&format!("{object}^{{commit}}")))
    };
    named.map_err(|_| {
        // fails where there is no repository, and says so
        match git(dir, &["rev-parse", "--is-shallow-repository"]) {
            Err(why) => failure(why),
            Ok(shallow) if shallow == "true" => failure(format!(
                "`{revision}` is no commit of this clone, which is shallow: `git fetch --unshallow` fetches the others"
            )),
            Ok(_) => failure(format!("`{revision}` is no commit of this repository")),
        }
    })
}

/// The latest stable release of this package reachable from HEAD. A clean
/// release checkout compares with the preceding release, while edits on top
/// of the tag compare with the tag itself.
pub fn release_tag(project: &Project) -> Result<Option<String>, String> {
    let root = &project.root;
    let tags = git(root, &["tag", "--merged", "HEAD"])?;
    let package = project.config.package.as_ref();
    let prefix = package.map(|p| format!("{}-v", p.name));
    let named = prefix.as_ref().filter(|prefix| {
        tags.lines().any(|tag| {
            tag.strip_prefix(prefix.as_str())
                .is_some_and(|v| Version::parse(v).is_ok_and(|v| v.pre.is_empty()))
        })
    });
    // A nested package must not inherit the repository's own vX.Y.Z tags.
    if named.is_none()
        && package.is_some()
        && !git(root, &["rev-parse", "--show-prefix"])?.is_empty()
    {
        return Ok(None);
    }
    let prefix = named.map_or("v", String::as_str);
    let at_head = git(root, &["tag", "--points-at", "HEAD"])?;
    let clean = !at_head.is_empty() && release_inputs_clean(project)?;
    Ok(tags
        .lines()
        .filter_map(|tag| {
            let version = Version::parse(tag.strip_prefix(prefix)?).ok()?;
            if !version.pre.is_empty() || (clean && at_head.lines().any(|t| t == tag)) {
                return None;
            }
            Some((version, tag))
        })
        .max_by(|a, b| a.0.cmp_precedence(&b.0))
        .map(|(_, tag)| tag.to_owned()))
}

// A pack may have written staging files. Only look at the project's inputs.
fn release_inputs_clean(project: &Project) -> Result<bool, String> {
    let mut command = git_in(&project.root);
    command.args([
        "--no-optional-locks",
        "--literal-pathspecs",
        "status",
        "--porcelain",
        "--untracked-files=normal",
        "--",
        CONFIG_FILE,
        &project.config.source_dir,
    ]);
    #[cfg(feature = "wasm-backends")]
    if project.config.package.is_none() {
        command.args(backends::package_manifests(project));
    }
    run(&mut command).map(|status| status.is_empty())
}

fn git(dir: &Path, args: &[&str]) -> Result<String, String> {
    run(git_in(dir).args(args))
}

/// `git` in the repository around `dir`, also when a hook of another one runs
/// `flick`, and without the hooks and the watcher of this one.
fn git_in(dir: &Path) -> Command {
    let mut git = Command::new("git");
    git.args([
        "-c",
        "core.hooksPath=/dev/null",
        "-c",
        "core.fsmonitor=false",
    ])
    .env_remove("GIT_DIR")
    .env_remove("GIT_WORK_TREE")
    .env_remove("GIT_INDEX_FILE")
    .current_dir(dir);
    git
}

fn run(git: &mut Command) -> Result<String, String> {
    let out = git.output().map_err(|e| format!("cannot run git: {e}"))?;
    if out.status.success() {
        let text = String::from_utf8_lossy(&out.stdout);
        return Ok(text.strip_suffix('\n').unwrap_or(&text).to_owned());
    }
    let why = String::from_utf8_lossy(&out.stderr);
    Err(format!("git failed: {}", why.trim()))
}

/// A directory of this run alone, removed with it, also when a signal ends
/// `flick` meanwhile.
struct Scratch(Arc<PathBuf>);

impl Scratch {
    fn new() -> io::Result<Self> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = loop {
            let number = NEXT.fetch_add(1, Ordering::Relaxed);
            let name = format!("flick-revision-{}-{number}", process::id());
            let path = env::temp_dir().join(name);
            match create_private(&path) {
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
                made => break made.map(|()| path)?,
            }
        };
        let path = Arc::new(path);
        let (signals, used) = (child::received(), Arc::downgrade(&path));
        // outlives the directory: SIGINT and SIGTERM no longer end `flick`
        thread::spawn(move || {
            let signal = loop {
                match signals.load(Ordering::Relaxed) {
                    0 => thread::sleep(Duration::from_millis(20)),
                    signal => break signal,
                }
            };
            match used.upgrade() {
                Some(path) => remove(&path),
                None if child::awaited() => return,
                None => {}
            }
            process::exit(128 + i32::try_from(signal).unwrap_or(0));
        });
        Ok(Scratch(path))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        remove(&self.0);
    }
}

/// Creates a directory whose sources no other user of the machine reads.
fn create_private(dir: &Path) -> io::Result<()> {
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    #[cfg(not(unix))]
    let _ = &mut builder;
    builder.create(dir)
}

/// Removes `dir`, which an interrupted `git` may still be writing to.
fn remove(dir: &Path) {
    for _ in 0..50 {
        if fs::remove_dir_all(dir).is_ok() || !dir.exists() {
            return;
        }
        thread::sleep(Duration::from_millis(10));
    }
}

#[cfg(all(unix, feature = "wasm-backends"))]
fn link(from: &Path, to: &Path) {
    use std::os::unix::fs::symlink;
    let _ = symlink(from, to);
}

#[cfg(all(not(unix), feature = "wasm-backends"))]
fn link(_: &Path, _: &Path) {}
