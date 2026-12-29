//! `flick diff` against a commit: what it reads of the commit and of the
//! working tree, and that it leaves the repository and its own temporary
//! files as they were.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
#[cfg(unix)]
use std::{env, os::unix::fs::symlink, thread, time::Duration};

use crate::common::flick_in;
#[cfg(unix)]
use crate::common::write_script;

const CONFIG: &str = "schema-version = 1\n\n[project]\nkind = \"lib\"\n";

const GREET: &str =
    "module Lib.Api exposing (greet)\n\ngreet : String -> String\nlet greet name = name\n";

const GREET_TIMES: &str =
    "module Lib.Api exposing (greet)\n\ngreet : String -> Int -> String\nlet greet name _ = name\n";

const GREET_CHANGED: &str = "  MAJOR  changed value greet\n           was: String -> String\n           now: String -> Int -> String\n";

fn git(dir: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .args(["-c", "user.name=test", "-c", "user.email=test@example.com"])
        .args(["-c", "protocol.file.allow=always"])
        .args(args)
        .env("GIT_OPTIONAL_LOCKS", "0")
        .current_dir(dir)
        .output()
        .expect("git runs");
    assert!(out.status.success(), "git {args:?}: {out:?}");
    String::from_utf8(out.stdout).expect("a text")
}

/// A repository and the temporary directory of the runs in it.
struct Repository {
    dir: PathBuf,
    temporary: PathBuf,
}

impl Repository {
    fn new(name: &str) -> Self {
        let home = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
        let _ = fs::remove_dir_all(&home);
        // both paths have a space
        let (dir, temporary) = (home.join("the repository"), home.join("temporary files"));
        fs::create_dir_all(&dir).expect("a directory");
        fs::create_dir_all(&temporary).expect("a directory");
        git(&dir, &["init", "--quiet"]);
        Self { dir, temporary }
    }

    fn write(&self, path: &str, text: &str) {
        let path = self.dir.join(path);
        fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
        fs::write(path, text).expect("a file");
    }

    fn commit(&self, tag: &str) {
        git(&self.dir, &["add", "."]);
        git(&self.dir, &["commit", "--quiet", "-m", tag]);
        git(&self.dir, &["tag", tag]);
    }

    fn flick(&self, inside: &str, args: &[&str]) -> Command {
        let mut flick = Command::new(env!("CARGO_BIN_EXE_flick"));
        flick
            .args(args)
            .current_dir(self.dir.join(inside))
            .env("TMPDIR", &self.temporary)
            .env("TMP", &self.temporary)
            .env_remove("NO_COLOR")
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        flick
    }

    /// What a comparison must leave alone: the index, the references, the
    /// worktrees and the files that differ from the commit.
    fn state(&self) -> (Vec<u8>, [String; 4]) {
        let said = [
            &["for-each-ref"][..],
            &["worktree", "list", "--porcelain"],
            &["status", "--porcelain", "--ignored"],
            &["diff", "HEAD"],
        ]
        .map(|args| git(&self.dir, args));
        let index = fs::read(self.dir.join(".git/index")).expect("an index");
        (index, said)
    }

    /// Runs `flick diff` and checks what it left behind.
    fn diff(&self, inside: &str, args: &[&str]) -> Output {
        let before = self.state();
        let out = self.flick(inside, args).output().expect("flick runs");
        assert_eq!(self.state(), before, "{args:?}");
        self.nothing_left();
        out
    }

    fn nothing_left(&self) {
        let left: Vec<_> = fs::read_dir(&self.temporary)
            .expect("the temporary directory")
            .map(|entry| entry.expect("an entry").file_name())
            .collect();
        assert!(left.is_empty(), "{left:?}");
    }
}

/// What a run that ended well printed.
fn printed(out: &Output) -> String {
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// What a run that found an error said of it.
fn refused(out: &Output) -> String {
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert_eq!(out.stdout, b"", "{out:?}");
    String::from_utf8_lossy(&out.stderr).into_owned()
}

#[test]
fn diff_names_the_changes_since_a_tag_and_the_bump() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("diff_api");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src/Lib")).expect("dirs");
    fs::write(dir.join("flick.toml"), CONFIG).expect("write");
    fs::write(
        dir.join("package.json"),
        "{ \"name\": \"lib\", \"version\": \"1.2.3\" }\n",
    )
    .expect("write");
    let v1 = "module Lib.Api exposing (greet, count)\n\ngreet : String -> String\nlet greet name = \"Hi \" ++ name\n\ncount : Float\nlet count = 1\n";
    fs::write(dir.join("src/Lib/Api.fl"), v1).expect("write");
    git(&dir, &["init", "--quiet"]);
    git(&dir, &["add", "."]);
    git(&dir, &["commit", "--quiet", "-m", "v1"]);
    git(&dir, &["tag", "v1.2.3"]);

    let v2 = "module Lib.Api exposing (greet, shout)\n\ngreet : String -> Int -> String\nlet greet name times = if times > 1 then name ++ name else name\n\nshout : String -> String\nlet shout s = s ++ \"!\"\n";
    fs::write(dir.join("src/Lib/Api.fl"), v2).expect("write");
    let out = flick_in(&dir, &["diff"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(
        stdout,
        "API changes since v1.2.3:\n\nLib.Api\n  MAJOR  removed value count\n  MAJOR  changed value greet\n           was: String -> String\n           now: String -> Int -> String\n  MINOR  added value shout\n\nThis is a MAJOR change: 1.2.3 -> 2.0.0\n"
    );
    // the temporary worktree is gone
    let list = Command::new("git")
        .args(["worktree", "list"])
        .current_dir(&dir)
        .output()
        .expect("git");
    assert_eq!(String::from_utf8_lossy(&list.stdout).lines().count(), 1);

    let out = flick_in(&dir, &["diff", "no-such-ref"]);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stderr).contains("FLICK-P025"));
}

#[test]
fn every_name_of_a_commit_gives_the_same_comparison() {
    let repository = Repository::new("diff_names");
    repository.write("flick.toml", CONFIG);
    repository.write("src/Lib/Api.fl", GREET);
    repository.commit("v1");
    git(&repository.dir, &["branch", "stable"]);
    git(
        &repository.dir,
        &["tag", "-a", "-m", "annotated", "release"],
    );
    let hash = git(&repository.dir, &["rev-parse", "HEAD"]);
    repository.write("src/Lib/Api.fl", GREET_TIMES);
    repository.commit("v2");
    for name in ["v1", "stable", "release", "HEAD~1", ":/v1", hash.trim()] {
        let out = repository.diff("", &["diff", name]);
        assert_eq!(
            printed(&out),
            format!(
                "API changes since {name}:\n\nLib.Api\n{GREET_CHANGED}\nThis is a MAJOR change\n"
            )
        );
    }
}

#[test]
fn a_name_of_no_commit_is_refused() {
    let repository = Repository::new("diff_no_commit");
    repository.write("flick.toml", CONFIG);
    repository.write("src/Lib/Api.fl", GREET);
    repository.commit("v1");
    let absent = "deadbeefdeadbeefdeadbeefdeadbeefdeadbeef";
    for name in ["none", absent, "v1..HEAD", "HEAD:src", ""] {
        let said = refused(&repository.diff("", &["diff", name]));
        assert!(said.contains("FLICK-P025"), "{said}");
        let why = format!("`{name}` is no commit of this repository");
        assert!(said.contains(&why), "{said}");
    }
    // git would take these as its own options
    for name in ["--since=yesterday", "--all", "-h"] {
        let said = refused(&repository.diff("", &["diff", "--", name]));
        assert!(said.contains("is no commit of this repository"), "{said}");
    }
}

#[test]
fn a_shallow_clone_without_the_commit_says_how_to_get_it() {
    let repository = Repository::new("diff_shallow");
    repository.write("flick.toml", CONFIG);
    repository.write("src/Lib/Api.fl", GREET);
    repository.commit("v1");
    let first = git(&repository.dir, &["rev-parse", "HEAD"]);
    repository.write("src/Lib/Api.fl", GREET_TIMES);
    repository.commit("v2");
    let from = format!("file://{}", repository.dir.display());
    let clone = Repository {
        dir: repository.dir.with_file_name("clone"),
        temporary: repository.temporary.clone(),
    };
    let to = clone.dir.to_string_lossy();
    git(
        &repository.dir,
        &["clone", "--quiet", "--depth", "1", &from, &to],
    );
    let said = refused(&clone.diff("", &["diff", first.trim()]));
    assert!(said.contains("FLICK-P025"), "{said}");
    assert!(said.contains("git fetch --unshallow"), "{said}");
}

#[test]
fn a_nested_project_is_compared_with_its_uncommitted_files() {
    let repository = Repository::new("diff_nested");
    let project = "apps/my lib";
    repository.write("apps/my lib/flick.toml", CONFIG);
    repository.write("apps/my lib/src/Lib/Api.fl", GREET);
    let gone = "module Lib.Gone exposing (one)\n\none : Int\nlet one = 1\n";
    repository.write("apps/my lib/src/Lib/Gone.fl", gone);
    let staged = "module Lib.Staged exposing (two)\n\ntwo : Int\nlet two = 2\n";
    repository.write("apps/my lib/src/Lib/Staged.fl", staged);
    repository.commit("v1");
    let hook = "#!/bin/sh\necho ran >> \"$(git rev-parse --git-common-dir)/hook\"\n";
    for name in ["post-checkout", "post-index-change"] {
        #[cfg(unix)]
        write_script(&repository.dir.join(".git/hooks").join(name), hook);
        #[cfg(not(unix))]
        repository.write(&format!(".git/hooks/{name}"), hook);
    }

    repository.write("apps/my lib/src/Lib/Api.fl", GREET_TIMES);
    fs::remove_file(repository.dir.join("apps/my lib/src/Lib/Gone.fl")).expect("deleted");
    let text = staged.replace("two : Int", "two : Float");
    repository.write("apps/my lib/src/Lib/Staged.fl", &text);
    git(&repository.dir, &["add", "apps/my lib/src/Lib/Staged.fl"]);
    let _ = fs::remove_file(repository.dir.join(".git/hook"));
    let new = "module Lib.New exposing (three)\n\nthree : Int\nlet three = 3\n";
    repository.write("apps/my lib/src/Lib/New.fl", new);

    let wanted = format!(
        "API changes since v1:\n\nLib.Api\n{GREET_CHANGED}\nLib.Gone\n  MAJOR  removed module Lib.Gone\n\nLib.New\n  MINOR  added module Lib.New\n\nLib.Staged\n  MAJOR  changed value two\n           was: Int\n           now: Float\n\nThis is a MAJOR change\n"
    );
    let before = repository.state();
    // two at once, one of them from the top of the repository
    let runs = [
        repository.flick(project, &["diff", "v1"]),
        repository.flick("", &["diff", "v1", "--project", project]),
    ]
    .map(|mut flick| flick.spawn().expect("flick runs"));
    for run in runs {
        let out = run.wait_with_output().expect("flick ends");
        assert_eq!(printed(&out), wanted);
    }
    assert_eq!(repository.state(), before);
    repository.nothing_left();
    assert!(!repository.dir.join(".git/hook").exists(), "a hook ran");
}

#[test]
fn an_error_of_the_commit_is_shown_in_its_files() {
    let repository = Repository::new("diff_broken");
    repository.write("README.md", "nothing yet\n");
    repository.commit("v0");
    repository.write("app/flick.toml", CONFIG);
    let broken = GREET.replace("= name", "= 1");
    repository.write("app/src/Lib/Api.fl", &broken);
    repository.commit("v1");
    repository.write("app/src/Lib/Api.fl", GREET);

    let said = refused(&repository.diff("app", &["diff", "v1"]));
    assert!(said.contains("v1:app/src/Lib/Api.fl:4:18"), "{said}");
    let said = refused(&repository.diff("app", &["diff", "v0"]));
    assert!(said.contains("FLICK-P025"), "{said}");
    assert!(said.contains("`v0` has no `app/flick.toml`"), "{said}");
}

#[test]
fn a_commit_reads_no_library_of_the_working_tree() {
    let repository = Repository::new("diff_libraries");
    let depends =
        |path: &str| format!("{CONFIG}\n[dependencies]\nnames = {{ path = \"{path}\" }}\n");
    let library = "schema-version = 1\n\n[package]\nname = \"names\"\nversion = \"0.1.0\"\n\n[project]\nkind = \"lib\"\n";
    let names = |of: &str| format!("module Names exposing (Name)\n\ntype alias Name = {of}\n");
    let uses = "module Lib.Api exposing (greet)\n\nimport Names\n\ngreet : Names.Name -> Names.Name\nlet greet name = name\n";
    repository.write("app/flick.toml", &depends("../names"));
    repository.write("app/src/Lib/Api.fl", uses);
    repository.write("names/flick.toml", library);
    repository.write("names/src/Names.fl", &names("String"));
    repository.commit("v1");
    repository.write("names/src/Names.fl", &names("Int"));
    let said = printed(&repository.diff("app", &["diff", "v1"]));
    assert!(said.contains("was: String -> String"), "{said}");
    assert!(said.contains("now: Int -> Int"), "{said}");

    // the library is there now, but the commit does not have it
    repository.write(".gitignore", "/names\n");
    git(
        &repository.dir,
        &["rm", "-r", "--cached", "--quiet", "names"],
    );
    repository.commit("v2");
    let said = refused(&repository.diff("app", &["diff", "v2"]));
    assert!(said.contains("v2:"), "{said}");

    let outside = repository.dir.with_file_name("names");
    fs::create_dir_all(outside.join("src")).expect("a directory");
    fs::write(outside.join("flick.toml"), library).expect("a file");
    fs::write(outside.join("src/Names.fl"), names("Int")).expect("a file");
    let absolute = outside.to_string_lossy().replace('\\', "/");
    for (tag, path) in [("v3", "../../names"), ("v4", &absolute)] {
        repository.write("app/flick.toml", &depends(path));
        repository.commit(tag);
        let said = refused(&repository.diff("app", &["diff", tag]));
        assert!(said.contains("FLICK-P025"), "{said}");
        let why = format!("`{tag}` takes `names` from `{path}`, which is outside the repository");
        assert!(said.contains(&why), "{said}");
    }

    #[cfg(unix)]
    {
        symlink(&outside, repository.dir.join("linked")).expect("a link");
        repository.write("app/flick.toml", &depends("../linked"));
        repository.commit("v5");
        let said = refused(&repository.diff("app", &["diff", "v5"]));
        assert!(said.contains("which is outside the repository"), "{said}");
    }
}

#[test]
fn a_package_only_the_commit_locks_is_reported() {
    let repository = Repository::new("diff_locked");
    let hash = "0".repeat(64);
    let config = format!(
        "{CONFIG}\n[dependencies]\nnames = {{ url = \"https://example.com/names.tgz\", sha256 = \"{hash}\" }}\n"
    );
    repository.write("flick.toml", &config);
    repository.write("src/Lib/Api.fl", GREET);
    repository.commit("v1");
    repository.write("flick.toml", CONFIG);
    let said = refused(&repository.diff("", &["diff", "v1"]));
    assert!(said.contains("FLICK-P034"), "{said}");
    assert!(said.contains("v1:flick.toml"), "{said}");
    assert!(said.contains("git worktree add ../baseline v1"), "{said}");
}

/// `flick diff v1` with a `git` that does `instead` of reading the commit
/// into a directory.
#[cfg(unix)]
fn with_git(repository: &Repository, instead: &str) -> Command {
    let tools = repository.temporary.with_file_name("tools");
    fs::create_dir_all(&tools).expect("a directory");
    let path = env::var_os("PATH").expect("a path");
    let real = env::split_paths(&path)
        .map(|dir| dir.join("git"))
        .find(|git| git.is_file())
        .expect("git");
    let script = format!(
        "#!/bin/sh\ncase \" $* \" in *\" read-tree \"*) {instead};; esac\nexec '{}' \"$@\"\n",
        real.display()
    );
    write_script(&tools.join("git"), &script);
    let mut dirs = vec![tools];
    dirs.extend(env::split_paths(&path));
    let mut flick = repository.flick("", &["diff", "v1"]);
    flick.env("PATH", env::join_paths(dirs).expect("a path"));
    flick
}

#[cfg(unix)]
#[test]
fn a_run_that_fails_or_is_stopped_leaves_nothing() {
    let repository = Repository::new("diff_stopped");
    repository.write("flick.toml", CONFIG);
    repository.write("src/Lib/Api.fl", GREET);
    repository.commit("v1");
    let before = repository.state();

    let half = "mkdir \"$GIT_WORK_TREE/src\"; echo no space left >&2; exit 128";
    let out = with_git(&repository, half).output().expect("flick runs");
    let said = refused(&out);
    assert!(said.contains("FLICK-P025"), "{said}");
    assert!(said.contains("no space left"), "{said}");
    assert_eq!(repository.state(), before);
    repository.nothing_left();

    for (signal, code) in [("INT", 130), ("TERM", 143)] {
        let started = repository.temporary.with_file_name("started");
        let _ = fs::remove_file(&started);
        let wait = format!("touch '{}'; exec sleep 20", started.display());
        let run = with_git(&repository, &wait).spawn().expect("flick runs");
        while !started.exists() {
            thread::sleep(Duration::from_millis(10));
        }
        let pid = run.id().to_string();
        let sent = Command::new("kill").args(["-s", signal, &pid]).status();
        assert!(sent.expect("kill runs").success());
        // the `sleep` that `flick` left holds its output open
        let mut run = run;
        let status = run.wait().expect("flick ends");
        assert_eq!(status.code(), Some(code), "{signal}");
        assert_eq!(repository.state(), before);
        repository.nothing_left();
    }
}
