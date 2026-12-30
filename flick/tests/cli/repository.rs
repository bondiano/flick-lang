//! A Git repository for the commands that compare one of its commits with the
//! working tree.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

pub(crate) fn git(dir: &Path, args: &[&str]) -> String {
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
pub(crate) struct Repository {
    pub(crate) dir: PathBuf,
    pub(crate) temporary: PathBuf,
}

impl Repository {
    pub(crate) fn new(name: &str) -> Self {
        let home = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
        let _ = fs::remove_dir_all(&home);
        // both paths have a space
        let (dir, temporary) = (home.join("the repository"), home.join("temporary files"));
        fs::create_dir_all(&dir).expect("a directory");
        fs::create_dir_all(&temporary).expect("a directory");
        git(&dir, &["init", "--quiet"]);
        Self { dir, temporary }
    }

    pub(crate) fn write(&self, path: &str, text: &str) {
        let path = self.dir.join(path);
        fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
        fs::write(path, text).expect("a file");
    }

    pub(crate) fn commit(&self, tag: &str) {
        git(&self.dir, &["add", "."]);
        git(&self.dir, &["commit", "--quiet", "-m", tag]);
        git(&self.dir, &["tag", tag]);
    }

    pub(crate) fn flick(&self, inside: &str, args: &[&str]) -> Command {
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
    pub(crate) fn state(&self) -> (Vec<u8>, [String; 4]) {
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

    /// Runs `flick` and checks what it left behind.
    pub(crate) fn run(&self, inside: &str, args: &[&str]) -> Output {
        let before = self.state();
        let out = self.flick(inside, args).output().expect("flick runs");
        assert_eq!(self.state(), before, "{args:?}");
        self.nothing_left();
        out
    }

    pub(crate) fn nothing_left(&self) {
        let left: Vec<_> = fs::read_dir(&self.temporary)
            .expect("the temporary directory")
            .map(|entry| entry.expect("an entry").file_name())
            .collect();
        assert!(left.is_empty(), "{left:?}");
    }
}
