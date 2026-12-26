//! The record of a run of tests that passed: what it wrote, kept under
//! everything the run depends on, so that the same run is not made again.
//! A failure, a timeout and a cancelled run leave no record.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::{env, fs, io};

use flick_core::project::config::TestConfig;
use flick_core::project::{Project, cache as project_cache};
use serde::Serialize;
use serde::de::DeserializeOwned;
use sha2::{Digest, Sha256};
use tracing::debug;

use super::reads::Reads;
use crate::args::{GlobalArguments, TestArguments};
use crate::artifact::Artifact;
use crate::cache::{files_under, verified};
use crate::child::{self, Written};
use crate::progress::{Mode, Progress};
use crate::saved;

/// The records of a project, inside `.flick`.
pub(crate) const DIR: &str = "verdicts";
const KEPT: usize = 64;
/// The size past which the output of a run is not kept.
const OUTPUT_LIMIT: usize = 8 << 20;

const READS_RECORD: &str = "test-reads-cbor-v1";
const VERDICT_RECORD: &str = "test-verdict-cbor-v1";

/// Variables that change what Node or a Go binary does before a test asks.
const RUNTIME: [&str; 10] = [
    "NODE_OPTIONS",
    "NODE_PATH",
    "NODE_ENV",
    "GODEBUG",
    "GOMAXPROCS",
    "GOGC",
    "GOMEMLIMIT",
    "TZ",
    "LANG",
    "LC_ALL",
];

/// Variables a process needs to start and find its directories.
const HOST: [&str; 10] = [
    "PATH",
    "HOME",
    "USERPROFILE",
    "TMPDIR",
    "TEMP",
    "TMP",
    "SYSTEMROOT",
    "SYSTEMDRIVE",
    "COMSPEC",
    "PATHEXT",
];

/// What the build of a run says about running it again.
pub(super) struct Build {
    root: PathBuf,
    config: TestConfig,
    reads: Result<Reads, String>,
    artifacts: [u8; 32],
}

impl Build {
    /// A build that was just compiled: `reads` is kept beside its key, as a
    /// restored one is not compiled again.
    pub(super) fn compiled(
        project: &Project,
        key: &str,
        reads: Result<Reads, String>,
        artifacts: &[Artifact],
    ) -> Self {
        save(&project.root, READS_RECORD, key, &reads);
        Self::of(project, reads, artifacts)
    }

    /// A build restored from the cache by `key`.
    pub(super) fn restored(project: &Project, key: &str, artifacts: &[Artifact]) -> Self {
        let reads = load(&project.root, READS_RECORD, key)
            .unwrap_or_else(|| Err("what this build reads is not recorded".to_owned()));
        Self::of(project, reads, artifacts)
    }

    fn of(project: &Project, reads: Result<Reads, String>, artifacts: &[Artifact]) -> Self {
        let mut hash = Sha256::new();
        for artifact in artifacts {
            part(&mut hash, artifact.path.as_bytes());
            part(&mut hash, &artifact.contents);
        }
        Self {
            root: project.root.clone(),
            config: project.config.test.clone(),
            reads,
            artifacts: hash.finalize().into(),
        }
    }

    /// Leaves `command` the variables `[test] env` declares, when it is
    /// declared, beside those of the host and of its launch.
    #[cfg(feature = "wasm-backends")]
    pub(super) fn declare_environment(&self, command: &mut Command) {
        let Some(declared) = &self.config.env else {
            return;
        };
        let launch: Vec<_> = (command.get_envs())
            .filter_map(|(name, value)| Some((name.to_owned(), value?.to_owned())))
            .collect();
        let kept: Vec<_> = (RUNTIME.iter().chain(&HOST).copied())
            .chain(declared.iter().map(String::as_str))
            .filter_map(|name| Some((name, env::var_os(name)?)))
            .collect();
        command.env_clear().envs(kept).envs(launch);
    }

    /// The key of the run `command` makes, or why its result may differ
    /// from the last one.
    pub(super) fn key(
        &self,
        command: &Command,
        options: &TestArguments,
        global: &GlobalArguments,
    ) -> Result<String, String> {
        let reads = self.reads.clone()?;
        if reads.seed && options.seed.is_none() {
            return Err("property tests draw a new seed: `--seed` fixes it".to_owned());
        }
        let mut hash = Sha256::new();
        part(&mut hash, &self.artifacts);
        // `--diagnostics` changes how the errors of a run are written
        part(&mut hash, format!("{:?}", global.diagnostics).as_bytes());
        for word in [command.get_program()]
            .into_iter()
            .chain(command.get_args())
        {
            part(&mut hash, word.as_encoded_bytes());
        }
        // relative paths, and the paths in stack traces
        let directory = env::current_dir().map_err(|e| e.to_string())?;
        part(&mut hash, directory.as_os_str().as_encoded_bytes());
        for name in RUNTIME {
            variable(&mut hash, name);
        }
        if reads.environment {
            let Some(declared) = &self.config.env else {
                return Err(
                    "the tests read the environment, and `[test] env` declares no variables"
                        .to_owned(),
                );
            };
            for name in HOST.into_iter().chain(declared.iter().map(String::as_str)) {
                variable(&mut hash, name);
            }
        }
        if reads.files {
            let Some(inputs) = &self.config.inputs else {
                return Err(
                    "the tests read or write files, and `[test] inputs` declares none".to_owned(),
                );
            };
            for input in inputs {
                contents(&mut hash, &self.root.join(input))?;
            }
        }
        Ok(format!("{:x}", hash.finalize()))
    }

    /// Writes what the run of `key` wrote, if one passed.
    pub(super) fn replay(&self, key: &str, global: &GlobalArguments, mode: Mode) -> bool {
        let Some(written) = load::<Written>(&self.root, VERDICT_RECORD, key) else {
            debug!(rerun = "no run with the same inputs has passed");
            return false;
        };
        Progress::new(mode).stage("Reusing test verdict");
        child::show(&written, global, super::STDERR);
        true
    }

    /// Keeps `written` as the run of `key` that passed.
    pub(super) fn passed(&self, key: &str, written: &Written) {
        if written.iter().map(|w| w.bytes.len()).sum::<usize>() <= OUTPUT_LIMIT {
            save(&self.root, VERDICT_RECORD, key, written);
        }
    }

    /// A run of `key` did not pass: an earlier one that did stands no more.
    pub(super) fn failed(&self, key: &str) {
        let _ = fs::remove_file(path(&self.root, VERDICT_RECORD, key));
    }
}

/// Adds one length-framed part.
fn part(hash: &mut Sha256, bytes: &[u8]) {
    hash.update((bytes.len() as u64).to_le_bytes());
    hash.update(bytes);
}

/// Adds the variable `name`; one that is unset differs from an empty one.
fn variable(hash: &mut Sha256, name: &str) {
    let value = env::var_os(name);
    part(hash, name.as_bytes());
    part(hash, if value.is_some() { b"set" } else { b"unset" });
    part(hash, value.unwrap_or_default().as_encoded_bytes());
}

/// Adds the file at `input`, or every file under the directory; what is not
/// there differs from an empty file.
fn contents(hash: &mut Sha256, input: &Path) -> Result<(), String> {
    let mut files = Vec::new();
    if input.is_dir() {
        files_under(input, &mut files);
        part(hash, b"directory");
    } else {
        files.push(input.to_path_buf());
        part(hash, b"file");
    }
    for file in files {
        part(hash, file.as_os_str().as_encoded_bytes());
        match fs::read(&file) {
            Ok(bytes) => {
                part(hash, b"read");
                part(hash, &bytes);
            }
            Err(error) if error.kind() == io::ErrorKind::NotFound => part(hash, b"absent"),
            Err(error) => {
                return Err(format!(
                    "cannot read the input `{}`: {error}",
                    file.display()
                ));
            }
        }
    }
    Ok(())
}

fn directory(root: &Path) -> PathBuf {
    root.join(project_cache::DIR).join(DIR)
}

/// The records of both kinds share a directory, so the kind is in the name.
fn path(root: &Path, kind: &str, key: &str) -> PathBuf {
    let name = format!("{:x}", Sha256::digest(format!("{kind}\n{key}")));
    directory(root).join(name)
}

/// A failure to save only means the next run is made.
fn save(root: &Path, kind: &str, key: &str, value: &impl Serialize) {
    let mut bytes = Vec::new();
    if ciborium::into_writer(value, &mut bytes).is_ok() {
        let _ = verified::write(&path(root, kind, key), kind, key, bytes);
        saved::keep_newest(&directory(root), KEPT);
    }
}

fn load<T: DeserializeOwned>(root: &Path, kind: &str, key: &str) -> Option<T> {
    // CBOR adds a few bytes to each piece of the output
    let bytes = verified::read(&path(root, kind, key), kind, key, 2 * OUTPUT_LIMIT)?;
    ciborium::from_reader(&*bytes).ok()
}
