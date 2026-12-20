//! `flick repl --replay <file>`: runs a transcript in a fresh temporary
//! project and checks each step's expectations (`#1533`).

use std::io::{self, Write};
use std::path::{self, Path, PathBuf};
use std::process::{self, ExitCode};
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use std::{env, fs};

use super::config::ReplConfig;
use super::transcript::{
    ExpectKind, Input, Pins, ProjectFile, STASH_HEADER, Step, Transcript, parse_transcript,
};
use super::{
    DispatchOutcome, DispatchState, InterruptHandle, ReplEngine, SessionMode, dispatch_input,
};

/// The per-step timeout, the same as `--eval`'s.
const STEP_TIMEOUT: Duration = Duration::from_secs(60);

/// Replays the transcript at `path`. Exits `0` when every step meets its
/// expectations, `1` naming the first step that does not or pinned code
/// that does not load, and `2` when the transcript cannot be read or set up.
/// `open_engine` gets the transcript's pins, its store resolved against the
/// transcript's directory.
pub fn run_replay<E, WOut, WErr>(
    path: &Path,
    open_engine: impl FnOnce(&Pins) -> Result<E, ExitCode>,
    stdout: &mut WOut,
    stderr: &mut WErr,
    interrupt: &InterruptHandle,
) -> ExitCode
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    let transcript = match read_transcript(path) {
        Ok(transcript) => transcript,
        Err(message) => {
            let _ = writeln!(stderr, "error: {message}");
            return ExitCode::from(2);
        }
    };
    let dir = path.parent().unwrap_or_else(|| Path::new(""));
    let pins = Pins {
        store: (transcript.pins.store.as_ref())
            .map(|store| path::absolute(dir.join(store)).unwrap_or_else(|_| dir.join(store))),
        ..transcript.pins.clone()
    };
    let project = match ReplayProject::create(&transcript.files) {
        Ok(project) => project,
        Err(err) => {
            let _ = writeln!(stderr, "error: cannot set up the replay project: {err}");
            return ExitCode::from(2);
        }
    };
    let mut engine = match open_engine(&pins) {
        Ok(engine) => engine,
        Err(code) => return code,
    };
    if let Some(&(line, _)) = pins.codes.first()
        && let Some((error, true)) = engine.take_startup_error()
    {
        let _ = writeln!(stderr, "{}", error.trim_end());
        let _ = writeln!(
            stderr,
            "replay failed at {}:{line}: the pinned code did not load, so no step ran",
            path.display()
        );
        let _ = engine.shutdown();
        return ExitCode::from(1);
    }
    let mut state = DispatchState::new(
        ReplConfig::default(),
        None,
        false,
        SessionMode::Batch {
            stop_on_error: false,
        },
        Some(STEP_TIMEOUT),
    );
    // Results stay on one line, so expectations compare them whole.
    state.settings.print_width = Some(usize::MAX);
    let passed = run_steps(
        &mut engine,
        &transcript,
        &project.root,
        path,
        &mut state,
        stdout,
        stderr,
        interrupt,
    );
    let shutdown = engine.shutdown();
    drop(project);
    match (passed, shutdown) {
        (Ok(true), Ok(())) => ExitCode::SUCCESS,
        (Ok(false), _) => ExitCode::from(1),
        (Err(err), _) => {
            let _ = writeln!(stderr, "repl I/O error: {err}");
            ExitCode::from(1)
        }
        (Ok(true), Err(err)) => {
            let _ = writeln!(stderr, "error: shutdown failed: {err}");
            ExitCode::from(1)
        }
    }
}

fn read_transcript(path: &Path) -> Result<Transcript, String> {
    let text = fs::read_to_string(path)
        .map_err(|err| format!("failed to read `{}`: {err}", path.display()))?;
    match parse_transcript(&text) {
        None => Err(format!(
            "`{}` is not a REPL transcript: its first line must be `{STASH_HEADER}`",
            path.display()
        )),
        Some(parsed) => parsed.map_err(|err| err.describe(path)),
    }
}

#[expect(clippy::too_many_arguments, reason = "replay session state")]
fn run_steps<E, WOut, WErr>(
    engine: &mut E,
    transcript: &Transcript,
    root: &Path,
    path: &Path,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
    interrupt: &InterruptHandle,
) -> io::Result<bool>
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    let mut replayed = 0usize;
    for (index, step) in transcript.steps.iter().enumerate() {
        replayed += 1;
        let (label, verdict) = match step {
            Step::Edit(file) => (
                format!("-- edit: {}", file.path.display()),
                write_file(root, file)
                    .map_err(|err| (file.line, format!("cannot write it: {err}"))),
            ),
            Step::Input(input) => {
                let mut out = Vec::new();
                let mut err = Vec::new();
                let outcome = dispatch_input(
                    engine,
                    &input.text,
                    None,
                    state,
                    &mut out,
                    &mut err,
                    interrupt,
                )?;
                stdout.write_all(&out)?;
                stderr.write_all(&err)?;
                let printed = String::from_utf8_lossy(&out);
                let result = state.last_result.as_deref().unwrap_or(printed.trim_end());
                let verdict = check(
                    input,
                    state.last_failed,
                    result,
                    &String::from_utf8_lossy(&err),
                );
                let label = input.text.lines().next().unwrap_or_default().to_owned();
                if outcome == DispatchOutcome::Quit && verdict.is_ok() {
                    break;
                }
                (label, verdict)
            }
        };
        if let Err((line, message)) = verdict {
            stdout.flush()?;
            writeln!(
                stderr,
                "replay failed at {}:{line}, step {} `{label}`: {message}",
                path.display(),
                index + 1,
            )?;
            return Ok(false);
        }
    }
    writeln!(
        stdout,
        "replayed {replayed} step(s) from {}: every expectation met",
        path.display()
    )?;
    stdout.flush()?;
    Ok(true)
}

/// Checks one step against its expectations, returning the line and reason
/// of the first one it misses. `result` is the printed `value : Type` (or a
/// command's output) and `diagnostics` the step's stderr.
fn check(
    input: &Input,
    failed: bool,
    result: &str,
    diagnostics: &str,
) -> Result<(), (usize, String)> {
    let may_fail = input
        .expects
        .iter()
        .any(|e| matches!(e.kind, ExpectKind::Failure | ExpectKind::Diagnostic(_)));
    if failed && !may_fail {
        return Err((
            input.line,
            "the step failed; mark an expected failure with `-- expect failure` or `-- expect diagnostic: <CODE>`".to_owned(),
        ));
    }
    let got = || {
        if result.is_empty() {
            "no result".to_owned()
        } else {
            format!("`{result}`")
        }
    };
    for expect in &input.expects {
        let missed = match &expect.kind {
            ExpectKind::Failure if !failed => {
                "expected the step to fail, but it succeeded".to_owned()
            }
            ExpectKind::Diagnostic(code) if !diagnostics.contains(&format!("[{code}]")) => {
                format!("expected diagnostic `{code}`, but the step did not report it")
            }
            ExpectKind::Value(value)
                if result != value && !result.starts_with(&format!("{value} : ")) =>
            {
                format!("expected value `{value}`, got {}", got())
            }
            ExpectKind::Type(ty) if result != ty && !result.ends_with(&format!(" : {ty}")) => {
                format!("expected type `{ty}`, got {}", got())
            }
            _ => continue,
        };
        return Err((expect.line, missed));
    }
    Ok(())
}

/// A fresh temporary directory holding the transcript's files, the working
/// directory while it lives; dropping it restores the old one and deletes it.
struct ReplayProject {
    root: PathBuf,
    previous_dir: Option<PathBuf>,
}

impl ReplayProject {
    fn create(files: &[ProjectFile]) -> io::Result<Self> {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let root = env::temp_dir().join(format!("flick-repl-replay-{}-{nanos}", process::id()));
        fs::create_dir(&root)?;
        let project = Self {
            root,
            previous_dir: env::current_dir().ok(),
        };
        for file in files {
            write_file(&project.root, file)?;
        }
        env::set_current_dir(&project.root)?;
        Ok(project)
    }
}

impl Drop for ReplayProject {
    fn drop(&mut self) {
        if let Some(dir) = &self.previous_dir {
            let _ = env::set_current_dir(dir);
        }
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn write_file(root: &Path, file: &ProjectFile) -> io::Result<()> {
    let path = root.join(&file.path);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::write(path, &file.content)
}
