//! The cases of tests/run on Flick's own runtime, and when what a program
//! prints shows, on it as on Go.

use std::collections::HashMap;
use std::io::{BufRead, BufReader, Read};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};
use std::sync::mpsc;
use std::time::{Duration, Instant};
use std::{env, fs, thread};

use flick_test_support::files as fixture_files;

use super::{
    assert_go, build_case, jobs, listed_cases, parallel, portable, program, run_case,
    run_case_with, shard, trace,
};

/// How long a case not in `rt.txt` may run: some never end on this runtime.
const UNLISTED_LIMIT: Duration = Duration::from_secs(30);

/// What `command` printed and how it ended; after `limit` it is killed and
/// what it printed is dropped, as a pipe a child of it holds may never close.
pub fn output_within(command: &mut Command, limit: Option<Duration>) -> Output {
    const NODE: &str = "the program runs: `node` (Node.js >= 24.18.0) is on PATH for JS";
    let Some(limit) = limit else {
        return command.output().expect(NODE);
    };
    let mut child = command
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect(NODE);
    let read = |pipe: Option<Box<dyn Read + Send>>| {
        thread::spawn(move || {
            let mut bytes = Vec::new();
            if let Some(mut pipe) = pipe {
                let _ = pipe.read_to_end(&mut bytes);
            }
            bytes
        })
    };
    let stdout = read(
        child
            .stdout
            .take()
            .map(|p| Box::new(p) as Box<dyn Read + Send>),
    );
    let stderr = read(
        child
            .stderr
            .take()
            .map(|p| Box::new(p) as Box<dyn Read + Send>),
    );
    let deadline = Instant::now() + limit;
    loop {
        if let Some(status) = child.try_wait().expect("the program is awaited") {
            let joined = |t: thread::JoinHandle<Vec<u8>>| t.join().expect("a pipe is read");
            return Output {
                status,
                stdout: joined(stdout),
                stderr: joined(stderr),
            };
        }
        if Instant::now() >= deadline {
            let _ = child.kill();
            let status = child.wait().expect("the program is awaited");
            return Output {
                status,
                stdout: Vec::new(),
                stderr: b"stopped: it ran out of time".to_vec(),
            };
        }
        thread::sleep(Duration::from_millis(20));
    }
}

/// The cases of `tests/run/rt.txt` on Flick's own runtime, in both profiles,
/// each trace checked by the monitor, and every other case of tests/run in
/// debug, which must fail: one that passes is reported, so it joins the list,
/// as `known_gaps.txt` reports a gap that passes. Its own test: no other run
/// builds for it. `FLICK_E2E_SHARD` splits the listed cases and the others,
/// each on its own.
#[test]
#[ignore = "needs Node and `pnpm install`; run `just conformance-rt`"]
fn rt_cases() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let root = repo.join("tests/run");
    let only = env::var("FLICK_E2E_ONLY").ok();
    // by the path, as `run_cases` and the unlisted cases below are selected:
    // a part the list does not spell, `tests/run/`, selects the same cases
    let listed: Vec<PathBuf> = listed_cases(&root, "rt.txt")
        .into_iter()
        .map(|c| root.join(format!("{c}.fl")))
        .filter(|c| {
            only.as_ref()
                .is_none_or(|o| o.split(',').any(|p| c.to_string_lossy().contains(p)))
        })
        .collect();
    // a shard runs its part of the list, and what the list lacks is told
    // from all of it: a case of another shard is not an unlisted one
    let mut cases = listed.clone();
    shard(&mut cases);
    let out_root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("e2e-rt");
    let mut report = Vec::new();
    // what the debug run of each case projects its trace to
    let mut projections: HashMap<PathBuf, String> = HashMap::new();
    for profile in ["debug", "release"] {
        let results = parallel(&cases, jobs(), |case| {
            let rel = case.strip_prefix(&root).expect("case under root");
            // `../rt/x` stays under the profile's directory, which may not exist yet
            let under = rel.strip_prefix("..").unwrap_or(rel);
            let out_dir = out_root.join(profile).join(under.with_extension(""));
            let ran = run_case_with(
                case,
                rel,
                &out_dir,
                "js",
                profile,
                &["--runtime", "rt"],
                None,
            );
            (
                ran.problem
                    .map(|p| format!("{} ({profile}):\n{p}", rel.display())),
                ran.projection,
            )
        });
        for (case, (problem, projection)) in cases.iter().zip(results) {
            report.extend(problem);
            if let ("debug", Some(p)) = (profile, projection) {
                projections.insert(case.clone(), p);
            }
        }
    }
    // the same laws on the same programs: what Go's trace projects to agrees
    let portable = portable(&root);
    let on_go: Vec<PathBuf> = cases
        .iter()
        .filter(|case| projections.contains_key(*case))
        .filter(|case| {
            let rel = case.strip_prefix(&root).expect("case under root");
            portable.contains(&rel.with_extension("").to_string_lossy().replace('\\', "/"))
        })
        .cloned()
        .collect();
    // the cases of tests/rt run on Go too, against their own expectations: the
    // depth of a tail call and a chain of wakes is no matter of one runtime
    let own: Vec<PathBuf> = cases
        .iter()
        .filter(|case| {
            case.strip_prefix(&root)
                .is_ok_and(|r| r.starts_with("../rt"))
        })
        .cloned()
        .collect();
    if !on_go.is_empty() || !own.is_empty() {
        assert_go();
    }
    let on_own = parallel(&own, jobs(), |case| {
        let rel = case.strip_prefix(&root).expect("case under root");
        let name = case.file_stem().expect("a case has a name");
        let out_dir = out_root.join("go-own").join(name);
        run_case(case, rel, &out_dir, "go", "debug")
            .problem
            .map(|p| format!("{} (Go):\n{p}", rel.display()))
    });
    report.extend(on_own.into_iter().flatten());
    let differing = parallel(&on_go, jobs(), |case| {
        let rel = case.strip_prefix(&root).expect("case under root");
        let out_dir = out_root.join("go").join(rel.with_extension(""));
        let ran = run_case(case, rel, &out_dir, "go", "debug");
        match (projections.get(case), &ran.projection) {
            (Some(rt), Some(go)) => trace::differ(rt, go),
            _ => ran.problem,
        }
        .map(|p| format!("{} (Go against rt):\n{p}", rel.display()))
    });
    report.extend(differing.into_iter().flatten());
    println!(
        "rt target: {} cases, both profiles; {} projections against Go; {} of tests/rt on Go",
        cases.len(),
        on_go.len(),
        own.len()
    );
    report.extend(unlisted_passing(&root, &listed, only.as_deref(), &out_root));
    assert!(report.is_empty(), "e2e mismatches:\n{}", report.join("\n"));
}

/// The cases of tests/run under `root` that `listed` lacks, run in debug: a
/// report of each that passes, which then holds the runtime from now on.
fn unlisted_passing(
    root: &Path,
    listed: &[PathBuf],
    only: Option<&str>,
    out_root: &Path,
) -> Vec<String> {
    let started = Instant::now();
    let all = fixture_files(root, "fl");
    let mut unlisted: Vec<PathBuf> = all
        .into_iter()
        .filter(|c| !listed.contains(c))
        .filter(|c| only.is_none_or(|o| o.split(',').any(|p| c.to_string_lossy().contains(p))))
        .collect();
    shard(&mut unlisted);
    let passing = parallel(&unlisted, jobs(), |case| {
        let rel = case.strip_prefix(root).expect("case under root");
        let out_dir = out_root.join("unlisted").join(rel.with_extension(""));
        let limit = Some(UNLISTED_LIMIT);
        let ran = run_case_with(
            case,
            rel,
            &out_dir,
            "js",
            "debug",
            &["--runtime", "rt"],
            limit,
        );
        ran.problem.is_none().then(|| {
            let rel = rel.with_extension("");
            let rel = rel.display();
            format!("{rel}: passes on Flick's own runtime: add it to tests/run/rt.txt")
        })
    });
    println!(
        "rt target: {} other cases in debug, in {:.0?}",
        unlisted.len(),
        started.elapsed()
    );
    passing.into_iter().flatten().collect()
}

/// Flick's own runtime and the go target: a name, and what `flick build`
/// emits for each.
const TARGETS: [(&str, &str); 2] = [("rt", "js"), ("Go", "go")];

/// A program that prints a line and then sleeps for ten minutes.
const SLEEPING: &str = "module App.Main exposing (main)

import Host
import Platform
import Duration
import Effect

main : Unit ->{Host.Console, Async; AppError} Unit
let main () =
  Platform.stdout_line \"before the sleep\"
  match Duration.minutes 10 with
  | Ok d -> Effect.sleep d
  | Err _ -> ()
  Platform.stdout_line \"after the sleep\"
";

/// A program that prints lines and waits for a signal; its scope prints
/// `cleanup` as it closes.
#[cfg(unix)]
const WAITING: &str = "module App.Main exposing (main)

import Host
import Platform
import Resource
import Effect

main : Unit ->{Host.Console, Async; AppError} Unit
let main () =
  Platform.stdout_line \"one\"
  Platform.stdout_line \"two\"
  scope {
    Resource.acquire_release (task { Platform.stdout_line \"started\" }) (fun _ -> Platform.stdout_line \"cleanup\")
    Effect.never ()
  }
";

/// `source` built in debug for `emit`, on Flick's own runtime for JS, as
/// the program to run; `name` names its files under the output directory.
fn built(name: &str, emit: &str, source: &str) -> Command {
    let out_root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("e2e-rt-stdout");
    fs::create_dir_all(&out_root).expect("the output directory is made");
    let case = out_root.join(format!("{name}.fl"));
    fs::write(&case, source).expect("the program is written");
    let out_dir = out_root.join(name).join(emit);
    let flags: &[&str] = if emit == "go" {
        &[]
    } else {
        &["--runtime", "rt"]
    };
    if let Some(problem) = build_case(&case, &out_dir, emit, "debug", flags).problem {
        panic!("{name} ({emit}):\n{problem}");
    }
    program(&out_dir, emit)
}

/// The lines of the child's stdout as they come.
fn lines(child: &mut Child) -> mpsc::Receiver<String> {
    let (tx, rx) = mpsc::channel();
    let stdout = child.stdout.take().expect("piped stdout");
    thread::spawn(move || {
        for line in BufReader::new(stdout).lines().map_while(Result::ok) {
            if tx.send(line).is_err() {
                break;
            }
        }
    });
    rx
}

/// A program that prints a line and then sleeps shows the line while it
/// sleeps: stdout is written out before a fiber waits on a timer.
#[test]
#[ignore = "needs Node, Go and `pnpm install`; run `just e2e-tests`"]
fn a_line_shows_before_a_sleep_ends() {
    assert_go();
    for (target, emit) in TARGETS {
        let mut child = built("sleeping", emit, SLEEPING)
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .expect("the program runs");
        let first = lines(&mut child).recv_timeout(Duration::from_mins(1));
        // a sleep of ten minutes has not ended yet
        let sleeping = child.try_wait().expect("the program is polled").is_none();
        let _ = child.kill();
        let _ = child.wait();
        assert_eq!(first.as_deref(), Ok("before the sleep"), "{target}");
        assert!(sleeping, "{target}: the program ended before its sleep did");
    }
}

/// After SIGINT a program keeps every line it printed, and those its
/// cleanup prints, and exits with 130: stdout is written out as `main`
/// ends after a signal too. Windows has no signal to send another process.
#[cfg(unix)]
#[test]
#[ignore = "needs Node, Go and `pnpm install`; run `just e2e-tests`"]
fn lines_outlive_an_interrupt() {
    assert_go();
    for (target, emit) in TARGETS {
        let mut child = built("waiting", emit, WAITING)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("the program runs");
        let rx = lines(&mut child);
        let mut seen: Vec<String> = Vec::new();
        // the program waits for a signal once its scope has started
        while seen.last().is_none_or(|line| line != "started") {
            match rx.recv_timeout(Duration::from_mins(1)) {
                Ok(line) => seen.push(line),
                Err(e) => panic!("{target}: no line `started` after {seen:?}: {e}"),
            }
        }
        let sent = Command::new("kill")
            .args(["-s", "INT", &child.id().to_string()])
            .status();
        assert!(sent.is_ok_and(|s| s.success()), "kill");
        // up to the end of stdout
        while let Ok(line) = rx.recv_timeout(Duration::from_mins(1)) {
            seen.push(line);
        }
        let status = child.wait().expect("the program is awaited");
        let mut stderr = String::new();
        if let Some(mut pipe) = child.stderr.take() {
            let _ = pipe.read_to_string(&mut stderr);
        }
        assert_eq!(
            seen,
            ["one", "two", "started", "cleanup"],
            "{target}: {stderr}"
        );
        assert_eq!(status.code(), Some(130), "{target}: {stderr}");
    }
}
