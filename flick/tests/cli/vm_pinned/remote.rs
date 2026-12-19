//! A pinned program through a remote content store that
//! `FLICK_STORE_REMOTE_POLICY` opts into. A node that holds only the records
//! fetches each missing object once, checks it before keeping it, and then
//! runs without the remote. Bad answers leave a miss, and a refusing or
//! unreachable server never stops a build from local inputs.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, Instant};

use super::server::{Answer, Request, Server};
use super::{ARTIFACT, MAIN, MANIFEST, greet, objects, pin};
use crate::common::project;
use crate::vm::{stderr, stdout};

const POLICY: &str = "FLICK_STORE_REMOTE_POLICY";
const NAMESPACE: &str = "team";

/// Runs flick in `dir` with the policy at `policy` and no other.
fn flick(dir: &Path, policy: Option<&Path>, args: &[&str]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_flick"));
    command.args(args).current_dir(dir).env("PATH", "");
    command
        .env_remove(POLICY)
        .env("FLICK_TEST_STORE_TOKEN", "secret");
    if let Some(policy) = policy {
        command.env(POLICY, policy);
    }
    command.output().expect("flick runs")
}

/// A policy at `path` for the store at `endpoint`, uploading `upload`.
fn policy(path: &Path, endpoint: &str, upload: &[&str], token: bool) -> PathBuf {
    let token_env = token.then_some("FLICK_TEST_STORE_TOKEN");
    let json = serde_json::json!({
        "endpoint": endpoint, "namespace": NAMESPACE, "upload": upload, "token_env": token_env,
    });
    fs::write(path, json.to_string()).expect("a policy");
    path.to_owned()
}

/// A greeter in a project named `name`, pinned into `<name>_store`.
fn pinned(name: &str) -> (PathBuf, PathBuf, String) {
    let files = [("flick.toml", MANIFEST), ("src/Main.fl", MAIN)];
    let dir = project(
        name,
        &[files[0], files[1], ("src/Greet.fl", &greet("hello"))],
    );
    let store = fresh(&dir, "store");
    let root = pin(&dir, &store);
    (dir, store, root)
}

/// An empty directory beside `dir`.
fn fresh(dir: &Path, name: &str) -> PathBuf {
    let path = dir.with_file_name(format!("{}_{name}", dir.display()));
    let _ = fs::remove_dir_all(&path);
    fs::create_dir_all(&path).expect("a directory");
    path
}

/// A store beside `dir` with only the records of `store`: a node that holds
/// no object yet. The image's record stays local until remote mappings are
/// trusted.
fn records_of(dir: &Path, store: &Path, name: &str) -> PathBuf {
    let node = fresh(dir, name);
    copy(&store.join("actions"), &node.join("actions"));
    node
}

fn copy(from: &Path, to: &Path) {
    fs::create_dir_all(to).expect("a directory");
    for entry in fs::read_dir(from).expect("a directory") {
        let path = entry.expect("an entry").path();
        let target = to.join(path.file_name().expect("a name"));
        if path.is_dir() {
            copy(&path, &target);
        } else {
            fs::copy(&path, &target).expect("a copy");
        }
    }
}

fn run(dir: &Path, policy: Option<&Path>, store: &Path, root: &str, more: &[&str]) -> Output {
    let store = store.to_str().expect("a UTF-8 path");
    let mut args = vec!["run", "--target", "vm", "--store", store, "--program", root];
    args.extend(more);
    flick(dir, policy, &args)
}

fn hello(out: &Output) {
    assert_eq!(
        (out.status.code(), stdout(out)),
        (Some(0), "hello\n".into()),
        "{}",
        stderr(out)
    );
}

/// The bytes sent in answer to reads.
fn sent(requests: &[Request]) -> usize {
    requests.iter().map(|request| request.sent).sum()
}

/// The largest artifact object of `store`, the image, by file name.
fn image(store: &Path) -> String {
    let artifacts = objects(store, ARTIFACT);
    let largest = artifacts
        .iter()
        .max_by_key(|path| fs::metadata(path).map(|m| m.len()).ok());
    let name = largest.and_then(|path| path.file_name()).expect("an image");
    name.to_string_lossy().into_owned()
}

#[test]
fn a_fresh_node_fetches_each_missing_object_once_then_runs_without_the_remote() {
    let (dir, store, root) = pinned("vm_remote_fetch");
    let server = Server::start(&store, NAMESPACE, None);
    let up = policy(&dir.join("up.json"), &server.endpoint, &[], false);
    let node = records_of(&dir, &store, "node");

    hello(&run(&dir, Some(&up), &node, &root, &[]));
    let cold = server.take();
    assert!(
        cold.iter().all(|request| request.method == "GET"),
        "{cold:?}"
    );
    let fetched: Vec<_> = (cold.iter())
        .map(|request| request.path.rsplit('/').next())
        .collect();
    let mut once = fetched.clone();
    once.sort_unstable();
    once.dedup();
    assert_eq!(once.len(), fetched.len(), "each object once");
    let kept = objects(&node, "");
    assert_eq!(kept.len(), cold.len(), "{cold:?}");
    for path in &kept {
        let theirs = store.join(path.strip_prefix(&node).expect("in the node"));
        assert_eq!(
            fs::read(path).ok(),
            fs::read(theirs).ok(),
            "{}",
            path.display()
        );
    }
    let bytes: u64 = kept
        .iter()
        .map(|path| fs::metadata(path).expect("kept").len())
        .sum();
    assert_eq!(sent(&cold) as u64, bytes, "the objects' bytes, once");

    hello(&run(&dir, Some(&up), &node, &root, &[]));
    assert!(server.take().is_empty(), "a warm node asks nothing");
    let gone = policy(&dir.join("gone.json"), "http://127.0.0.1:9", &[], false);
    hello(&run(&dir, Some(&gone), &node, &root, &[]));
    assert_eq!(hello_of(&dir), "hello\n", "the clean path prints the same");
}

/// What `flick run --target vm` prints from the sources.
fn hello_of(dir: &Path) -> String {
    stdout(&flick(dir, None, &["run", "--target", "vm"]))
}

#[test]
fn bad_answers_from_the_remote_leave_a_miss_until_the_object_arrives() {
    let (dir, store, root) = pinned("vm_remote_bad");
    let server = Server::start(&store, NAMESPACE, None);
    let up = policy(&dir.join("up.json"), &server.endpoint, &[], false);
    let name = image(&store);
    let bytes = fs::read(objects(&store, &name).pop().expect("the image")).expect("bytes");
    let mut flipped = bytes.clone();
    flipped[bytes.len() / 2] ^= 1;
    let manifest = fs::read(objects(&store, super::MANIFEST_OBJECT).remove(0)).expect("bytes");
    let node = records_of(&dir, &store, "node");
    for (case, answer) in [
        ("truncated", bytes[..bytes.len() / 2].to_vec()),
        ("flipped", flipped),
        ("another object", manifest),
    ] {
        server.answer(Answer::Replace(name.clone(), answer));
        let out = run(&dir, Some(&up), &node, &root, &["--timings"]);
        let err = stderr(&out);
        assert_eq!(out.status.code(), Some(1), "{case}: {err}");
        assert!(
            err.contains("FLICK-P012") && err.contains("missing from the store"),
            "{err}"
        );
        assert!(
            err.contains("Rejected as damaged: remote object 01010e01"),
            "{err}"
        );
        assert!(objects(&node, &name).is_empty(), "{case}: nothing is kept");
    }
    server.answer(Answer::Files);
    hello(&run(&dir, Some(&up), &node, &root, &[]));
    assert_eq!(fs::read(objects(&node, &name).remove(0)).ok(), Some(bytes));
}

#[test]
fn a_local_build_sends_nothing_and_outlasts_a_refusing_or_silent_remote() {
    let (dir, store, root) = pinned("vm_remote_local");
    let server = Server::start(&store, NAMESPACE, None);
    let up = policy(&dir.join("up.json"), &server.endpoint, &["artifact"], false);
    let node = records_of(&dir, &store, "node");
    let store_text = node.to_str().expect("a UTF-8 path");
    let offline = [
        "run",
        "--target",
        "vm",
        "--store",
        store_text,
        "--program",
        &root,
        "--offline",
    ];
    for out in [
        run(&dir, None, &node, &root, &[]),
        flick(&dir, Some(&up), &offline),
    ] {
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    }
    assert!(server.take().is_empty(), "no lookup, no digest disclosed");

    for (answer, waits) in [(Answer::Status(403), false), (Answer::Hang, true)] {
        server.answer(answer);
        let began = Instant::now();
        let other = fresh(&dir, "other");
        assert_eq!(pin_with(&dir, &other, &up), root, "built from local inputs");
        hello(&run(&dir, Some(&up), &other, &root, &[]));
        let out = run(&dir, Some(&up), &node, &root, &[]);
        assert!(
            stderr(&out).contains("which the store lacks"),
            "{}",
            stderr(&out)
        );
        // a silent remote costs one timeout per run, not one per object
        let took = began.elapsed();
        assert!(
            took < Duration::from_secs(if waits { 40 } else { 20 }),
            "{took:?}"
        );
    }
}

/// Pins the project in `dir` into `store` under `policy`; its root.
fn pin_with(dir: &Path, store: &Path, policy: &Path) -> String {
    let store = store.to_str().expect("a UTF-8 path");
    let out = flick(
        dir,
        Some(policy),
        &["build", "--target", "vm", "--store", store],
    );
    assert!(out.status.success(), "{}", stderr(&out));
    stdout(&out)
        .trim()
        .strip_prefix("main ")
        .expect("a root")
        .to_owned()
}

#[test]
fn a_build_uploads_only_the_listed_kinds_for_another_node() {
    let (dir, store, root) = pinned("vm_remote_upload");
    let shared = fresh(&dir, "shared");
    let server = Server::start(&shared, NAMESPACE, Some("secret"));
    let up = policy(&dir.join("up.json"), &server.endpoint, &["artifact"], true);
    pin_with(&dir, &fresh(&dir, "one"), &up);
    let first = server.take();
    let named = |request: &Request| {
        request
            .path
            .rsplit('/')
            .next()
            .unwrap_or_default()
            .to_owned()
    };
    assert!(
        first
            .iter()
            .all(|request| named(request).starts_with(ARTIFACT)),
        "{first:?}"
    );
    assert!(
        first
            .iter()
            .any(|request| request.method == "PUT" && request.received > 0)
    );
    assert!(
        objects(&shared, super::INTERFACE).is_empty(),
        "an unlisted kind stays here"
    );

    pin_with(&dir, &fresh(&dir, "two"), &up);
    let again = server.take();
    assert!(
        again.iter().all(|request| request.method == "HEAD"),
        "{again:?}"
    );

    let all = policy(
        &dir.join("all.json"),
        &server.endpoint,
        &["interface", "body", "artifact", "manifest"],
        true,
    );
    pin_with(&dir, &fresh(&dir, "three"), &all);
    let node = records_of(&dir, &store, "node");
    hello(&run(&dir, Some(&all), &node, &root, &[]));

    let anonymous = policy(
        &dir.join("anonymous.json"),
        &server.endpoint,
        &["artifact"],
        false,
    );
    let refused = records_of(&dir, &store, "refused");
    let out = run(&dir, Some(&anonymous), &refused, &root, &["--timings"]);
    assert!(
        stderr(&out).contains("refused: status 401"),
        "{}",
        stderr(&out)
    );
}
