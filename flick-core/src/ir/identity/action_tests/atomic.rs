//! Publication through a directory under kills, races and restarts. A
//! writer runs as another process of this test program and stops at a
//! [`Point`] of its n-th file: killed there, or paused until the test lets
//! it go on. After a restart a reader sees the earlier complete result, the
//! new one, or a miss, and a sweep collects only what no writer holds.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::env;
use std::fs::{self, File};
use std::io::{self, BufRead, BufReader, Lines, Write};
#[cfg(windows)]
use std::os::windows::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::process::{self, Child, ChildStdout, Command, Stdio};
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::{Duration, SystemTime};

use super::super::package_tests::TempDir;
use super::{action, artifact, bytes};
use crate::ir::identity::store_directory::{Point, interrupt};
use crate::ir::identity::{ActionError, ContentStore, DirectoryHost, StoreError, VerifiedObject};

/// What a writer process publishes and where it stops:
/// `<action> <result> <torn|staged> <n|*> <kill|pause>`.
const WRITER: &str = "FLICK_STORE_WRITER";
const ROOT: &str = "FLICK_STORE_ROOT";
/// The exit code of a writer killed at its point.
pub(super) const KILLED: i32 = 86;
/// What a paused writer prints before it waits for a line on its input.
const PAUSED: &str = "flick-store-writer: paused";

/// Three outputs of the result `label`, one of them large enough that a
/// reader overlaps its write.
pub(super) fn result(label: &str) -> BTreeMap<String, VerifiedObject> {
    [16, 64 << 10, 1 << 20]
        .into_iter()
        .enumerate()
        .map(|(n, len)| {
            let payload: Vec<u8> = format!("{label}:{n}:").bytes().cycle().take(len).collect();
            (format!("{n}.out"), artifact(&payload))
        })
        .collect()
}

/// Publishes as [`WRITER`] says if this process is a writer, and then
/// returns `true`.
pub(super) fn writer() -> bool {
    let Ok(spec) = env::var(WRITER) else {
        return false;
    };
    let [label, outputs, point, n, stop] = spec.split(' ').collect::<Vec<_>>()[..] else {
        panic!("{WRITER}={spec}");
    };
    let point = if point == "torn" {
        Point::Torn
    } else {
        Point::Staged
    };
    let n: Option<usize> = n.parse().ok();
    let kill = stop == "kill";
    let mut input = io::stdin().lines();
    let mut seen = 0;
    interrupt(move |at, _| {
        if at != point {
            return;
        }
        seen += 1;
        if n.is_none_or(|n| seen == n + 1) {
            if kill {
                process::exit(KILLED);
            }
            println!("{PAUSED}");
            let _ = io::stdout().flush();
            let _ = input.next();
        }
    });
    let root = PathBuf::from(env::var_os(ROOT).expect("a root"));
    let host = DirectoryHost::new(&root);
    host.create().expect("a store");
    let store = ContentStore::new(host.leased());
    store
        .publish_action(action(label), &result(outputs))
        .expect("published");
    true
}

/// This test again, as a writer publishing into `root` as `spec` says.
pub(super) fn spawn_writer(root: &Path, spec: &str) -> Command {
    let mut command = Command::new(env::current_exe().expect("the test program"));
    command
        .args([
            "--exact",
            thread::current().name().expect("the test name"),
            "--nocapture",
        ])
        .env(WRITER, spec)
        .env(ROOT, root)
        .stdout(Stdio::null());
    command
}

/// A writer that pauses, with its input and output piped.
pub(super) fn paused_writer(root: &Path, spec: &str) -> (Child, Lines<BufReader<ChildStdout>>) {
    let mut child = (spawn_writer(root, spec))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("a writer");
    let lines = BufReader::new(child.stdout.take().expect("piped")).lines();
    (child, lines)
}

/// Waits until the writer printing `lines` pauses.
pub(super) fn wait_paused(lines: &mut Lines<BufReader<ChildStdout>>) {
    for line in lines.by_ref() {
        if line.expect("a line") == PAUSED {
            return;
        }
    }
    panic!("the writer exited before it paused");
}

pub(super) fn go_on(child: &mut Child) {
    writeln!(child.stdin.as_mut().expect("piped"), "go").expect("the writer goes on");
}

/// Every staging file under `dir`.
fn staged(dir: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(dir) = stack.pop() {
        for entry in fs::read_dir(&dir).into_iter().flatten().flatten() {
            if entry.path().is_dir() {
                stack.push(entry.path());
            } else if entry.file_name().to_string_lossy().starts_with(".staging-") {
                found.push(entry.path());
            }
        }
    }
    found
}

fn age(path: &Path, modified: SystemTime) {
    let file = File::options().write(true).open(path).expect("a file");
    file.set_modified(modified).expect("a time of writing");
}

/// A writer killed before a staging file is whole, before an object is
/// renamed into place, or before the record is: after a restart the action
/// answers its earlier result or misses, and every object reads whole.
#[test]
fn a_writer_killed_at_each_point_leaves_the_earlier_result_or_a_miss() {
    if writer() {
        return;
    }
    let (old, new) = (result("old"), result("new"));
    // the outputs, the manifest and the record
    let files = new.len() + 2;
    for point in ["torn", "staged"] {
        for earlier in [false, true] {
            for n in 0.. {
                let root = TempDir::new("killed");
                let store = ContentStore::new(DirectoryHost::new(&root.0));
                if earlier {
                    store
                        .publish_action(action("build"), &old)
                        .expect("published");
                }
                let spec = format!("build new {point} {n} kill");
                let status = spawn_writer(&root.0, &spec).status().expect("a writer");
                let restarted = ContentStore::new(DirectoryHost::new(&root.0));
                let answer = restarted.resolve_action(action("build"));
                if status.success() {
                    assert_eq!(n, files, "{spec}: every file has the point");
                    assert_eq!(bytes(&answer.expect("the new result").outputs), bytes(&new));
                    break;
                }
                assert_eq!(status.code(), Some(KILLED), "{spec}");
                match answer {
                    Ok(hit) if earlier => assert_eq!(bytes(&hit.outputs), bytes(&old), "{spec}"),
                    Err(ActionError::Unrecorded) if !earlier => {}
                    answer => panic!("{spec}: {answer:?}"),
                }
                for object in new.values().chain(old.values()) {
                    let read = restarted.get(object.id());
                    assert!(read.is_ok(), "{spec}: {read:?}");
                }
                assert_eq!(staged(&root.0).len(), 1, "{spec}: the killed writer's file");
                restarted
                    .publish_action(action("build"), &new)
                    .expect("published again");
                let hit = restarted.resolve_action(action("build")).expect("repaired");
                assert_eq!(bytes(&hit.outputs), bytes(&new), "{spec}");
            }
        }
    }
}

/// Two writer processes stage every file of one result and rename it onto
/// the same name together, while a reader loops: each read it completes is
/// the whole object or the whole result.
#[test]
fn two_writer_processes_race_on_each_address_while_a_reader_loops() {
    if writer() {
        return;
    }
    let root = TempDir::new("race");
    let expected = result("race");
    let mut writers = [(); 2].map(|()| paused_writer(&root.0, "race race staged * pause"));
    let done = AtomicBool::new(false);
    let (hits, misses) = thread::scope(|scope| {
        let reader = scope.spawn(|| {
            let store = ContentStore::new(DirectoryHost::new(&root.0));
            let (mut hits, mut misses) = (0, 0);
            while !done.load(Ordering::Relaxed) {
                for object in expected.values() {
                    match store.get(object.id()) {
                        Ok(Some(read)) => {
                            assert_eq!(read.bytes(), object.bytes());
                            hits += 1;
                        }
                        // Windows may refuse to open a file being replaced
                        Ok(None) | Err(StoreError::Io(_)) => misses += 1,
                        Err(error) => panic!("a torn read: {error}"),
                    }
                }
                match store.resolve_action(action("race")) {
                    Ok(hit) => {
                        assert_eq!(bytes(&hit.outputs), bytes(&expected));
                        hits += 1;
                    }
                    Err(ActionError::Unrecorded | ActionError::Store(_, StoreError::Io(_))) => {
                        misses += 1;
                    }
                    Err(error) => panic!("a torn result: {error}"),
                }
            }
            (hits, misses)
        });
        // both stage a file before either renames it
        for _ in 0..expected.len() + 2 {
            for (_, lines) in &mut writers {
                wait_paused(lines);
            }
            for (child, _) in &mut writers {
                go_on(child);
            }
        }
        for (child, _) in &mut writers {
            assert!(child.wait().expect("a writer").success());
        }
        done.store(true, Ordering::Relaxed);
        reader.join().expect("the reader")
    });
    eprintln!("race: {hits} whole reads, {misses} misses");
    assert!(hits > 0);
    let store = ContentStore::new(DirectoryHost::new(&root.0));
    let hit = store.resolve_action(action("race")).expect("the result");
    assert_eq!(bytes(&hit.outputs), bytes(&expected));
    assert!(staged(&root.0).is_empty());
}

/// A killed writer leaves a whole object no record names and a torn
/// staging file; another writer is paused holding its staging file's lock.
/// Both staging files look abandoned by age. A restart's sweep removes only
/// the killed one, and the next publication keeps the whole object as it is.
#[test]
fn a_restart_collects_orphans_and_keeps_whole_objects_and_live_writers() {
    if writer() {
        return;
    }
    let root = TempDir::new("orphans");
    let new = result("new");
    let status = (spawn_writer(&root.0, "build new torn 1 kill"))
        .status()
        .expect("a writer");
    assert_eq!(status.code(), Some(KILLED));
    let (mut live, mut lines) = paused_writer(&root.0, "other other torn 0 pause");
    wait_paused(&mut lines);

    let long_ago = SystemTime::now() - Duration::from_hours(2);
    let orphans = staged(&root.0);
    assert_eq!(orphans.len(), 2);
    for path in &orphans {
        age(path, long_ago);
    }
    let host = DirectoryHost::new(&root.0);
    let whole = host.path(new.values().next().expect("an output").id());
    age(&whole, long_ago);

    host.sweep();
    let left = staged(&root.0);
    let live_prefix = format!(".staging-{}-", live.id());
    assert!(
        matches!(&left[..], [file] if file.file_name().is_some_and(|name| name.to_string_lossy().starts_with(&live_prefix))),
        "{left:?}"
    );
    let store = ContentStore::new(host);
    assert!(matches!(
        store.resolve_action(action("build")),
        Err(ActionError::Unrecorded)
    ));
    store
        .publish_action(action("build"), &new)
        .expect("published");
    let modified = fs::metadata(&whole).and_then(|meta| meta.modified());
    assert!(
        modified.is_ok_and(|at| at < SystemTime::now() - Duration::from_hours(1)),
        "the whole object is not written again"
    );
    let hit = store.resolve_action(action("build")).expect("the result");
    assert_eq!(bytes(&hit.outputs), bytes(&new));

    go_on(&mut live);
    assert!(live.wait().expect("the live writer").success());
    let hit = store.resolve_action(action("other")).expect("its result");
    assert_eq!(bytes(&hit.outputs), bytes(&result("other")));
    store.host().sweep();
    assert!(staged(&root.0).is_empty());
}

/// A peer publishes the same object just before this writer renames its
/// copy and keeps it open; on Windows without sharing its deletion, so the
/// rename fails. The object is published either way.
#[test]
fn a_peer_copy_held_open_at_the_destination_counts_as_published() {
    let root = TempDir::new("peer");
    let object = artifact(b"published by a peer");
    let held = Rc::new(RefCell::new(None));
    let keep = held.clone();
    let copy = object.bytes().to_vec();
    interrupt(move |at, path| {
        if at == Point::Staged && keep.borrow().is_none() {
            fs::write(path, &copy).expect("the peer's copy");
            let mut options = File::options();
            options.read(true);
            // FILE_SHARE_READ alone
            #[cfg(windows)]
            options.share_mode(1);
            *keep.borrow_mut() = Some(options.open(path).expect("held open"));
        }
    });
    let store = ContentStore::new(DirectoryHost::new(&root.0));
    store.put(&object).expect("published");
    assert!(held.borrow().is_some(), "the peer published first");
    drop(held.borrow_mut().take());
    assert_eq!(store.get(object.id()).ok().flatten(), Some(object));
    assert!(staged(&root.0).is_empty());
}

/// A rename that fails while the destination does not hold these bytes stays
/// an error, and the writer leaves no staging file behind.
#[test]
fn a_failed_rename_onto_other_contents_is_an_error() {
    let root = TempDir::new("blocked");
    let object = artifact(b"blocked by a directory");
    let blocked = Rc::new(RefCell::new(None));
    let keep = blocked.clone();
    interrupt(move |at, path| {
        if at == Point::Staged && keep.borrow().is_none() {
            fs::create_dir(path).expect("a directory in the way");
            *keep.borrow_mut() = Some(path.to_path_buf());
        }
    });
    let store = ContentStore::new(DirectoryHost::new(&root.0));
    assert!(store.put(&object).is_err(), "a directory is not the object");
    assert!(staged(&root.0).is_empty());
    let path = blocked.borrow().clone().expect("the rename was reached");
    fs::remove_dir(path).expect("cleared");
    store.put(&object).expect("published");
    assert_eq!(store.get(object.id()).ok().flatten(), Some(object));
}
