//! A collector beside publishers that run as other processes: one that
//! holds a lease keeps every collector out, and one that is killed does not.

use std::thread;
use std::time::{Duration, Instant};

use super::super::package_tests::TempDir;
use super::atomic::{KILLED, go_on, paused_writer, result, spawn_writer, wait_paused, writer};
use super::{action, bytes};
use crate::ir::identity::{ActionError, Collector, ContentStore, DirectoryHost};

fn collector(root: &TempDir) -> Option<Collector> {
    Collector::new(DirectoryHost::new(&root.0)).expect("a store")
}

/// The collector of a store whose last lease was just dropped. A process that
/// another test starts holds a copy of every open file until it runs its
/// program, and the lock with it, for some milliseconds.
pub(in crate::ir::identity) fn lone_collector(root: &TempDir) -> Collector {
    let deadline = Instant::now() + Duration::from_secs(5);
    loop {
        if let Some(alone) = collector(root) {
            return alone;
        }
        assert!(Instant::now() < deadline, "a lease is left");
        thread::sleep(Duration::from_millis(1));
    }
}

/// Two publishers stand between their objects and their records, so nothing
/// names those objects yet. No collector starts until both are done, and
/// then both results are whole and share the object they have in common.
#[test]
fn no_collector_runs_beside_publishers() {
    if writer() {
        return;
    }
    let root = TempDir::new("lease-publishers");
    // the last file of a publication is its record, and the second one finds
    // every other file there
    let last = result("same").len() + 1;
    let mut writers = [("a", last), ("b", 0)].map(|(label, n)| {
        let spec = format!("{label} same staged {n} pause");
        let mut writer = paused_writer(&root.0, &spec);
        wait_paused(&mut writer.1);
        writer
    });
    assert!(collector(&root).is_none(), "two leases");
    let [(first, _), (second, _)] = &mut writers;
    go_on(first);
    assert!(first.wait().expect("a writer").success());
    assert!(collector(&root).is_none(), "one lease");
    go_on(second);
    assert!(second.wait().expect("a writer").success());

    let alone = lone_collector(&root);
    let done = alone.collect(&[].into()).expect("collected");
    assert_eq!(done.removed.objects, 0);
    // the outputs and the manifest, once each
    assert_eq!(done.kept.objects, result("same").len() as u64 + 1);
    for label in ["a", "b"] {
        let hit = (alone.store().resolve_action(action(label))).expect("a result");
        assert_eq!(bytes(&hit.outputs), bytes(&result("same")));
    }
}

/// The system drops the lease of a killed publisher at once, so what it left
/// is reclaimed by the next collection; a lease taken since is not touched.
#[test]
fn a_killed_holder_leaves_no_lease() {
    if writer() {
        return;
    }
    let root = TempDir::new("lease-killed");
    let last = result("new").len() + 1;
    let status = spawn_writer(&root.0, &format!("build new staged {last} kill")).status();
    assert_eq!(status.expect("a writer").code(), Some(KILLED));

    let reader = DirectoryHost::new(&root.0).leased();
    assert!(collector(&root).is_none(), "the new lease holds");
    drop(reader);
    let alone = lone_collector(&root);
    let done = alone.collect(&[].into()).expect("collected");
    assert_eq!((done.kept.objects, done.removed.objects), (0, last as u64));
    drop(alone);

    let store = ContentStore::new(DirectoryHost::new(&root.0));
    assert!(matches!(
        store.resolve_action(action("build")),
        Err(ActionError::Unrecorded)
    ));
    store
        .publish_action(action("build"), &result("new"))
        .expect("computed again");
    let hit = store.resolve_action(action("build")).expect("a result");
    assert_eq!(bytes(&hit.outputs), bytes(&result("new")));
}
