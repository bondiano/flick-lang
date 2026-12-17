//! Records in a directory: their own namespace beside the objects, shared
//! objects, and recovery when records and objects go away independently.

use std::cell::Cell;
use std::fs::{self, File};
use std::path::Path;
use std::time::{Duration, SystemTime};

use super::super::package_tests::TempDir;
use super::{action, conformance, outputs};
use crate::ir::identity::vectors::hex;
use crate::ir::identity::{
    ActionError, ActionPart, ContentId, ContentStore, DirectoryHost, StoreError,
};

/// The files under `dir`, recursively.
fn files(dir: &Path) -> usize {
    let mut count = 0;
    let mut stack = vec![dir.to_path_buf()];
    while let Some(dir) = stack.pop() {
        for entry in fs::read_dir(&dir).into_iter().flatten().flatten() {
            if entry.path().is_dir() {
                stack.push(entry.path());
            } else {
                count += 1;
            }
        }
    }
    count
}

#[test]
fn a_directory_host_meets_the_action_cases() {
    let root = TempDir::new("actions");
    let next = Cell::new(0);
    conformance(|| {
        next.set(next.get() + 1);
        DirectoryHost::new(&root.0.join(next.get().to_string()))
    });
}

#[test]
fn two_actions_with_equal_outputs_share_their_objects_and_keep_two_records() {
    let root = TempDir::new("shared");
    let store = ContentStore::new(DirectoryHost::new(&root.0));
    let (build, test) = (action("build"), action("test"));
    let files_of = outputs(&[("app.js", b"main()"), ("app.js.map", b"{}")]);
    let manifest = store.publish_action(build, &files_of).expect("published");
    assert_eq!(store.publish_action(test, &files_of).ok(), Some(manifest));

    let (objects, actions) = (root.0.join("cas/v1/objects"), root.0.join("actions/v1"));
    // two outputs and their manifest, once
    assert_eq!(files(&objects), 3);
    assert_eq!(files(&actions), 2);
    let record = store.host().action_path(build);
    assert_eq!(
        record.parent().and_then(Path::parent),
        Some(actions.as_path())
    );
    let name = record
        .file_name()
        .expect("a name")
        .to_string_lossy()
        .into_owned();
    assert_eq!(name, hex(&build.to_wire()));
    assert!(
        store
            .host()
            .path(ContentId::from(manifest))
            .starts_with(&objects)
    );
}

/// Records and objects are evicted independently. Every combination is a
/// miss that names what is gone, and running the action again repairs it
/// without writing the objects that are still kept.
#[test]
fn records_and_objects_evicted_apart_are_misses_that_a_rebuild_repairs() {
    let root = TempDir::new("evicted");
    let store = ContentStore::new(DirectoryHost::new(&root.0));
    let build = action("build");
    let result = outputs(&[
        ("app.js", b"main()"),
        ("app.js.map", b"{}"),
        ("app.d.ts", b""),
    ]);
    let manifest = store.publish_action(build, &result).expect("published");
    let rebuild = |expected: Result<(), ActionPart>| {
        match (store.resolve_action(build), expected) {
            (Ok(hit), Ok(())) => assert_eq!(hit.outputs, result),
            (Err(ActionError::Missing(part)), Err(gone)) => assert_eq!(part, gone),
            (Err(ActionError::Unrecorded), Err(ActionPart::Record)) => {}
            (answer, expected) => panic!("{answer:?}, expected {expected:?}"),
        }
        assert_eq!(store.publish_action(build, &result).ok(), Some(manifest));
        assert_eq!(
            store.resolve_action(build).expect("repaired").outputs,
            result
        );
    };
    let objects = root.0.join("cas");
    let output = store.host().path(result["app.js.map"].id());
    let record = store.host().action_path(build);

    rebuild(Ok(()));
    fs::remove_file(&record).expect("evicted");
    let kept = fs::metadata(&output)
        .and_then(|m| m.modified())
        .expect("a time");
    rebuild(Err(ActionPart::Record));
    // the rebuild found the outputs kept and wrote no object again
    assert_eq!(
        fs::metadata(&output).and_then(|m| m.modified()).ok(),
        Some(kept)
    );

    fs::remove_file(&output).expect("evicted");
    rebuild(Err(ActionPart::Output("app.js.map".to_owned())));
    fs::remove_file(store.host().path(ContentId::from(manifest))).expect("evicted");
    rebuild(Err(ActionPart::Manifest));
    fs::remove_dir_all(&objects).expect("every object evicted");
    rebuild(Err(ActionPart::Manifest));
    fs::remove_dir_all(root.0.join("actions")).expect("every record evicted");
    rebuild(Err(ActionPart::Record));
}

#[test]
fn a_sweep_removes_staging_files_that_killed_publishers_of_records_left() {
    let root = TempDir::new("records-swept");
    let store = ContentStore::new(DirectoryHost::new(&root.0));
    let build = action("build");
    store
        .publish_action(build, &outputs(&[("a", b"a")]))
        .expect("published");
    let record = store.host().action_path(build);
    let shard = record.parent().expect("a shard");
    let killed = shard.join(".staging-killed");
    let file = File::create(&killed).expect("a staging file");
    file.set_modified(SystemTime::now() - Duration::from_hours(2))
        .expect("a time");
    drop(file);
    store.host().sweep();
    assert!(!killed.exists());
    assert!(record.exists());
    assert!(store.resolve_action(build).is_ok());
}

/// A root the process may not write keeps answering what it holds, and a
/// publication it cannot complete fails with the part it could not keep,
/// leaving no record behind.
#[cfg(unix)]
#[test]
fn a_root_without_write_permission_answers_and_refuses_new_records() {
    use std::os::unix::fs::PermissionsExt;

    let root = TempDir::new("records-read-only");
    let store = ContentStore::new(DirectoryHost::new(&root.0));
    let (build, test) = (action("build"), action("test"));
    let kept = outputs(&[("app.js", b"main()")]);
    store.publish_action(build, &kept).expect("published");
    let lock = |mode| {
        let mut stack = vec![root.0.clone()];
        while let Some(dir) = stack.pop() {
            for entry in fs::read_dir(&dir).into_iter().flatten().flatten() {
                if entry.path().is_dir() {
                    stack.push(entry.path());
                }
            }
            fs::set_permissions(&dir, fs::Permissions::from_mode(mode)).expect("permissions");
        }
    };
    lock(0o555);
    // a superuser writes anyway; the refusal is then not observable
    if fs::write(root.0.join("probe"), b"").is_ok() {
        lock(0o755);
        return;
    }
    assert_eq!(store.resolve_action(build).expect("a hit").outputs, kept);
    assert!(store.publish_action(build, &kept).is_ok(), "already kept");
    // the outputs are kept, but the new record cannot be
    assert!(matches!(
        store.publish_action(test, &kept),
        Err(ActionError::Store(ActionPart::Record, StoreError::Io(_)))
    ));
    assert!(matches!(
        store.resolve_action(test),
        Err(ActionError::Unrecorded)
    ));
    let fresh = outputs(&[("app.js", b"main(1)")]);
    assert!(matches!(
        store.publish_action(build, &fresh),
        Err(ActionError::Store(ActionPart::Output(name), StoreError::Io(_))) if name == "app.js"
    ));
    assert_eq!(
        store
            .resolve_action(build)
            .expect("the kept result")
            .outputs,
        kept
    );
    lock(0o755);
}
