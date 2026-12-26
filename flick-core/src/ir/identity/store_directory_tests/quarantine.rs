//! A read that finds other bytes than the object sets them aside, keeps
//! them a week, and never keeps a valid object a peer wrote meanwhile.

use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::thread;
use std::time::{Duration, SystemTime};

use super::super::store_conformance::type_object;
use super::super::{ContentStore, DirectoryHost, Mismatch, StoreError, StoreHost};
use super::TempDir;

/// The files a read set aside in the store under `root`, sorted.
fn held(root: &Path) -> Vec<PathBuf> {
    let dir = DirectoryHost::new(root).quarantine_dir().to_path_buf();
    let mut held: Vec<_> = (fs::read_dir(dir).into_iter().flatten().flatten())
        .map(|entry| entry.path())
        .collect();
    held.sort();
    held
}

fn aged(path: &Path, age: Duration) {
    (File::options().write(true).open(path))
        .and_then(|file| file.set_modified(SystemTime::now() - age))
        .expect("an older file");
}

/// The bad bytes leave the object's place for the quarantine, where a
/// sweep keeps them for a week, and a put keeps the object again.
#[test]
fn a_read_sets_bad_bytes_aside_for_a_week() {
    let root = TempDir::new("quarantine");
    let store = ContentStore::new(DirectoryHost::new(&root.0));
    let object = type_object(b"quarantined");
    let path = store.host().path(object.id());
    let mut bad = object.bytes().to_vec();
    bad.truncate(bad.len() / 2);
    store
        .host()
        .write(object.id(), &bad)
        .expect("a torn object");
    // written long ago: the stay counts from the read
    aged(&path, Duration::from_hours(30 * 24));
    assert!(matches!(
        store.get(object.id()),
        Err(StoreError::Corrupt(Mismatch::Digest))
    ));
    assert!(!path.exists(), "moved out of the objects");
    let held = held(&root.0);
    assert_eq!(held.len(), 1, "{held:?}");
    assert_eq!(fs::read(&held[0]).expect("held"), bad);
    assert!(matches!(store.get(object.id()), Ok(None)), "a miss");
    store.host().sweep();
    assert!(held[0].exists(), "kept for inspection");
    aged(&held[0], Duration::from_hours(7 * 24));
    store.host().sweep();
    assert!(!held[0].exists(), "removed after a week");
    store.put(&object).expect("kept again");
    assert_eq!(store.get(object.id()).ok().flatten(), Some(object));
}

/// A peer publishes the object between a read of bad bytes and their move:
/// the object stays, and no other reader misses it meanwhile.
#[test]
fn a_replacement_is_never_moved() {
    let root = TempDir::new("quarantine-peer");
    let host = DirectoryHost::new(&root.0);
    let object = type_object(b"replaced");
    let mut bad = object.bytes().to_vec();
    bad[4] ^= 1;
    ContentStore::new(host.clone())
        .put(&object)
        .expect("the peer's object");
    thread::scope(|scope| {
        let reader = scope.spawn(|| {
            let store = ContentStore::new(host.clone());
            (0..2000)
                .filter(|_| !matches!(store.get(object.id()), Ok(Some(_))))
                .count()
        });
        while !reader.is_finished() {
            host.quarantine(object.id(), &bad).expect("nothing to move");
        }
        assert_eq!(reader.join().expect("the reader"), 0, "misses");
    });
    assert_eq!(held(&root.0), Vec::<PathBuf>::new());
}

/// A reader of bad bytes racing a writer that repairs them: every read is
/// the object or a miss, the store ends with the object, and the quarantine
/// holds only bad bytes.
#[test]
fn reads_racing_a_repair_never_hold_the_object() {
    let root = TempDir::new("quarantine-race");
    let host = DirectoryHost::new(&root.0);
    let object = type_object(b"repaired");
    let mut bad = object.bytes().to_vec();
    bad[4] ^= 1;
    thread::scope(|scope| {
        let reader = scope.spawn(|| {
            let store = ContentStore::new(host.clone());
            let mut hits = 0;
            for _ in 0..2000 {
                match store.get(object.id()) {
                    Ok(Some(read)) => {
                        assert_eq!(read, object);
                        hits += 1;
                    }
                    Ok(None) | Err(StoreError::Corrupt(_) | StoreError::Io(_)) => {}
                    Err(other) => panic!("{other}"),
                }
            }
            hits
        });
        // on Windows a rename can fail while the reader moves the file; a
        // failed write is no wrong read, and the last repair follows
        for _ in 0..200 {
            let _ = host.write(object.id(), &bad);
            let _ = host.write(object.id(), object.bytes());
        }
        let _ = reader.join().expect("the reader");
    });
    let store = ContentStore::new(host);
    store.put(&object).expect("the last repair");
    assert_eq!(store.get(object.id()).ok().flatten(), Some(object.clone()));
    for held in held(&root.0) {
        assert_eq!(fs::read(&held).expect("held"), bad, "{}", held.display());
    }
}

/// On a root the process may not write, bad bytes stay in place: each read
/// misses as corrupt and none of them loops or fails otherwise.
#[cfg(unix)]
#[test]
fn a_read_only_root_leaves_bad_bytes_in_place() {
    use std::os::unix::fs::PermissionsExt;

    let root = TempDir::new("quarantine-read-only");
    let store = ContentStore::new(DirectoryHost::new(&root.0));
    let object = type_object(b"read-only");
    let path = store.host().path(object.id());
    store.put(&object).expect("a put");
    let mut bad = object.bytes().to_vec();
    bad[4] ^= 1;
    fs::write(&path, &bad).expect("bad bytes");
    let shard = path.parent().expect("a shard").to_path_buf();
    let locked = |mode| {
        for dir in shard.ancestors().take_while(|dir| dir.starts_with(&root.0)) {
            fs::set_permissions(dir, fs::Permissions::from_mode(mode)).expect("permissions");
        }
    };
    locked(0o555);
    // a superuser writes anyway; the refusal is then not observable
    if fs::write(shard.join("probe"), b"").is_ok() {
        locked(0o755);
        return;
    }
    for _ in 0..2 {
        assert!(matches!(
            store.get(object.id()),
            Err(StoreError::Corrupt(Mismatch::Digest))
        ));
    }
    assert_eq!(fs::read(&path).expect("in place"), bad);
    locked(0o755);
}
