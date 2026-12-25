//! Snapshots of watched files.

use std::fs::{File, FileTimes};
use std::path::Path;
use std::time::{Duration, UNIX_EPOCH};
use std::{env, fs, process};

use super::watch::{settle, watch_snapshot};

#[test]
fn vite_declarations_do_not_restart_a_running_server() {
    let root = env::temp_dir().join(format!("flick-watch-vite-{}", process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root).expect("fixture");
    let paths = [root.clone()];
    let source = root.join("Web.fl");
    fs::write(&source, "a").expect("source");
    let before = watch_snapshot(&paths);
    let sidecar = root.join("Web.d.fl.ts");
    fs::write(&sidecar, "export {}").expect("declare");
    assert_eq!(before, watch_snapshot(&paths));
    fs::write(&sidecar, "export declare const x: number").expect("refresh");
    assert_eq!(before, watch_snapshot(&paths));
    fs::remove_file(sidecar).expect("clear");
    assert_eq!(before, watch_snapshot(&paths));
    fs::write(&source, "ab").expect("edit");
    assert_ne!(before, watch_snapshot(&paths));
    fs::remove_dir_all(root).expect("remove fixture");
}

#[test]
fn snapshots_follow_each_path_despite_future_timestamps() {
    let root = env::temp_dir().join(format!("flick-watch-snapshot-{}", process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root).expect("fixture");
    let future = root.join("Future.fl");
    let ordinary = root.join("Main.fl");
    fs::write(&future, "future").expect("future");
    fs::write(&ordinary, "1").expect("main");
    let set_time = |path: &Path, seconds| {
        File::open(path)
            .expect("file")
            .set_times(FileTimes::new().set_modified(UNIX_EPOCH + Duration::from_secs(seconds)))
            .expect("timestamp");
    };
    set_time(&future, 4_102_444_800);
    set_time(&ordinary, 1_000);
    let paths = [root.clone()];
    let before = watch_snapshot(&paths);
    assert_eq!(before, watch_snapshot(&paths), "stable order and state");
    fs::write(&ordinary, "2").expect("change");
    set_time(&ordinary, 2_000);
    let changed = watch_snapshot(&paths);
    assert_ne!(before, changed, "the future file cannot mask another file");
    let created = root.join("New.fl");
    fs::write(&created, "new").expect("create");
    set_time(&created, 1_000);
    let added = watch_snapshot(&paths);
    assert_ne!(changed, added, "creation changes path identity");
    fs::remove_file(created).expect("delete");
    assert_ne!(
        added,
        watch_snapshot(&paths),
        "deletion changes path identity"
    );
    fs::remove_dir_all(&root).expect("delete root");
    assert_eq!(watch_snapshot(&paths), watch_snapshot(&[]));
}

#[test]
fn a_save_settles_on_the_saved_file_and_a_busy_file_ends_the_wait() {
    let root = env::temp_dir().join(format!("flick-watch-settle-{}", process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root).expect("fixture");
    let main = root.join("Main.fl");
    fs::write(&main, "old").expect("old");
    let paths = [root.clone()];
    // a save has truncated the file and writes it during the first pause
    File::create(&main).expect("truncate");
    let mut saved = false;
    let mut save = || {
        if !saved {
            fs::write(&main, "saved").expect("write");
            saved = true;
        }
    };
    let settled = settle(&paths, &mut save);
    save();
    assert_eq!(settled, watch_snapshot(&paths), "the saved file");
    let mut writes = 0;
    let busy = settle(&paths, || {
        writes += 1;
        fs::write(&main, "x".repeat(writes)).expect("write");
    });
    assert_eq!(writes, 20, "the wait is bounded");
    assert_eq!(busy, watch_snapshot(&paths), "the latest state");
    fs::remove_dir_all(&root).expect("delete root");
}
