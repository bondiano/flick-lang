//! Snapshots of watched files, and the wait for a change of them.

use std::cell::RefCell;
use std::fs::{File, FileTimes};
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::sync::mpsc::sync_channel;
use std::time::{Duration, Instant, UNIX_EPOCH};
use std::{env, fs, process, slice, thread};

use super::watch::{WatchSnapshot, Watcher, settle, watch_snapshot};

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

/// An empty directory of its own under the system's temporary one.
fn fixture(name: &str) -> PathBuf {
    let root = env::temp_dir().join(format!("flick-watch-{name}-{}", process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root).expect("fixture");
    // macOS reports the paths behind its symlinked temporary directory
    root.canonicalize().expect("fixture path")
}

/// Waits as the watching commands do; whether a change of `seen` was found
/// in time.
fn finds(watcher: &mut Watcher<'_>, seen: &WatchSnapshot, within: Duration) -> bool {
    let end = Instant::now() + within;
    while Instant::now() < end {
        if watcher.changed(seen) {
            return true;
        }
        watcher.pause();
    }
    false
}

/// What each way of saving leaves is what the next build reads.
#[test]
fn every_way_to_save_is_found_and_settles_on_its_last_state() {
    let root = fixture("saves");
    let main = root.join("Main.fl");
    fs::write(&main, "0").expect("source");
    let mut watcher = Watcher::new(|| None, vec![root.clone()]);
    let mut seen = watcher.settled();
    let saves: [(&str, &dyn Fn()); 5] = [
        ("truncate and write", &|| {
            let mut file = File::create(&main).expect("truncate");
            thread::sleep(Duration::from_millis(2));
            file.write_all(b"written").expect("write");
        }),
        ("rename over", &|| {
            fs::write(root.join("Main.fl~"), "renamed").expect("write");
            fs::rename(root.join("Main.fl~"), &main).expect("rename");
        }),
        ("burst", &|| {
            for n in 0..50 {
                fs::write(&main, format!("burst {n}")).expect("write");
            }
        }),
        ("delete and create", &|| {
            fs::remove_file(&main).expect("remove");
            fs::write(&main, "created again").expect("write");
        }),
        ("new directory", &|| {
            fs::create_dir_all(root.join("a/b")).expect("directories");
            fs::write(root.join("a/b/New.fl"), "new").expect("write");
        }),
    ];
    for (how, save) in saves {
        save();
        assert!(finds(&mut watcher, &seen, Duration::from_secs(20)), "{how}");
        seen = watcher.settled();
        assert_eq!(seen, watch_snapshot(slice::from_ref(&root)), "{how}");
        assert!(!watcher.changed(&seen), "{how}: one save is one change");
    }
    // a file in a directory made while watching is followed too
    fs::write(root.join("a/b/New.fl"), "edited").expect("write");
    assert!(finds(&mut watcher, &seen, Duration::from_secs(20)));
    drop(watcher);
    fs::remove_dir_all(root).expect("remove fixture");
}

#[test]
fn a_write_during_the_build_is_found_by_the_first_look_after_it() {
    let root = fixture("during");
    let main = root.join("Main.fl");
    fs::write(&main, "0").expect("source");
    let (_wake, woken) = sync_channel(1);
    let mut watcher = Watcher::hinted_by(vec![root.clone()], woken);
    let seen = watcher.settled();
    fs::write(&main, "during").expect("write");
    // no notification, and no tick has passed
    assert!(watcher.changed(&seen));
    fs::remove_dir_all(root).expect("remove fixture");
}

#[test]
fn a_change_without_a_notification_is_found_by_the_walk() {
    let root = fixture("lost");
    let main = root.join("Main.fl");
    fs::write(&main, "0").expect("source");
    let (wake, woken) = sync_channel(1);
    let mut watcher = Watcher::hinted_by(vec![root.clone()], woken);
    let seen = watcher.settled();
    assert!(!watcher.changed(&seen));
    fs::write(&main, "announced").expect("write");
    wake.send(()).expect("wake");
    assert!(watcher.changed(&seen), "a notification needs no tick");
    assert!(watcher.announced());
    // the next one is lost: the slower walk finds it and stops trusting them
    let seen = watcher.settled();
    assert!(!watcher.changed(&seen));
    fs::write(&main, "a lost one").expect("write");
    assert!(!watcher.changed(&seen), "nothing walks the tree yet");
    assert!(finds(&mut watcher, &seen, Duration::from_secs(20)));
    assert!(!watcher.announced());
    fs::remove_dir_all(root).expect("remove fixture");
}

#[test]
fn a_notification_that_comes_after_the_walk_still_counts() {
    let root = fixture("late");
    let main = root.join("Main.fl");
    fs::write(&main, "0").expect("source");
    let (wake, woken) = sync_channel(1);
    let mut watcher = Watcher::hinted_by(vec![root.clone()], woken);
    let seen = watcher.settled();
    fs::write(&main, "changed").expect("write");
    assert!(watcher.changed(&seen));
    assert!(!watcher.announced());
    wake.send(()).expect("wake");
    watcher.settled();
    assert!(watcher.announced());
    // once nothing can come any more, the walk finds changes at every tick
    drop(wake);
    let seen = watcher.settled();
    fs::write(&main, "changed again").expect("write");
    assert!(finds(&mut watcher, &seen, Duration::from_secs(20)));
    fs::remove_dir_all(root).expect("remove fixture");
}

#[test]
fn notifications_about_other_files_change_nothing() {
    let root = fixture("other");
    fs::write(root.join("Main.fl"), "0").expect("source");
    let (wake, woken) = sync_channel(1);
    let mut watcher = Watcher::hinted_by(vec![root.clone()], woken);
    let seen = watcher.settled();
    fs::write(root.join("Main.d.fl.ts"), "export {}").expect("ignored");
    wake.send(()).expect("wake");
    assert!(!watcher.changed(&seen));
    assert!(!watcher.announced());
    fs::remove_dir_all(root).expect("remove fixture");
}

/// Walking and reading the tree must not wake the loop that does it.
#[test]
fn reading_the_files_sends_no_notification() {
    let root = fixture("reads");
    let main = root.join("Main.fl");
    fs::write(&main, "0").expect("source");
    let mut watcher = Watcher::new(|| None, vec![root.clone()]);
    let seen = watcher.settled();
    // what the write above still sends has come after this
    while watcher.woken_within(Duration::from_millis(300)) {}
    for _ in 0..3 {
        fs::read(&main).expect("read");
        assert_eq!(seen, watch_snapshot(slice::from_ref(&root)));
    }
    assert!(!watcher.woken_within(Duration::from_millis(300)));
    drop(watcher);
    fs::remove_dir_all(root).expect("remove fixture");
}

#[test]
fn roots_are_looked_up_again_after_a_change() {
    let root = fixture("roots");
    let (first, second) = (root.join("first"), root.join("second"));
    for dir in [&first, &second] {
        fs::create_dir(dir).expect("root");
    }
    let roots = RefCell::new(vec![first.clone()]);
    let mut watcher = Watcher::new(|| Some(roots.borrow().clone()), Vec::new());
    watcher.settled();
    roots.borrow_mut().push(second.clone());
    let seen = watcher.settled();
    fs::write(second.join("Lib.fl"), "lib").expect("write");
    assert!(finds(&mut watcher, &seen, Duration::from_secs(20)));
    drop(watcher);
    fs::remove_dir_all(root).expect("remove fixture");
}

/// A save empties `flick.toml` before it writes it: roots found in between
/// miss a library that the build after it reads.
#[test]
fn roots_come_from_the_configuration_once_it_is_written() {
    let root = fixture("half");
    let (config, library) = (root.join("flick.toml"), root.join("lib"));
    fs::create_dir(&library).expect("root");
    fs::write(&config, "").expect("truncate");
    let find = || {
        if fs::read(&config).expect("read").is_empty() {
            fs::write(&config, "lib").expect("the rest of the save");
            return None;
        }
        Some(vec![config.clone(), library.clone()])
    };
    let mut watcher = Watcher::new(find, vec![config.clone()]);
    let seen = watcher.settled();
    assert!(!watcher.changed(&seen));
    fs::write(library.join("Lib.fl"), "lib").expect("write");
    assert!(finds(&mut watcher, &seen, Duration::from_secs(5)));
    drop(watcher);
    fs::remove_dir_all(root).expect("remove fixture");
}

/// The directory of `flick.toml` is followed for that file alone: a log
/// written there, such as this command's own, must not keep the loop busy.
#[test]
fn a_busy_neighbour_of_the_configuration_sends_no_notification() {
    let root = fixture("neighbour");
    let config = root.join("flick.toml");
    let log = root.join("build.log");
    for file in [&config, &log] {
        fs::write(file, "").expect("write");
    }
    fs::create_dir(root.join("src")).expect("source root");
    let mut watcher = Watcher::new(|| None, vec![root.join("src"), config.clone()]);
    watcher.settled();
    while watcher.woken_within(Duration::from_millis(300)) {}
    for n in 0..3 {
        fs::write(&log, "x".repeat(n)).expect("log");
    }
    assert!(!watcher.woken_within(Duration::from_millis(300)));
    fs::write(root.join("flick.toml~"), "changed").expect("write");
    fs::rename(root.join("flick.toml~"), &config).expect("rename");
    assert!(watcher.woken_within(Duration::from_secs(20)));
    drop(watcher);
    fs::remove_dir_all(root).expect("remove fixture");
}

/// Switching a branch may put another directory in the place of a root.
#[test]
fn a_replaced_root_is_followed_again() {
    let root = fixture("replaced");
    let source = root.join("src");
    fs::create_dir(&source).expect("root");
    let mut watcher = Watcher::new(|| None, vec![source.clone()]);
    let mut seen = watcher.settled();
    fs::rename(&source, root.join("old")).expect("rename");
    fs::create_dir(&source).expect("another root");
    // a walk may find a change before its notification comes: go on until one does
    let again = (0..20).any(|n| {
        fs::write(source.join("Main.fl"), "x".repeat(n)).expect("write");
        assert!(finds(&mut watcher, &seen, Duration::from_secs(20)), "{n}");
        seen = watcher.settled();
        assert!(!watcher.changed(&seen), "{n}: one save is one change");
        n > 1 && watcher.announced()
    });
    assert!(again, "notifications come again");
    drop(watcher);
    fs::remove_dir_all(root).expect("remove fixture");
}
