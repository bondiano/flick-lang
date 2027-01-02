use std::io;
use std::path::Path;
use std::process::{self, Child, Command};
use std::thread;
use std::time::{Duration, Instant, SystemTime};
use std::{env, fs};

use super::write;

const WORKER: &str = "FLICK_TEST_CONCURRENT_CACHE_WRITER";
const SIZE: usize = 256 * 1024;

fn await_path(path: &Path) {
    let deadline = Instant::now() + Duration::from_secs(30);
    while !path.exists() {
        assert!(Instant::now() < deadline, "timed out waiting for {path:?}");
        thread::sleep(Duration::from_millis(1));
    }
}

#[test]
fn competing_publishers_expose_only_complete_files() {
    if let Some(dir) = env::var_os(WORKER) {
        let dir = Path::new(&dir);
        let id = process::id();
        fs::write(dir.join(id.to_string()), []).expect("ready");
        await_path(&dir.join("start"));
        let dest = dir.join("object");
        thread::scope(|scope| {
            for byte in [1, 2] {
                let dest = &dest;
                scope.spawn(move || {
                    let contents = vec![byte; SIZE];
                    for _ in 0..20 {
                        write(dest, &contents).expect("publish");
                    }
                });
            }
        });
        return;
    }
    let dir = env::temp_dir().join(format!("flick-publication-race-{}", process::id()));
    fs::create_dir(&dir).expect("test directory");
    let path = dir.join("object");
    write(&path, &vec![0; SIZE]).expect("first complete object");
    let mut children = (0..2)
        .map(|_| {
            Command::new(env::current_exe().expect("test executable"))
                .args([
                    "competing_publishers_expose_only_complete_files",
                    "--test-threads=1",
                ])
                .env(WORKER, &dir)
                .spawn()
                .expect("writer process")
        })
        .collect::<Vec<_>>();
    for child in &children {
        await_path(&dir.join(child.id().to_string()));
    }
    fs::write(dir.join("start"), []).expect("release writers");
    loop {
        let bytes = fs::read(&path).expect("previous object always stays readable");
        assert_eq!(bytes.len(), SIZE, "partial publication");
        assert!(bytes[0] <= 2 && bytes.iter().all(|byte| *byte == bytes[0]));
        let done = children
            .iter_mut()
            .map(Child::try_wait)
            .collect::<io::Result<Vec<_>>>()
            .expect("writer process status");
        if done.iter().all(Option::is_some) {
            assert!(
                done.into_iter().flatten().all(|status| status.success()),
                "writer failed"
            );
            break;
        }
    }
    fs::remove_dir_all(dir).expect("cleanup");
}

#[test]
fn interrupted_publication_preserves_the_previous_generation() {
    let dir = env::temp_dir().join(format!("flick-interrupted-cache-{}", process::id()));
    fs::create_dir(&dir).expect("directory");
    let path = dir.join("action");
    write(&path, b"old verified result").expect("old result");
    for partial in [&b""[..], b"incomplete new result"] {
        let result = super::replace(&path, fs::File::options(), |file| {
            use std::io::Write;
            file.write_all(partial)?;
            Err(io::Error::other("simulated failure before rename"))
        });
        assert!(result.is_err());
        assert_eq!(
            fs::read(&path).expect("previous result"),
            b"old verified result"
        );
    }
    fs::remove_dir_all(dir).expect("cleanup");
}

#[test]
fn retention_collects_abandoned_staging_and_keeps_a_live_writer() {
    let dir = env::temp_dir().join(format!("flick-cache-retention-{}", process::id()));
    fs::create_dir(&dir).expect("directory");
    let active = dir.join(".flick-write-1-1.tmp");
    let orphan = dir.join(".flick-write-1-2.tmp");
    let past = SystemTime::now() - Duration::from_hours(2);
    let active_file = fs::File::create_new(&active).expect("active file");
    active_file.lock().expect("lock");
    active_file.set_modified(past).expect("old writer");
    fs::File::create_new(&orphan)
        .expect("orphan")
        .set_modified(past)
        .expect("old orphan");
    write(&dir.join("object"), b"complete").expect("published object");
    super::keep_newest(&dir, 1);
    assert!(active.is_file());
    assert!(!orphan.exists());
    assert!(dir.join("object").is_file());
    // A child process that another test starts at this moment has a copy of the
    // descriptor until its `exec`, so closing ours may not end the lock.
    active_file.unlock().expect("unlock");
    drop(active_file);
    super::keep_newest(&dir, 1);
    assert!(!active.exists());
    fs::remove_dir_all(dir).expect("cleanup");
}
