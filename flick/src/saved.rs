//! Files a later run reads back from a cache directory: written whole or
//! not at all, and removed once nothing reads them. Every failure only
//! means the work they save is done again.

use std::fs::File;
use std::io::Write;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime};
use std::{fs, io, process};

const STAGING: &str = ".flick-write-";

/// How many files one run removes from a cache that grew without a limit:
/// no build waits for hundreds of thousands of them.
pub(crate) const REMOVED_AT_ONCE: usize = 1000;
static NEXT_FILE: AtomicU64 = AtomicU64::new(0);

/// Rename the completed file on its destination filesystem. A cache needs
/// atomic visibility across processes; a power loss can still leave a miss.
pub fn write(path: &Path, bytes: &[u8]) -> io::Result<()> {
    replace(path, File::options(), |file| file.write_all(bytes))
}

/// Only publish a newly created sibling once its contents and metadata are ready.
pub(crate) fn replace(
    path: &Path,
    mut options: fs::OpenOptions,
    write_contents: impl FnOnce(&mut File) -> io::Result<()>,
) -> io::Result<()> {
    let dir = path.parent().unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(dir)?;
    options.read(true).write(true).create_new(true);
    let (pending, mut file) = loop {
        let n = NEXT_FILE.fetch_add(1, Ordering::Relaxed);
        let pending = dir.join(format!("{STAGING}{}-{n}.tmp", process::id()));
        match options.open(&pending) {
            Ok(file) => break (pending, file),
            Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {}
            Err(err) => return Err(err),
        }
    };
    let result = file
        .lock()
        .and_then(|()| write_contents(&mut file))
        .and_then(|()| fs::rename(&pending, path));
    if result.is_err() {
        let _ = fs::remove_file(pending);
    }
    result
}

/// Replaces the text file `path`, which held `before`, or creates it when it
/// was not there. Staged privately, then checked again just before it is
/// published: a file that changed meanwhile, a link and a file with other
/// names stay as they are. The owner and the permissions are kept.
pub(crate) fn rewrite(path: &Path, before: Option<&str>, out: &str) -> io::Result<()> {
    let Some(before) = before else {
        return replace(path, File::options(), |file| {
            file.write_all(out.as_bytes())?;
            match fs::symlink_metadata(path) {
                Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(()),
                Err(err) => Err(err),
                Ok(_) => Err(io::Error::other("it was created meanwhile")),
            }
        });
    };
    let options = File::options();
    #[cfg(unix)]
    let options = {
        use std::os::unix::fs::OpenOptionsExt;
        let mut private = options;
        private.mode(0o600);
        private
    };
    replace(path, options, |file| {
        file.write_all(out.as_bytes())?;
        let source = fs::symlink_metadata(path)?;
        if !source.is_file() {
            return Err(io::Error::other("expected a regular file, not a link"));
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::{MetadataExt, fchown};
            if source.nlink() != 1 {
                return Err(io::Error::other("the file has multiple hard links"));
            }
            let staged = file.metadata()?;
            if (source.uid(), source.gid()) != (staged.uid(), staged.gid()) {
                fchown(&*file, Some(source.uid()), Some(source.gid()))?;
            }
        }
        if fs::read_to_string(path)? != before {
            return Err(io::Error::other("it changed after it was read"));
        }
        file.set_permissions(source.permissions())
    })
}

/// Collect abandoned staging files only when their writer no longer holds
/// the lock. The age threshold also covers the interval between create and lock.
fn collect_staging(path: &Path) {
    let old = |mtime: SystemTime| {
        mtime
            .elapsed()
            .is_ok_and(|age| age >= Duration::from_hours(1))
    };
    if let Ok(file) = File::options().read(true).write(true).open(path)
        && file.metadata().and_then(|m| m.modified()).is_ok_and(old)
        && file.try_lock().is_ok()
        && fs::metadata(path).and_then(|m| m.modified()).is_ok_and(old)
    {
        let _ = fs::remove_file(path);
    }
}

/// Removes the files of `dir` named `prefix…` that another binary of the
/// compiler wrote: the names of this one's start with `binary`.
pub fn evict_others(dir: &Path, prefix: &str, binary: &str) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let name = entry.file_name();
        let name = name.to_string_lossy();
        if name.starts_with(STAGING) {
            collect_staging(&entry.path());
        } else if name.starts_with(prefix) && !name.starts_with(binary) {
            let _ = fs::remove_file(entry.path());
        }
    }
}

/// Removes all but the `keep` files of `dir` written last.
pub fn keep_newest(dir: &Path, keep: usize) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut files: Vec<_> = entries
        .flatten()
        .filter_map(|entry| {
            if entry.file_name().to_string_lossy().starts_with(STAGING) {
                collect_staging(&entry.path());
                return None;
            }
            let written = entry.metadata().ok()?.modified().ok()?;
            Some((written, entry.path()))
        })
        .collect();
    files.sort_by(|a, b| b.cmp(a));
    for (_, path) in files.into_iter().skip(keep).rev().take(REMOVED_AT_ONCE) {
        let _ = fs::remove_file(path);
    }
}

/// Whether a day went by since this last said so of `mark`, a file it renews.
pub fn is_due(mark: &Path) -> bool {
    let renewed = fs::metadata(mark).and_then(|meta| meta.modified());
    let age = renewed.ok().and_then(|at| at.elapsed().ok());
    age.is_none_or(|age| age >= Duration::from_hours(24)) && fs::write(mark, b"1").is_ok()
}

/// What earlier versions kept in the cache directory and this one does not read.
const RETIRED: [&str; 5] = [
    "modules",
    "module-inputs",
    "package-objects",
    "toolchain-step-v1",
    "toolchain-step-v2",
];

/// Whether earlier versions gave files and shards names such as `name`.
fn is_ours(name: &str) -> bool {
    let digits = matches!(name.len(), 2 | 64) && name.bytes().all(|b| b.is_ascii_hexdigit());
    digits || name.starts_with("modules-") || name.starts_with(STAGING)
}

/// Removes from `root` the directories of [`RETIRED`] that no version wrote to
/// for a week, unless there is something else in them.
pub fn retire(root: &Path) {
    for dir in RETIRED.map(|name| root.join(name)) {
        let entries: Vec<_> = (fs::read_dir(&dir).into_iter().flatten().flatten()).collect();
        if !(entries.iter()).all(|entry| entry.file_name().to_str().is_some_and(is_ours)) {
            continue;
        }
        // a shard is as old as the last file put there
        let written = (entries
            .iter()
            .map(|shard| shard.path())
            .chain([dir.clone()]))
        .filter_map(|path| fs::metadata(path).ok()?.modified().ok())
        .max();
        let age = written.and_then(|at| at.elapsed().ok());
        if age.is_some_and(|age| age >= Duration::from_hours(7 * 24)) {
            let _ = fs::remove_dir_all(dir);
        }
    }
}

/// Removes the directories of `dir` but the `keep` written last, a part of
/// them in each run. The time of a directory is that of its `inner` one, which
/// holds its files. One to remove is renamed first: removals would renew it.
#[cfg(any(test, feature = "wasm-backends"))]
pub(crate) fn keep_newest_dirs(dir: &Path, inner: &str, keep: usize) {
    let paths = || (fs::read_dir(dir).into_iter().flatten().flatten()).map(|entry| entry.path());
    let is_old = |path: &Path| path.extension().is_some_and(|extension| extension == "old");
    let mut dirs: Vec<_> = paths()
        .filter(|path| !is_old(path))
        .filter_map(|path| {
            let written = fs::metadata(path.join(inner)).ok()?.modified().ok()?;
            Some((written, path))
        })
        .collect();
    dirs.sort_by(|a, b| b.cmp(a));
    for (_, path) in dirs.into_iter().skip(keep) {
        let _ = fs::rename(&path, path.with_extension("old"));
    }
    let mut left = REMOVED_AT_ONCE;
    for path in paths().filter(|path| is_old(path)) {
        let files = path.join(inner);
        for entry in (fs::read_dir(&files).into_iter().flatten().flatten()).take(left) {
            let _ = fs::remove_file(entry.path());
            left -= 1;
        }
        if left == 0 {
            return;
        }
        let _ = fs::remove_dir(files);
        let _ = fs::remove_dir(path);
    }
}

#[cfg(test)]
mod tests {
    use std::fs::{self, File};
    use std::path::Path;
    use std::time::{Duration, SystemTime};
    use std::{env, process};

    use super::{
        REMOVED_AT_ONCE, evict_others, is_due, keep_newest, keep_newest_dirs, retire, rewrite,
        write,
    };

    fn names(dir: &Path) -> Vec<String> {
        let mut names: Vec<String> = fs::read_dir(dir)
            .expect("the directory")
            .map(|e| {
                e.expect("an entry")
                    .file_name()
                    .to_string_lossy()
                    .into_owned()
            })
            .collect();
        names.sort();
        names
    }

    #[test]
    fn a_write_makes_the_directory_and_leaves_one_whole_file() {
        let dir = env::temp_dir().join(format!("flick-saved-write-{}", process::id()));
        let _ = fs::remove_dir_all(&dir);
        let path = dir.join("deep").join("a.json");
        write(&path, b"one").expect("written");
        write(&path, b"two").expect("written over");
        assert_eq!(fs::read(&path).expect("the file"), b"two");
        assert_eq!(names(&dir.join("deep")), ["a.json"]);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_file_that_changed_or_appeared_meanwhile_is_kept() {
        let dir = env::temp_dir().join(format!("flick-saved-rewrite-{}", process::id()));
        let _ = fs::remove_dir_all(&dir);
        let path = dir.join("a.md");
        rewrite(&path, None, "one").expect("created");
        assert!(rewrite(&path, None, "two").is_err(), "it is there");
        assert!(rewrite(&path, Some("other"), "two").is_err(), "it changed");
        assert_eq!(fs::read_to_string(&path).expect("the file"), "one");
        rewrite(&path, Some("one"), "two").expect("replaced");
        assert_eq!(fs::read_to_string(&path).expect("the file"), "two");
        assert_eq!(names(&dir), ["a.md"], "nothing staged is left");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn only_the_files_of_other_binaries_are_evicted() {
        let dir = env::temp_dir().join(format!("flick-saved-evict-{}", process::id()));
        let _ = fs::remove_dir_all(&dir);
        for name in ["kind-old-a", "kind-new-a", "other-old-a"] {
            write(&dir.join(name), b"").expect("written");
        }
        evict_others(&dir, "kind-", "kind-new-");
        assert_eq!(names(&dir), ["kind-new-a", "other-old-a"]);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn the_files_written_last_are_kept() {
        let dir = env::temp_dir().join(format!("flick-saved-keep-{}", process::id()));
        let _ = fs::remove_dir_all(&dir);
        let start = SystemTime::now() - Duration::from_secs(100);
        for (age, name) in ["first", "second", "third", "fourth"].iter().enumerate() {
            let path = dir.join(name);
            write(&path, b"").expect("written");
            let written = start + Duration::from_secs(age as u64);
            File::options()
                .write(true)
                .open(&path)
                .and_then(|file| file.set_modified(written))
                .expect("a time of writing");
        }
        keep_newest(&dir, 2);
        assert_eq!(names(&dir), ["fourth", "third"]);
        keep_newest(&dir, 5);
        assert_eq!(names(&dir), ["fourth", "third"]);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn what_is_due_once_a_day_waits_for_the_next_one() {
        let dir = env::temp_dir().join(format!("flick-saved-due-{}", process::id()));
        let _ = fs::remove_dir_all(&dir);
        let mark = dir.join("mark");
        assert!(!is_due(&mark), "nowhere to keep the mark");
        fs::create_dir_all(&dir).expect("a directory");
        assert_eq!([is_due(&mark), is_due(&mark)], [true, false]);
        File::options()
            .write(true)
            .open(&mark)
            .and_then(|file| file.set_modified(SystemTime::now() - Duration::from_hours(25)))
            .expect("a time of writing");
        assert_eq!([is_due(&mark), is_due(&mark)], [true, false]);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn the_caches_of_earlier_versions_go_once_nobody_writes_to_them() {
        let root = env::temp_dir().join(format!("flick-saved-retired-{}", process::id()));
        let _ = fs::remove_dir_all(&root);
        let aged = |dir: &str, days: u64| {
            let written = SystemTime::now() - Duration::from_hours(days * 24);
            File::open(root.join(dir))
                .and_then(|file| file.set_modified(written))
                .expect("a time of writing");
        };
        for path in [
            "modules/modules-0.5.0.json",
            "module-inputs/photos/one.png",
            "package-objects/ab/entry",
            "toolchain-step-v1/cd/entry",
            "graphs/entry",
        ] {
            write(&root.join(path), b"").expect("written");
        }
        // not what a version wrote
        aged("module-inputs/photos", 8);
        aged("module-inputs", 8);
        for dir in [
            "package-objects/ab",
            "package-objects",
            "toolchain-step-v1",
            "graphs",
        ] {
            aged(dir, 8);
        }
        aged("modules", 6);
        retire(&root);
        // a shard of the steps is new
        let left = ["graphs", "module-inputs", "modules", "toolchain-step-v1"];
        assert_eq!(names(&root), left);
        aged("modules/modules-0.5.0.json", 8);
        aged("modules", 8);
        aged("toolchain-step-v1/cd", 8);
        retire(&root);
        assert_eq!(names(&root), ["graphs", "module-inputs"]);
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn the_directories_written_last_are_kept_and_a_large_one_goes_in_parts() {
        let dir = env::temp_dir().join(format!("flick-saved-dirs-{}", process::id()));
        let _ = fs::remove_dir_all(&dir);
        let start = SystemTime::now() - Duration::from_secs(100);
        for (age, (name, files)) in [("large", REMOVED_AT_ONCE + 1), ("small", 1), ("last", 1)]
            .into_iter()
            .enumerate()
        {
            let inner = dir.join(name).join("inner");
            for file in 0..files {
                write(&inner.join(file.to_string()), b"").expect("written");
            }
            File::open(&inner)
                .and_then(|file| file.set_modified(start + Duration::from_secs(age as u64)))
                .expect("a time of writing");
        }
        write(&dir.join("a.json"), b"").expect("written");
        keep_newest_dirs(&dir, "inner", 2);
        assert_eq!(names(&dir), ["a.json", "large.old", "last", "small"]);
        assert_eq!(names(&dir.join("large.old/inner")).len(), 1);
        keep_newest_dirs(&dir, "inner", 2);
        assert_eq!(names(&dir), ["a.json", "last", "small"]);
        let _ = fs::remove_dir_all(&dir);
    }
}

#[cfg(test)]
#[path = "saved/concurrent_tests.rs"]
mod concurrent_tests;
