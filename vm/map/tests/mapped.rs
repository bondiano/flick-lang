//! What a mapping does when its file is not what it was.

use std::fs::{self, File, Permissions};
use std::io::ErrorKind;
use std::path::PathBuf;
use std::process;

use flick_vm_map::MappedFile;

/// A read-only file of its own for the test `name`.
fn file(name: &str, bytes: &[u8]) -> PathBuf {
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}-{}", process::id()));
    fs::write(&path, bytes).expect("write");
    let mut rights = fs::metadata(&path).expect("metadata").permissions();
    rights.set_readonly(true);
    fs::set_permissions(&path, rights).expect("read-only");
    path
}

/// Lets the owner write the file again, as a careless deployment does.
#[cfg(unix)]
fn writable(path: &PathBuf) -> File {
    use std::os::unix::fs::PermissionsExt as _;
    fs::set_permissions(path, Permissions::from_mode(0o644)).expect("writable");
    File::options().write(true).open(path).expect("open")
}

#[test]
fn a_mapping_gives_copies_of_the_bytes_inside_it() {
    let path = file("bytes", b"0123456789");
    let map = MappedFile::open(&path).expect("map");
    assert_eq!(map.len(), 10);
    assert_eq!(map.copy(3..6).expect("inside"), b"345");
    assert_eq!(map.copy(10..10).expect("empty"), b"");
    for outside in [9..11, 11..12, usize::MAX - 1..usize::MAX] {
        assert_eq!(
            map.copy(outside).expect_err("outside").kind(),
            ErrorKind::UnexpectedEof
        );
    }
}

#[cfg(unix)]
#[test]
fn a_file_that_somebody_may_write_is_refused() {
    let path = file("writable", b"0123456789");
    drop(writable(&path));
    let err = MappedFile::open(&path).expect_err("refused");
    assert_eq!(err.kind(), ErrorKind::PermissionDenied);
}

#[cfg(unix)]
#[test]
fn a_file_that_lost_its_end_is_an_error() {
    let path = file("shorter", &vec![7; 20_000]);
    let map = MappedFile::open(&path).expect("map");
    writable(&path).set_len(100).expect("truncate");
    // even for bytes that are still there, since the file is another one now
    for at in [0..10, 15_000..15_010] {
        assert_eq!(
            map.copy(at).expect_err("shorter").kind(),
            ErrorKind::UnexpectedEof
        );
    }
}

/// The way to replace a program: the old one stays whole for who maps it.
#[cfg(unix)]
#[test]
fn a_file_renamed_over_a_mapped_one_leaves_it_alone() {
    let (old, new) = (file("old", b"old"), file("new", b"new"));
    let map = MappedFile::open(&old).expect("map");
    fs::rename(&new, &old).expect("rename");
    assert_eq!(map.copy(0..3).expect("the first file"), b"old");
    let next = MappedFile::open(&old).expect("map");
    assert_eq!(next.copy(0..3).expect("the second file"), b"new");
    fs::remove_file(&old).expect("remove");
    assert_eq!(next.copy(0..3).expect("still mapped"), b"new");
}
