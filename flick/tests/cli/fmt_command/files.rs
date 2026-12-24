use super::{MESSY, TIDY, flick, fs, path};

#[test]
fn fmt_preserves_private_permissions_and_does_not_claim_a_sibling() {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};

    let dir = path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("fmt_private");
    fs::create_dir_all(&dir).expect("tmp dir");
    let file = dir.join("private.fl");
    let sibling = dir.join("private.fl.flick-fmt");
    fs::write(&sibling, "unrelated").expect("sibling");
    for mode in [0o600, 0o750] {
        fs::write(&file, MESSY).expect("source");
        fs::set_permissions(&file, fs::Permissions::from_mode(mode)).expect("mode");
        let before = fs::metadata(&file).expect("original");
        let out = flick(&["fmt", file.to_str().expect("path")]);
        assert!(out.status.success(), "{out:?}");
        let after = fs::metadata(&file).expect("formatted");
        assert_eq!(after.mode() & 0o7777, mode);
        assert_eq!((after.uid(), after.gid()), (before.uid(), before.gid()));
        assert_eq!(fs::read_to_string(&file).expect("source"), TIDY);
        assert_eq!(fs::read_to_string(&sibling).expect("sibling"), "unrelated");
    }
}

#[test]
fn fmt_refuses_to_split_links_and_leaves_the_source_whole() {
    use std::os::unix::fs::{MetadataExt, symlink};

    let dir = path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("fmt_links");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("tmp dir");
    let file = dir.join("original.fl");
    let other = dir.join("other.fl");
    let link = dir.join("link.fl");
    fs::write(&file, MESSY).expect("source");
    fs::hard_link(&file, &other).expect("hard link");
    symlink(&file, &link).expect("symlink");
    for path in [&file, &link] {
        let out = flick(&["fmt", "--layout-only", path.to_str().expect("path")]);
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert!(String::from_utf8_lossy(&out.stderr).contains("FLICK-P004"));
        assert_eq!(fs::read_to_string(path).expect("source"), MESSY);
    }
    assert_eq!(fs::metadata(&other).expect("still shared").nlink(), 2);
    assert!(link.is_symlink());
}
