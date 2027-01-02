//! The files and directories that a backend's package patterns name.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::{fs, io};

use super::{is_file, is_safe_pattern, present};

/// Whether any file under `root` matches one of `patterns`, or cannot be
/// told: then [`report`] says why.
pub(crate) fn any_match(root: &Path, patterns: &[String]) -> bool {
    let mut files = Vec::new();
    patterns.iter().filter(|p| is_safe_pattern(p)).any(|p| {
        let matched = matching(root, Path::new(""), p, false, &mut files);
        matched.is_err() || !files.is_empty()
    })
}

/// The files under `root` that `patterns` name, relative to it, and those a
/// pattern without `*` names though absent: creating one matters too.
pub(crate) fn named(root: &Path, patterns: &[String]) -> Vec<PathBuf> {
    let mut files = Vec::new();
    for pattern in patterns.iter().filter(|p| is_safe_pattern(p)) {
        if pattern.contains('*') {
            // what cannot be listed fails the report
            let _ = matching(root, Path::new(""), pattern, false, &mut files);
        } else {
            files.push(PathBuf::from(pattern));
        }
    }
    files
}

/// Unique top-level directory names referenced by `patterns`.
pub(crate) fn top_dirs(patterns: &[String]) -> Vec<String> {
    let mut dirs = BTreeSet::new();
    for pattern in patterns.iter().filter(|p| is_safe_pattern(p)) {
        if let Some((first, _)) = pattern.split_once('/')
            && !first.is_empty()
            && !first.contains('*')
        {
            dirs.insert(first.to_owned());
        }
    }
    dirs.into_iter().collect()
}

/// The first name of `pattern` and the pattern below it.
fn first_part(pattern: &str) -> (&str, Option<&str>) {
    (pattern.split_once('/')).map_or((pattern, None), |(part, rest)| (part, Some(rest)))
}

/// The names in `dir` that `part` of a pattern is for; one without `*` is for
/// itself, there or not.
fn names(dir: &Path, part: &str) -> Result<Vec<String>, String> {
    let Some((prefix, suffix)) = part.split_once('*') else {
        return Ok(vec![part.to_owned()]);
    };
    let listed = fs::read_dir(dir).and_then(Iterator::collect::<io::Result<Vec<_>>>);
    let mut names: Vec<_> = (present(dir, listed)?.into_iter().flatten())
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| {
            n.len() >= prefix.len() + suffix.len() && n.starts_with(prefix) && n.ends_with(suffix)
        })
        .collect();
    names.sort();
    Ok(names)
}

/// The directories whose names tell what `patterns` match under `root`.
pub(crate) fn listed(root: &Path, patterns: &[String]) -> Vec<PathBuf> {
    fn below(dir: &Path, pattern: &str, out: &mut Vec<PathBuf>) {
        let (part, rest) = first_part(pattern);
        if part.contains('*') {
            out.push(dir.to_path_buf());
        }
        let Some(rest) = rest else { return };
        // what cannot be listed fails the report
        for name in names(dir, part).unwrap_or_default() {
            below(&dir.join(name), rest, out);
        }
    }
    let mut dirs = Vec::new();
    for pattern in patterns.iter().filter(|p| is_safe_pattern(p)) {
        below(root, pattern, &mut dirs);
    }
    dirs
}

/// The files under `root` that `pattern` names, relative to it, `*` standing
/// for any one name, part of a name with a prefix or suffix, as `@*`. When
/// `include_missing_in_dir` is set, a leaf entry under an existing matched
/// subdirectory is also reported as absent so a backend can tell a broken or
/// empty package directory from one that is not installed.
pub(super) fn matching(
    root: &Path,
    at: &Path,
    pattern: &str,
    include_missing_in_dir: bool,
    out: &mut Vec<PathBuf>,
) -> Result<(), String> {
    let (part, rest) = first_part(pattern);
    for name in names(&root.join(at), part)? {
        let path = at.join(&name);
        if let Some(rest) = rest {
            matching(root, &path, rest, include_missing_in_dir, out)?;
        } else if is_file(&root.join(&path))?
            || (include_missing_in_dir
                && !at.as_os_str().is_empty()
                && fs::symlink_metadata(root.join(at)).is_ok())
        {
            out.push(path);
        }
    }
    Ok(())
}
