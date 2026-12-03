//! Pack the declared source guest and its package-local build dependencies.

use std::collections::BTreeSet;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use flick_core::project::{self, CONFIG_FILE, config, lock::LOCK_FILE};
use flick_core::source::FileId;

use super::{SkipSet, collect_sources};

pub(super) fn collect(
    author: &Path,
    root: &Path,
    skip: &SkipSet,
    visited: &mut BTreeSet<PathBuf>,
    files: &mut Vec<PathBuf>,
) -> io::Result<()> {
    let dir = fs::canonicalize(author)?;
    if !dir.starts_with(root) {
        return Err(io::Error::new(
            io::ErrorKind::PermissionDenied,
            format!(
                "source plugin dependency {} is outside the package. Use a git or URL dependency or put its sources inside the package",
                author.display()
            ),
        ));
    }
    if !visited.insert(dir) {
        return Ok(());
    }
    let file = author.join(CONFIG_FILE);
    let config = config::parse(&fs::read_to_string(&file)?, FileId::default())
        .map_err(|why| io::Error::new(io::ErrorKind::InvalidData, why.message))?;
    files.push(file);
    let lock = author.join(LOCK_FILE);
    if lock.is_file() {
        files.push(lock);
    }
    let source = project::normalize(&author.join(config.source_dir));
    if !source.canonicalize()?.starts_with(root) {
        return Err(io::Error::new(
            io::ErrorKind::PermissionDenied,
            "plugin source directory points outside the package root",
        ));
    }
    let start = files.len();
    collect_sources(&source, skip, files)?;
    if source == project::normalize(author) {
        let out = project::normalize(&author.join(config.build.out_dir));
        let extra = files.split_off(start);
        files.extend(extra.into_iter().filter(|file| !file.starts_with(&out)));
    }
    for dependency in config.dependencies {
        if let Some(relative) = dependency.path() {
            collect(
                &project::normalize(&author.join(relative)),
                root,
                skip,
                visited,
                files,
            )?;
        }
    }
    Ok(())
}
