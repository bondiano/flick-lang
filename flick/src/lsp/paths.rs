//! Where files are on disk, with the links in their paths resolved.

use std::cell::RefCell;
use std::collections::HashMap;
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};

use flick_core::project;

pub(crate) fn canonical(path: &Path) -> PathBuf {
    path.canonicalize()
        .unwrap_or_else(|_| match (path.parent(), path.file_name()) {
            (Some(parent), Some(name)) => canonical(parent).join(name),
            _ => project::normalize(path),
        })
}

/// What one analysis learns of the disk, each asked once: to find where a
/// path leads the system looks at every directory above it. The keys are
/// texts: a path takes longer to hash.
#[derive(Default)]
pub(super) struct Paths {
    found: RefCell<HashMap<OsString, Found>>,
    /// The closest directory with a manifest, by the directory it is above.
    homes: RefCell<HashMap<OsString, Option<PathBuf>>>,
}

#[derive(Clone)]
struct Found {
    at: PathBuf,
    /// Nothing has this name, as of most modules that an import may mean.
    gone: bool,
}

impl Paths {
    pub(super) fn canonical(&self, path: &Path) -> PathBuf {
        self.find(path).at
    }

    /// Whether there was nothing at `path` when the analysis first looked.
    pub(super) fn gone(&self, path: &Path) -> bool {
        self.find(path).gone
    }

    fn find(&self, path: &Path) -> Found {
        if let Some(known) = self.found.borrow().get(path.as_os_str()) {
            return known.clone();
        }
        let above = path.parent().zip(path.file_name());
        let gone = above.and_then(|(dir, name)| {
            let dir = self.find(dir);
            (dir.gone || fs::symlink_metadata(path).is_err()).then(|| dir.at.join(name))
        });
        self.keep(
            path,
            Found {
                gone: gone.is_some(),
                at: gone.unwrap_or_else(|| canonical(path)),
            },
        )
    }

    /// [`Self::canonical`] of a path that listing `top` gave. It has the
    /// names it is listed by, so it is where the directory is unless it is
    /// a link.
    pub(super) fn listed(&self, path: &Path, top: &Path) -> PathBuf {
        let known = self.found.borrow().get(path.as_os_str()).cloned();
        if let Some(known) = known {
            return known.at;
        }
        let is_link = || fs::symlink_metadata(path).map_or(true, |found| found.is_symlink());
        match (path.parent(), path.file_name()) {
            (Some(dir), Some(name)) if path != top && !is_link() => {
                let at = self.listed(dir, top).join(name);
                self.keep(path, Found { at, gone: false }).at
            }
            _ => self.canonical(path),
        }
    }

    fn keep(&self, path: &Path, found: Found) -> Found {
        let mut known = self.found.borrow_mut();
        known.insert(path.into(), found.clone());
        found
    }

    /// The closest directory from `dir` up whose manifest `has` finds.
    pub(super) fn home(&self, dir: &Path, has: &dyn Fn(&Path) -> bool) -> Option<PathBuf> {
        if let Some(known) = self.homes.borrow().get(dir.as_os_str()) {
            return known.clone();
        }
        let home = if has(&dir.join(project::CONFIG_FILE)) {
            Some(dir.to_owned())
        } else {
            dir.parent().and_then(|above| self.home(above, has))
        };
        (self.homes.borrow_mut()).insert(dir.into(), home.clone());
        home
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn the_closest_manifest_counts() {
        use std::path::{Path, PathBuf};

        use super::Paths;

        let has = |manifest: &Path| {
            ["/a/flick.toml", "/a/b/c/flick.toml"].contains(&manifest.to_str().expect("text"))
        };
        let paths = Paths::default();
        for (dir, home) in [
            ("/a/b/c/d", Some("/a/b/c")),
            ("/a/b/e", Some("/a")),
            ("/a/b", Some("/a")),
            ("/a/b/c", Some("/a/b/c")),
            ("/x/y", None),
            ("/x", None),
        ] {
            assert_eq!(
                paths.home(Path::new(dir), &has),
                home.map(PathBuf::from),
                "{dir}"
            );
        }
    }

    #[cfg(unix)]
    #[test]
    fn a_listed_file_is_where_the_system_says() {
        use std::os::unix::fs::symlink;
        use std::{env, fs, process};

        use super::{Paths, canonical};

        let at = env::temp_dir().join(format!("flick-listed-files-{}", process::id()));
        let _ = fs::remove_dir_all(&at);
        let (real, linked) = (at.join("real"), at.join("linked"));
        fs::create_dir_all(&real).expect("a directory");
        fs::write(real.join("a.fl"), "").expect("a file");
        symlink(&real, &linked).expect("a link to a directory");
        symlink(real.join("a.fl"), real.join("b.fl")).expect("a link to a file");
        symlink(at.join("gone"), real.join("c.fl")).expect("a link to nothing");
        for name in [
            "a.fl",
            "b.fl",
            "c.fl",
            "none.fl",
            "none/a.fl",
            "../real/a.fl",
        ] {
            for dir in [&real, &linked] {
                let path = dir.join(name);
                let (at, shown) = (canonical(&path), path.display());
                assert_eq!(Paths::default().listed(&path, dir), at, "{shown}");
                let paths = Paths::default();
                assert_eq!(paths.canonical(&path), at, "{shown}");
                let there = fs::symlink_metadata(&path).is_ok();
                assert_eq!(paths.gone(&path), !there, "{shown}");
            }
        }
        fs::remove_dir_all(&at).expect("the directory goes");
    }
}
