//! Describe what changed in the lock, including the dependencies of a fetched
//! library and the official backend. A refetch can also leave a pin unchanged.

use std::collections::BTreeMap;
use std::fmt::Write;

use flick_core::project::lock::Lock;

#[derive(Default)]
pub(super) struct Summary {
    pub count: usize,
    pub details: String,
    pub warnings: Vec<String>,
}

#[derive(PartialEq, Eq)]
struct Pin<'a> {
    version: &'a str,
    checksum: &'a str,
    source: &'a str,
}

fn pins(lock: &Lock) -> BTreeMap<&str, Pin<'_>> {
    let libraries = lock.packages.iter().map(|p| {
        (
            p.name.as_str(),
            Pin {
                version: &p.version,
                checksum: &p.checksum,
                source: &p.source,
            },
        )
    });
    let backends = lock.backends.iter().map(|p| {
        (
            p.id.as_str(),
            Pin {
                version: &p.version,
                checksum: &p.sha256,
                source: &p.url,
            },
        )
    });
    libraries.chain(backends).collect()
}

pub(super) fn changes(before: &Lock, after: &Lock, fetched: &[String]) -> Summary {
    let mut previous = pins(before);
    let mut summary = Summary::default();
    for (name, new) in pins(after) {
        let old = previous.remove(name);
        if old.as_ref() == Some(&new) && !fetched.iter().any(|n| n == name) {
            continue;
        }
        let name = name.escape_debug();
        let version = new.version.escape_debug();
        let out = &mut summary.details;
        summary.count += 1;
        match old {
            None => {
                let _ = writeln!(out, "  {name}  added {version}");
            }
            Some(old) if old == new => {
                let _ = writeln!(out, "  {name}  {version} (unchanged)");
            }
            Some(old) => {
                let why = if old.version != new.version {
                    ""
                } else if old.checksum != new.checksum {
                    " (contents changed)"
                } else {
                    " (source changed)"
                };
                let _ = writeln!(
                    out,
                    "  {name}  {} -> {version}{why}",
                    old.version.escape_debug()
                );
                if let (Some((from, a)), Some((to, b))) = (git_pin(old.source), git_pin(new.source))
                {
                    if from == to && old.checksum != new.checksum {
                        summary.warnings.push(format!(
                            "warning: {name} changed contents under the same Git tag"
                        ));
                    }
                    if a != b
                        && commit_id(a)
                        && commit_id(b)
                        && let Some(repo) = github(from)
                        && github(to) == Some(repo)
                    {
                        let _ = writeln!(out, "    https://github.com/{repo}/compare/{a}...{b}");
                    }
                }
            }
        }
    }
    for (name, old) in previous {
        summary.count += 1;
        let _ = writeln!(
            summary.details,
            "  {}  removed {}",
            name.escape_debug(),
            old.version.escape_debug()
        );
    }
    summary
}

/// Split a locked Git source at the final '#' so a tag may itself contain one.
fn git_pin(source: &str) -> Option<(&str, &str)> {
    let (key, commit) = source.strip_prefix("git+")?.rsplit_once('#')?;
    key.contains("?tag=").then_some((key, commit))
}

fn commit_id(commit: &str) -> bool {
    matches!(commit.len(), 40 | 64) && commit.bytes().all(|b| b.is_ascii_hexdigit())
}

/// Construct links only from a plain owner/repository pair. Never echo the
/// supplied URL, which may contain credentials, query strings or local paths.
fn github(key: &str) -> Option<&str> {
    let (url, _) = key.split_once("?tag=")?;
    let path = url
        .strip_prefix("https://github.com/")
        .or_else(|| url.strip_prefix("git@github.com:"))
        .or_else(|| url.strip_prefix("ssh://git@github.com/"))?;
    let path = path.strip_suffix(".git").unwrap_or(path);
    let (owner, repo) = path.split_once('/')?;
    let valid = |s: &str| {
        !matches!(s, "" | "." | "..")
            && s.bytes()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'.' | b'-' | b'_'))
    };
    (valid(owner) && valid(repo)).then_some(path)
}

#[cfg(test)]
mod tests {
    use super::*;
    use flick_core::project::lock::Locked;

    fn package(source: &str, checksum: &str) -> Lock {
        Lock {
            packages: vec![Locked {
                name: "geo".into(),
                version: "1.0.0".into(),
                source: source.into(),
                checksum: checksum.into(),
            }],
            ..Lock::default()
        }
    }

    #[test]
    fn links_require_the_same_plain_github_repository_and_real_commit_ids() {
        let a = "a".repeat(40);
        let b = "b".repeat(40);
        let old = package(
            &format!("git+https://github.com/owner/lib.git?tag=v1#{a}"),
            "same",
        );
        for url in [
            "git@github.com:owner/lib",
            "ssh://git@github.com/owner/lib.git",
        ] {
            let new = package(&format!("git+{url}?tag=v2#{b}"), "same");
            let report = changes(&old, &new, &[]);
            assert!(
                report
                    .details
                    .contains(&format!("https://github.com/owner/lib/compare/{a}...{b}"))
            );
            assert!(report.warnings.is_empty());
        }
        for source in [
            format!("git+https://secret@github.com/owner/lib?tag=v2#{b}"),
            format!("git+https://github.com/owner/lib?token=secret?tag=v2#{b}"),
            format!("git+https://github.com/owner/other?tag=v2#{b}"),
            format!("git+https://github.com.example/owner/lib?tag=v2#{b}"),
            "git+https://github.com/owner/lib?tag=v2#secret".into(),
            "url+https://secret.example/lib".into(),
        ] {
            let report = changes(&old, &package(&source, "next"), &[]);
            assert!(
                !report.details.contains("https://") && !report.details.contains("secret"),
                "{}",
                report.details
            );
            assert!(report.warnings.is_empty());
        }
    }

    #[test]
    fn a_new_commit_with_the_same_tree_is_not_a_content_warning() {
        let key = "git+file:///repo?tag=v1&subdir=lib";
        let old = package(&format!("{key}#{}", "a".repeat(40)), "same");
        let new = package(&format!("{key}#{}", "b".repeat(40)), "same");
        let report = changes(&old, &new, &[]);
        assert_eq!(report.count, 1);
        assert!(report.warnings.is_empty());
        assert!(!report.details.contains("file:"));
        assert_eq!(changes(&old, &old, &[]).count, 0);
        let removed = changes(&old, &Lock::default(), &[]);
        assert_eq!(removed.details, "  geo  removed 1.0.0\n");
    }
}
