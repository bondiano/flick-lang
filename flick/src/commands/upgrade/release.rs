use std::process::Command;

use semver::Version;
use serde::Deserialize;

const RELEASES: &str = "https://api.github.com/repos/bondiano/flick-lang/releases";
const PAGE_SIZE: usize = 30;
const MAX_PAGES: usize = 1000;

#[derive(Deserialize)]
struct Release {
    tag_name: String,
    draft: bool,
    prerelease: bool,
}

impl Release {
    fn compiler_version(&self) -> Option<Version> {
        if self.draft || self.prerelease {
            return None;
        }
        let version = Version::parse(self.tag_name.strip_prefix('v')?).ok()?;
        (version.pre.is_empty() && version.build.is_empty()).then_some(version)
    }
}

/// Finds the highest published compiler version. An unavailable release list
/// leaves the installer to verify the archive from GitHub's latest download.
pub(super) fn latest() -> Result<Option<Version>, String> {
    let first = format!("{RELEASES}?per_page={PAGE_SIZE}");
    let mut newest = None;
    for page in 1..=MAX_PAGES {
        let url = if page == 1 {
            first.clone()
        } else {
            format!("{first}&page={page}")
        };
        let output = Command::new("curl")
            .args([
                "-q",
                "-fsSL",
                "--proto",
                "=https",
                "-H",
                "accept: application/vnd.github+json",
            ])
            .arg(url)
            .output()
            .map_err(|error| format!("cannot run curl to list compiler releases: {error}"))?;
        if !output.status.success() {
            return Ok(None);
        }
        let releases: Vec<Release> = serde_json::from_slice(&output.stdout)
            .map_err(|error| format!("invalid compiler release list: {error}"))?;
        newest = newest.max(releases.iter().filter_map(Release::compiler_version).max());
        if releases.len() < PAGE_SIZE {
            return Ok(newest);
        }
    }
    Err(format!(
        "listing compiler releases exceeded {MAX_PAGES} pages"
    ))
}
