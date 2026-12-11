//! `roles` and `flick` in `[package]` of a manifest read alone (for implicit
//! packages): the version of the roles its modules declare and the compiler
//! version requirement it declares, which the compiler checks before it builds
//! the package in.

use std::fs;
use std::path::Path;

use serde::Deserialize;

use super::CONFIG_FILE;

/// The `roles` ABI version and `[package] flick` compiler version requirement
/// of the manifest in `dir`; none when a field is omitted or the manifest does
/// not parse, as the build of its own project reports it.
pub(crate) fn compat_in(dir: &Path) -> (Option<u32>, Option<String>) {
    fs::read_to_string(dir.join(CONFIG_FILE))
        .ok()
        .map_or((None, None), |text| parsed(&text))
}

fn parsed(manifest: &str) -> (Option<u32>, Option<String>) {
    #[derive(Deserialize)]
    struct Package {
        roles: Option<u32>,
        flick: Option<String>,
    }
    #[derive(Deserialize)]
    struct Manifest {
        package: Option<Package>,
    }
    toml::from_str::<Manifest>(manifest)
        .ok()
        .and_then(|m| m.package)
        .map_or((None, None), |p| (p.roles, p.flick))
}

/// Whether the semver requirement `requirement` includes `version`.
pub(crate) fn compiles_with(requirement: &str, version: &str) -> bool {
    match (
        semver::VersionReq::parse(requirement),
        semver::Version::parse(version),
    ) {
        (Ok(requirement), Ok(version)) => requirement.matches(&version),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::{compiles_with, parsed};

    #[test]
    fn the_roles_and_flick_range_of_a_manifest_are_read_alone() {
        let std = "[package]\nname = \"std\"\nversion = \"0.3.0\"\nflick = \">=0.3, <0.4\"\nroles = 1\n\n[project]\nkind = \"lib\"\n";
        assert_eq!(parsed(std), (Some(1), Some(">=0.3, <0.4".to_owned())));
        assert_eq!(
            parsed("[package]\nname = \"geo\"\nversion = \"1.0.0\"\n"),
            (None, None)
        );
        assert_eq!(parsed("[project]\nkind = \"lib\"\n"), (None, None));
    }

    #[test]
    fn flick_range_matching_checks_semver() {
        assert!(compiles_with(">=0.3, <0.4", "0.3.0"));
        assert!(compiles_with(">=0.3, <0.4", "0.3.5"));
        assert!(!compiles_with(">=0.3, <0.4", "0.4.0"));
        assert!(!compiles_with(">=0.4, <0.5", "0.3.0"));
        assert!(!compiles_with("not-semver", "0.3.0"));
    }
}
