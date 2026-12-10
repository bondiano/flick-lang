//! `roles` in `[package]` of a manifest read alone (for implicit packages):
//! the version of the roles its modules declare, which the compiler checks
//! against its own before it builds the package in.

use std::fs;
use std::path::Path;

use serde::Deserialize;

use super::CONFIG_FILE;

/// The `roles` of the manifest in `dir`; none when it names none or does
/// not parse, as the build of its own project reports it.
pub(crate) fn roles_in(dir: &Path) -> Option<u32> {
    fs::read_to_string(dir.join(CONFIG_FILE))
        .ok()
        .and_then(|text| named(&text))
}

fn named(manifest: &str) -> Option<u32> {
    #[derive(Deserialize)]
    struct Package {
        roles: Option<u32>,
    }
    #[derive(Deserialize)]
    struct Manifest {
        package: Option<Package>,
    }
    toml::from_str::<Manifest>(manifest).ok()?.package?.roles
}

#[cfg(test)]
mod tests {
    use super::named;

    #[test]
    fn the_roles_of_a_manifest_are_read_alone() {
        let std = "[package]\nname = \"std\"\nversion = \"0.3.0\"\nroles = 1\n\n[project]\nkind = \"lib\"\n";
        assert_eq!(named(std), Some(1));
        assert_eq!(
            named("[package]\nname = \"geo\"\nversion = \"1.0.0\"\n"),
            None
        );
        assert_eq!(named("[project]\nkind = \"lib\"\n"), None);
    }
}
