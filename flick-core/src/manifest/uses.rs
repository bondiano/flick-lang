//! The names under `[dependencies]` of a manifest read alone (for implicit
//! packages): the official packages its modules use, which the compiler
//! builds in before it and makes visible to it.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use serde::Deserialize;

use super::CONFIG_FILE;

/// The names `[dependencies]` of the manifest in `dir` declares; none when
/// there is no manifest, an error when it does not parse.
pub(crate) fn dependencies_in(dir: &Path) -> Result<Vec<String>, String> {
    fs::read_to_string(dir.join(CONFIG_FILE)).map_or_else(|_| Ok(Vec::new()), |text| named(&text))
}

fn named(manifest: &str) -> Result<Vec<String>, String> {
    #[derive(Deserialize)]
    struct Manifest {
        #[serde(default)]
        dependencies: BTreeMap<String, toml::Value>,
    }
    let manifest = toml::from_str::<Manifest>(manifest).map_err(|e| e.message().to_owned())?;
    Ok(manifest.dependencies.into_keys().collect())
}

#[cfg(test)]
mod tests {
    use super::named;

    #[test]
    fn the_dependencies_of_a_manifest_are_read_alone() {
        let http = "[package]\nname = \"http\"\nversion = \"0.3.0\"\n\n[project]\nkind = \"lib\"\n\n[dependencies]\nstream = \"0.3.0\"\nstd = { path = \"../std\" }\n";
        assert_eq!(named(http), Ok(vec!["std".to_owned(), "stream".to_owned()]));
        assert_eq!(named("[project]\nkind = \"lib\"\n"), Ok(Vec::new()));
        assert!(named("[dependencies\n").is_err());
    }
}
