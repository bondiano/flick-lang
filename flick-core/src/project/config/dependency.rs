//! The entries of `[dependencies]`: a source of one kind, or the version of an
//! official package, which names its release in the official repository.

use std::collections::BTreeMap;
use std::{fmt, ops};

use serde::de::value::MapAccessDeserializer;
use serde::de::{self, MapAccess, Visitor};
use serde::{Deserialize, Deserializer};
use toml::Spanned;

use super::{Dependency, Source, official_source};
use crate::diagnostics::{Diagnostic, codes};
use crate::implicit_packages::{STD, is_official_package, official_packages};
use crate::source::Span;

/// The keys of a dependency's table, as written.
#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Table {
    path: Option<String>,
    git: Option<String>,
    tag: Option<String>,
    subdir: Option<String>,
    url: Option<String>,
    sha256: Option<String>,
    version: Option<String>,
    prelude: Option<bool>,
}

/// A dependency as written: `name = "0.3.0"`, or a table of its keys.
pub(super) struct RawDependency(Table);

impl<'de> Deserialize<'de> for RawDependency {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Written;
        impl<'de> Visitor<'de> for Written {
            type Value = Table;

            fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
                f.write_str("a version, as \"0.3.0\", or a table of one source")
            }

            fn visit_str<E: de::Error>(self, version: &str) -> Result<Table, E> {
                Ok(Table {
                    version: Some(version.to_owned()),
                    ..Table::default()
                })
            }

            fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<Table, A::Error> {
                // the derived table keeps rejecting unknown keys by name
                Table::deserialize(MapAccessDeserializer::new(map))
            }
        }
        deserializer.deserialize_any(Written).map(RawDependency)
    }
}

/// The dependencies of `[dependencies]`, each with one source, and whether a
/// declared `std` brings `Std.Prelude` into the project's modules.
pub(super) fn dependencies(
    raw: BTreeMap<String, Spanned<RawDependency>>,
    span: &dyn Fn(ops::Range<usize>) -> Span,
) -> Result<(Vec<Dependency>, bool), Diagnostic> {
    let mut prelude = true;
    let mut out = Vec::with_capacity(raw.len());
    for (name, value) in raw {
        let at = span(value.span());
        let (source, brings) = dependency(&name, value.into_inner().0).map_err(|message| {
            Diagnostic::error(codes::P032, format!("dependency `{name}`: {message}"), at)
        })?;
        if name == STD {
            prelude = brings;
        }
        out.push(Dependency {
            name,
            source,
            span: at,
        });
    }
    Ok((out, prelude))
}

/// The source of the dependency `name` and whether it brings its prelude.
fn dependency(name: &str, mut table: Table) -> Result<(Source, bool), String> {
    let prelude = table.prelude.take();
    if prelude.is_some() && name != STD {
        return Err(format!(
            "`prelude` belongs to `{STD}`, whose prelude its dependents import"
        ));
    }
    let source = match table.version.take() {
        Some(version) => official(name, &version, &table)?,
        None => source(RawDependency(table))?,
    };
    Ok((source, prelude.unwrap_or(true)))
}

/// The release `version` of the official package `name`.
fn official(name: &str, version: &str, rest: &Table) -> Result<Source, String> {
    if !is_official_package(name) {
        if let Some(replacement) = crate::implicit_packages::renamed_package(name) {
            return Err(format!(
                "replace `{name}` with `{replacement}` in `[dependencies]` and use the release matching this compiler"
            ));
        }
        let official: Vec<&str> = official_packages().collect();
        let official = official.join("`, `");
        return Err(format!(
            "a version alone names an official package (`{official}`); give `{name}` one source: \
             `{{ path = \"…\" }}`, `{{ git = \"…\", tag = \"…\" }}` or `{{ url = \"…\", sha256 = \"…\" }}`"
        ));
    }
    let Table {
        path,
        git,
        tag,
        subdir,
        url,
        sha256,
        ..
    } = rest;
    if [path, git, tag, subdir, url, sha256]
        .iter()
        .any(|key| key.is_some())
    {
        return Err(
            "`version` names the official release: give no `path`, `git` or `url` keys with it"
                .to_owned(),
        );
    }
    if !is_release(version) {
        return Err(format!(
            "`{version}` is not a release: write three numbers, as `0.3.0`"
        ));
    }
    Ok(official_source(name, version))
}

/// Whether `version` is `x.y.z`, three numbers.
fn is_release(version: &str) -> bool {
    let parts: Vec<&str> = version.split('.').collect();
    parts.len() == 3
        && (parts.iter()).all(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()))
}

/// One source of a dependency or a plugin: a path, a git tag or a tarball.
pub(super) fn source(raw: RawDependency) -> Result<Source, String> {
    let Table {
        path,
        git,
        tag,
        subdir,
        url,
        sha256,
        version,
        prelude,
    } = raw.0;
    if version.is_some() || prelude.is_some() {
        return Err("`version` and `prelude` belong to an entry of `[dependencies]`".to_owned());
    }
    match (path, git, url) {
        (Some(path), None, None) if tag.is_none() && subdir.is_none() && sha256.is_none() => {
            Ok(Source::Path(path))
        }
        (None, Some(url), None) if sha256.is_none() => match tag {
            Some(tag) => Ok(Source::Git { url, tag, subdir }),
            None => Err("a `git` dependency names its `tag`".to_owned()),
        },
        (None, None, Some(url)) if tag.is_none() && subdir.is_none() => match sha256 {
            Some(sha256) if is_sha256(&sha256) => Ok(Source::Url { url, sha256 }),
            Some(_) => Err("`sha256` is 64 hexadecimal digits".to_owned()),
            None => Err("a `url` dependency names the `sha256` of its tarball".to_owned()),
        },
        _ => Err(
            "give one source: `{ path = \"…\" }`, `{ git = \"…\", tag = \"…\" }` or \
             `{ url = \"…\", sha256 = \"…\" }`"
                .to_owned(),
        ),
    }
}

pub(super) fn is_sha256(text: &str) -> bool {
    text.len() == 64 && text.bytes().all(|b| b.is_ascii_hexdigit())
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::ops::Range;

    use toml::Spanned;

    use super::{RawDependency, dependencies, source};
    use crate::project::config::{OFFICIAL_REPOSITORY, Source};
    use crate::source::{FileId, Span};

    fn raw(text: &str) -> Result<Source, String> {
        source(toml::from_str::<RawDependency>(text).expect("valid toml"))
    }

    /// The `[dependencies]` of `text` and whether `std` brings its prelude,
    /// or the message of the error.
    fn declared(text: &str) -> Result<(Vec<(String, Source)>, bool), String> {
        #[derive(serde::Deserialize)]
        struct Manifest {
            dependencies: BTreeMap<String, Spanned<RawDependency>>,
        }
        let manifest: Manifest = toml::from_str(text).map_err(|e| e.message().to_owned())?;
        let span = |r: Range<usize>| {
            let at = |n: usize| u32::try_from(n).expect("a short manifest");
            Span::new(FileId::default(), at(r.start), at(r.end))
        };
        let (found, prelude) =
            dependencies(manifest.dependencies, &span).map_err(|d| d.message.clone())?;
        Ok((
            found.into_iter().map(|d| (d.name, d.source)).collect(),
            prelude,
        ))
    }

    fn official(name: &str, version: &str) -> Source {
        Source::Git {
            url: OFFICIAL_REPOSITORY.into(),
            tag: format!("std-v{version}"),
            subdir: Some(format!("packages/{name}")),
        }
    }

    #[test]
    fn a_dependency_has_one_source() {
        assert_eq!(raw("path = \"../lib\""), Ok(Source::Path("../lib".into())));
        assert_eq!(
            raw("git = \"https://x/y\"\ntag = \"v1\"\nsubdir = \"packages/std\""),
            Ok(Source::Git {
                url: "https://x/y".into(),
                tag: "v1".into(),
                subdir: Some("packages/std".into()),
            })
        );
        let sha = "ab".repeat(32);
        assert!(raw(&format!("url = \"https://x/y.tgz\"\nsha256 = \"{sha}\"")).is_ok());
        assert!(raw("git = \"https://x/y\"").is_err());
        assert!(raw("url = \"https://x/y.tgz\"\nsha256 = \"short\"").is_err());
        assert!(raw("path = \"a\"\ngit = \"b\"").is_err());
        assert!(raw("path = \"a\"\ntag = \"v1\"").is_err());
        // a plugin of a workspace names a source, never a release
        assert!(raw("version = \"0.3.0\"").is_err());
    }

    #[test]
    fn a_version_names_the_official_release_of_an_official_package() {
        let (found, prelude) =
            declared("[dependencies]\nstd = \"0.3.0\"\nhttp = { version = \"0.3.1\" }\n")
                .expect("official packages");
        assert_eq!(
            found,
            vec![
                ("http".to_owned(), official("http", "0.3.1")),
                ("std".to_owned(), official("std", "0.3.0")),
            ]
        );
        assert!(prelude);
    }

    #[test]
    fn only_a_version_of_the_retired_rpc_package_suggests_its_successor() {
        let error = declared("[dependencies]\nrpc = \"0.5.0\"\n").expect_err("renamed provider");
        assert!(error.contains("replace `rpc` with `void-rpc`"), "{error}");
        let (found, _) =
            declared("[dependencies]\nrpc = { path = \"../rpc\" }\n").expect("ordinary package");
        assert_eq!(found, [("rpc".to_owned(), Source::Path("../rpc".into()))]);
    }

    #[test]
    fn prelude_turns_off_only_on_std() {
        for text in [
            "[dependencies]\nstd = { version = \"0.3.0\", prelude = false }\n",
            "[dependencies]\nstd = { path = \"../std\", prelude = false }\n",
            "[dependencies]\nstd = { git = \"https://x/y\", tag = \"v1\", prelude = false }\n",
        ] {
            let (_, prelude) = declared(text).expect(text);
            assert!(!prelude, "{text}");
        }
        let (_, prelude) =
            declared("[dependencies]\nstd = { path = \"../std\", prelude = true }\n").expect("on");
        assert!(prelude);
        let error = declared("[dependencies]\nhttp = { version = \"0.3.0\", prelude = false }\n")
            .expect_err("only std has a prelude");
        assert!(error.contains("`prelude` belongs to `std`"), "{error}");
    }

    #[test]
    fn a_version_is_wrong_beside_a_source_on_another_name_or_unlike_a_release() {
        for (text, expected) in [
            (
                "geo = \"1.0.0\"",
                "a version alone names an official package",
            ),
            (
                "geo = { version = \"1.0.0\" }",
                "a version alone names an official package",
            ),
            (
                "std = { version = \"0.3.0\", path = \"../std\" }",
                "give no `path`, `git` or `url` keys",
            ),
            ("std = \"0.3\"", "is not a release"),
            ("std = \"0.3.0-beta\"", "is not a release"),
            ("std = \"v0.3.0\"", "is not a release"),
        ] {
            let error = declared(&format!("[dependencies]\n{text}\n")).expect_err(text);
            assert!(error.contains(expected), "{text}: {error}");
        }
    }

    #[test]
    fn unknown_keys_and_wrong_types_stay_errors() {
        let error = declared("[dependencies]\nstd = { verison = \"0.3.0\" }\n")
            .expect_err("a misspelt key");
        assert!(error.contains("verison"), "{error}");
        assert!(
            declared("[dependencies]\nstd = { version = \"0.3.0\", prelude = \"no\" }\n").is_err()
        );
        assert!(declared("[dependencies]\nstd = 3\n").is_err());
    }
}
