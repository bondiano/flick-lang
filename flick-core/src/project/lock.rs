//! `flick.lock`: the exact sources of every fetched dependency of a project,
//! direct or not, so that a build fetches the same files each time.

use std::fmt::Write;
use std::path::{Path, PathBuf};

use serde::Deserialize;

use super::config::Source;
use crate::diagnostics::{Diagnostic, codes};
use crate::source::{FileId, Span};

pub const LOCK_FILE: &str = "flick.lock";

const LOCK_VERSION: i64 = 1;

/// The pinned packages of a project.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Lock {
    pub packages: Vec<Locked>,
    /// The components of the plugins of the dependencies, as `install` found them.
    pub plugins: Vec<LockedPlugin>,
    /// The components of their VM plugins: a package may ship both.
    pub vm_plugins: Vec<LockedPlugin>,
    /// The official backend the project builds with when it pins none.
    pub backends: Vec<LockedBackend>,
    /// Third-party templates used by `flick new --from` or `flick init --from`.
    pub templates: Vec<LockedTemplate>,
}

/// A third-party template package pinned by `flick new --from` or `flick init --from`.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LockedTemplate {
    pub template: String,
    pub package: String,
    pub version: String,
    /// `path+<rel>`, `url+<url>`, or `git+<url>?tag=<tag>[&subdir=<dir>]#<commit>`.
    pub source: String,
    /// `sha256:` and the tree hash (git/url) or component hash (path).
    pub checksum: String,
    /// `sha256:` and the digest of the loaded WebAssembly component.
    pub component: String,
    /// For `url` sources, `sha256:` and the verified tarball digest.
    #[serde(default)]
    pub archive: Option<String>,
}

/// An official backend component, a release asset kept in the package store
/// by its digest.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LockedBackend {
    pub id: String,
    pub version: String,
    pub sha256: String,
    /// Where it was downloaded from.
    pub url: String,
}

/// The WebAssembly component of the plugin of a dependency: a local one is
/// built in place, so the lock says which build the project was installed with.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LockedPlugin {
    /// The dependency.
    pub name: String,
    /// The component's path from the project's root.
    pub component: String,
    /// `sha256:` and the hash of the component.
    pub checksum: String,
}

/// One fetched package: what the manifest named and what was fetched.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Locked {
    pub name: String,
    pub version: String,
    /// [`Source::key`], then `#` and the commit of a git source.
    pub source: String,
    /// `sha256:` and the hash of its files, which names its directory in the
    /// package store.
    pub checksum: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Raw {
    version: i64,
    #[serde(default)]
    package: Vec<Locked>,
    #[serde(default)]
    plugin: Vec<LockedPlugin>,
    #[serde(default, rename = "vm-plugin")]
    vm_plugin: Vec<LockedPlugin>,
    #[serde(default)]
    backend: Vec<LockedBackend>,
    #[serde(default)]
    template: Vec<LockedTemplate>,
}

impl Locked {
    /// Whether this pins `source`.
    pub fn pins(&self, source: &Source) -> bool {
        let key = source.key();
        self.source == key
            || self
                .source
                .strip_prefix(key.as_str())
                .is_some_and(|rest| rest.starts_with('#'))
    }

    /// The directory of its files in the package store `store`.
    pub fn dir(&self, store: &Path) -> PathBuf {
        let hash = self
            .checksum
            .strip_prefix("sha256:")
            .unwrap_or(&self.checksum);
        store.join(hash)
    }
}

impl Lock {
    /// The package pinning the dependency `name` from `source`.
    pub fn find(&self, name: &str, source: &Source) -> Option<&Locked> {
        self.packages
            .iter()
            .find(|p| p.name == name && p.pins(source))
    }

    pub fn parse(text: &str, file: FileId) -> Result<Lock, Diagnostic> {
        let error = |message: String| {
            Diagnostic::error(
                codes::P034,
                format!("invalid `{LOCK_FILE}`: {message}; `flick install` writes it again"),
                Span::new(file, 0, 0),
            )
        };
        let raw: Raw = toml::from_str(text).map_err(|e| error(e.message().trim().to_owned()))?;
        if raw.version != LOCK_VERSION {
            return Err(error(format!(
                "version {} is not {LOCK_VERSION}",
                raw.version
            )));
        }
        Ok(Lock {
            packages: raw.package,
            plugins: raw.plugin,
            vm_plugins: raw.vm_plugin,
            backends: raw.backend,
            templates: raw.template,
        })
    }

    /// The file's text: the packages by name, so that it changes only where
    /// they do.
    pub fn render(&self) -> String {
        let mut packages: Vec<&Locked> = self.packages.iter().collect();
        packages.sort_by(|a, b| (&a.name, &a.source).cmp(&(&b.name, &b.source)));
        let mut out = format!(
            "# Written by `flick install`; do not edit it by hand.\nversion = {LOCK_VERSION}\n"
        );
        for p in packages {
            let _ = write!(
                out,
                "\n[[package]]\nname = {}\nversion = {}\nsource = {}\nchecksum = {}\n",
                quote(&p.name),
                quote(&p.version),
                quote(&p.source),
                quote(&p.checksum)
            );
        }
        for (table, plugins) in [("plugin", &self.plugins), ("vm-plugin", &self.vm_plugins)] {
            let mut plugins: Vec<&LockedPlugin> = plugins.iter().collect();
            plugins.sort_by(|a, b| a.name.cmp(&b.name));
            for p in plugins {
                let _ = write!(
                    out,
                    "\n[[{table}]]\nname = {}\ncomponent = {}\nchecksum = {}\n",
                    quote(&p.name),
                    quote(&p.component),
                    quote(&p.checksum)
                );
            }
        }
        let mut backends: Vec<&LockedBackend> = self.backends.iter().collect();
        backends.sort_by(|a, b| a.id.cmp(&b.id));
        for b in backends {
            let _ = write!(
                out,
                "\n[[backend]]\nid = {}\nversion = {}\nsha256 = {}\nurl = {}\n",
                quote(&b.id),
                quote(&b.version),
                quote(&b.sha256),
                quote(&b.url)
            );
        }
        let mut templates: Vec<&LockedTemplate> = self.templates.iter().collect();
        templates.sort_by(|a, b| {
            (&a.template, &a.package, &a.source).cmp(&(&b.template, &b.package, &b.source))
        });
        for t in templates {
            let _ = write!(
                out,
                "\n[[template]]\ntemplate = {}\npackage = {}\nversion = {}\nsource = {}\nchecksum = {}\ncomponent = {}\n",
                quote(&t.template),
                quote(&t.package),
                quote(&t.version),
                quote(&t.source),
                quote(&t.checksum),
                quote(&t.component)
            );
            if let Some(archive) = &t.archive {
                let _ = writeln!(out, "archive = {}", quote(archive));
            }
        }
        out
    }
}

/// `text` as a TOML basic string.
fn quote(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if c.is_control() => {
                let _ = write!(out, "\\u{:04X}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::{Lock, Locked, LockedBackend, LockedPlugin, LockedTemplate};
    use crate::project::config::Source;
    use crate::source::SourceMap;

    #[test]
    fn a_lock_reads_back_what_it_writes() {
        let lock = Lock {
            packages: vec![Locked {
                name: "std".into(),
                version: "0.1.0".into(),
                source: "git+https://x/y?tag=std-v0.1.0&subdir=packages/std#abc123".into(),
                checksum: format!("sha256:{}", "0f".repeat(32)),
            }],
            plugins: vec![LockedPlugin {
                name: "mysql".into(),
                component: "../plugins/mysql/mysql.wasm".into(),
                checksum: format!("sha256:{}", "1e".repeat(32)),
            }],
            vm_plugins: vec![LockedPlugin {
                name: "mysql".into(),
                component: "../plugins/mysql/vm/component.wasm".into(),
                checksum: format!("sha256:{}", "2f".repeat(32)),
            }],
            backends: vec![LockedBackend {
                id: "flick/js".into(),
                version: "0.1.0".into(),
                sha256: "2d".repeat(32),
                url: "https://x/y/component.wasm".into(),
            }],
            templates: vec![
                LockedTemplate {
                    template: "starter".into(),
                    package: "acme/starter".into(),
                    version: "1.0.0".into(),
                    source: "url+https://x/y/starter.tgz".into(),
                    checksum: format!("sha256:{}", "3c".repeat(32)),
                    component: format!("sha256:{}", "4b".repeat(32)),
                    archive: Some(format!("sha256:{}", "5a".repeat(32))),
                },
                LockedTemplate {
                    template: "local".into(),
                    package: "local-tpl".into(),
                    version: "0.1.0".into(),
                    source: "path+../tpl".into(),
                    checksum: format!("sha256:{}", "69".repeat(32)),
                    component: format!("sha256:{}", "69".repeat(32)),
                    archive: None,
                },
            ],
        };
        let text = lock.render();
        let mut map = SourceMap::default();
        let file = map.add("flick.lock", &text);
        let mut expected = lock.clone();
        expected.templates.sort_by(|a, b| {
            (&a.template, &a.package, &a.source).cmp(&(&b.template, &b.package, &b.source))
        });
        assert_eq!(Lock::parse(&text, file), Ok(expected));
        let source = Source::Git {
            url: "https://x/y".into(),
            tag: "std-v0.1.0".into(),
            subdir: Some("packages/std".into()),
        };
        assert!(lock.find("std", &source).is_some());
        let other = Source::Git {
            url: "https://x/y".into(),
            tag: "std-v0.2.0".into(),
            subdir: Some("packages/std".into()),
        };
        assert!(lock.find("std", &other).is_none());
    }

    #[test]
    fn a_lock_from_before_vm_plugins_reads_and_renders_as_it_was() {
        let text = "# Written by `flick install`; do not edit it by hand.\nversion = 1\n\n\
                    [[plugin]]\nname = \"p\"\ncomponent = \"p.wasm\"\nchecksum = \"sha256:00\"\n";
        let file = SourceMap::default().add("flick.lock", text);
        let lock = Lock::parse(text, file).expect("an older lock");
        assert!(lock.vm_plugins.is_empty());
        assert_eq!(lock.render(), text);
    }
}
