//! The plugins that watch calls: each package that declares `watch` in its
//! manifest, and std's, which the compiler links in. Every module checked
//! is read for the places that call one of their names, blocks or no
//! blocks.

use std::collections::BTreeMap;
use std::sync::Arc;

use super::{Loader, Plugins};
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::plugin::{Expander, first_party};
use crate::source::Span;
use crate::types;
/// A plugin that watches names: its package, the plugin, and the names its
/// package declares in `watch`.
pub(in crate::project::load) struct Watching {
    pub package: String,
    pub plugin: Arc<dyn Expander>,
    pub watched: types::Watched,
}

/// A plugin that projects post-check `TargetFacts` for checked modules: its
/// package, the plugin, and the projection schema names it declared in
/// `PluginMetadata::projections`.
pub(in crate::project::load) struct Projecting {
    pub package: String,
    pub plugin: Arc<dyn Expander>,
    pub schemas: Vec<String>,
}

/// The plugins watching names of the modules loaded.
#[derive(Default)]
pub(in crate::project::load) struct Watchers {
    pub plugins: Vec<Watching>,
    /// Every name any of them watches, which the checker collects the
    /// places of.
    pub watched: types::Watched,
}

impl Watchers {
    pub(super) fn new(plugins: Vec<Watching>) -> Watchers {
        let mut watched = types::Watched::default();
        for w in &plugins {
            watched.extend(&w.watched);
        }
        Watchers { plugins, watched }
    }
}

impl Loader<'_> {
    /// The plugins that watch names of every module: std's, which the
    /// compiler links in, those of packages whose manifest says `watch`, and
    /// external plugins that declare `watch` in their `metadata()`. A module
    /// without blocks gets them too.
    pub(super) fn watching(
        &self,
        plugins: &mut Plugins,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Vec<Watching> {
        let seen = self.seen_by_any();
        let mut out: Vec<_> = (linked(plugins, Some(&seen), self.sql_dialect(), diagnostics))
            .into_iter()
            .collect();
        let mut merged: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for (package, names) in self.watchers() {
            merged.entry(package).or_default().extend(names);
        }
        for (package, meta) in &self.plugin_metadata {
            if !meta.watch.is_empty() {
                let entry = merged.entry(package.clone()).or_default();
                for name in &meta.watch {
                    if !entry.contains(name) {
                        entry.push(name.clone());
                    }
                }
            }
        }
        for (package, names) in merged {
            let watched = types::Watched::new(names.iter().map(String::as_str));
            match self.load_plugin(plugins, &package) {
                Ok(plugin) => out.push(Watching {
                    package,
                    plugin,
                    watched,
                }),
                // the names it watches go unchecked, which is no less than a
                // block of it would say
                Err(why) => {
                    let message =
                        format!("the plugin of package `{package}` cannot be loaded: {why}");
                    let mut d = Diagnostic::new(codes::P036, Severity::Error, message);
                    if let Some(at) = self.dependency_span(&package) {
                        d = d.with_span(at);
                    }
                    diagnostics.push(d);
                }
            }
        }
        out
    }

    /// The plugins that declare target-facing projection schemas in their
    /// `metadata().projections`: `std` (if any active first-party part declares
    /// one) and external plugins in deterministic package order.
    pub(super) fn projecting(
        &self,
        plugins: &mut Plugins,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Vec<Projecting> {
        let seen = self.seen_by_any();
        let mut out = Vec::new();
        let std_schemas = first_party::projections(Some(&seen));
        if !std_schemas.is_empty() {
            let std = first_party::PACKAGE;
            let linked = plugins.entry(std.to_owned()).or_insert_with(|| {
                first_party::plugin_for(std, self.sql_dialect())
                    .ok_or_else(|| format!("`{std}` has no linked plugin"))
            });
            match linked {
                Ok(plugin) => out.push(Projecting {
                    package: std.to_owned(),
                    plugin: Arc::clone(plugin),
                    schemas: std_schemas,
                }),
                Err(why) => diagnostics.push(Diagnostic::new(
                    codes::P036,
                    Severity::Error,
                    format!("the plugin of package `{std}` cannot be loaded: {why}"),
                )),
            }
        }
        let mut external: Vec<(&str, &Vec<String>)> = self
            .plugin_metadata
            .iter()
            .filter(|(_, meta)| !meta.projections.is_empty())
            .map(|(pkg, meta)| (pkg.as_str(), &meta.projections))
            .collect();
        external.sort_by_key(|(pkg, _)| *pkg);
        for (package, schemas) in external {
            match self.load_plugin(plugins, package) {
                Ok(plugin) => out.push(Projecting {
                    package: package.to_owned(),
                    plugin,
                    schemas: schemas.clone(),
                }),
                Err(why) => {
                    let message =
                        format!("the plugin of package `{package}` cannot be loaded: {why}");
                    let mut d = Diagnostic::new(codes::P036, Severity::Error, message);
                    if let Some(at) = self.dependency_span(package) {
                        d = d.with_span(at);
                    }
                    diagnostics.push(d);
                }
            }
        }
        out
    }

    /// The names each package of the project watches, with the package.
    #[cfg_attr(not(feature = "native-project"), allow(clippy::unused_self))]
    fn watchers(&self) -> Vec<(String, Vec<String>)> {
        #[cfg(feature = "native-project")]
        return (self.packages.watchers())
            .map(|(name, names)| (name.to_owned(), names.to_vec()))
            .collect();
        #[cfg(not(feature = "native-project"))]
        Vec::new()
    }

    /// The official packages any loaded module sees, all of them with
    /// `None`: those whose parts of the linked plugin watch names.
    // shortcut: one set for the whole run, so a module that sees fewer
    // packages than another is watched for theirs too; give each module its
    // own once a project mixes them
    fn seen_by_any(&self) -> Vec<&'static str> {
        let mut all = Vec::new();
        for m in &self.modules {
            all.extend(self.packages_of(&m.root));
        }
        all.sort_unstable();
        all.dedup();
        all
    }

    /// Where the manifest declares the dependency `package`.
    pub(super) fn dependency_span(&self, package: &str) -> Option<Span> {
        let dependencies = &self.project?.config.dependencies;
        (dependencies.iter().find(|d| d.name == package)).map(|d| d.span)
    }
}

/// std watches calls even when no block imports its plugin: the names of
/// the parts whose packages the modules `seen`.
fn linked(
    plugins: &mut Plugins,
    seen: Option<&[&str]>,
    sql_dialect: &str,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<Watching> {
    let std = first_party::PACKAGE;
    let linked = plugins.entry(std.to_owned()).or_insert_with(|| {
        first_party::plugin_for(std, sql_dialect)
            .ok_or_else(|| format!("`{std}` has no linked plugin"))
    });
    match linked {
        Ok(plugin) => Some(Watching {
            package: std.to_owned(),
            plugin: Arc::clone(plugin),
            watched: first_party::watched(seen),
        }),
        Err(why) => {
            diagnostics.push(Diagnostic::new(
                codes::P036,
                Severity::Error,
                format!("the plugin of package `{std}` cannot be loaded: {why}"),
            ));
            None
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Plugins, linked};
    use crate::diagnostics::codes;
    use crate::plugin::first_party;

    #[test]
    fn a_failed_linked_watcher_is_reported() {
        let mut plugins =
            Plugins::from([(first_party::PACKAGE.to_owned(), Err("unavailable".into()))]);
        let mut diagnostics = Vec::new();
        assert!(linked(&mut plugins, None, "", &mut diagnostics).is_none());
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(diagnostics[0].code, codes::P036);
        assert!(
            diagnostics[0]
                .message
                .contains("package `std` cannot be loaded: unavailable")
        );
    }

    #[test]
    fn the_linked_watcher_needs_no_manifest() {
        let mut diagnostics = Vec::new();
        let watcher = linked(&mut Plugins::new(), None, "", &mut diagnostics).expect("linked std");
        assert!(watcher.watched.holds("Ui.Event", "queue"));
        assert!(diagnostics.is_empty());
    }

    /// The linked plugin watches the names of a package's part only where a
    /// module sees the package: without `ui`, a module's own `Ui.view` is
    /// ordinary code; `*.parse` of `std`'s refined types stays watched.
    #[test]
    fn the_linked_watcher_watches_the_names_of_the_packages_seen() {
        let mut diagnostics = Vec::new();
        let watcher = linked(
            &mut Plugins::new(),
            Some(&["std"][..]),
            "",
            &mut diagnostics,
        )
        .expect("linked std");
        assert!(!watcher.watched.holds("Ui.Event", "queue"));
        assert!(!watcher.watched.tag("cell"));
        assert!(watcher.watched.holds("Email", "parse"));
        let all = linked(
            &mut Plugins::new(),
            Some(&["std", "ui"][..]),
            "",
            &mut diagnostics,
        );
        assert!(all.expect("linked std").watched.holds("Ui.Event", "queue"));
        assert!(diagnostics.is_empty());
    }
}
