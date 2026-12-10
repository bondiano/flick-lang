//! The plugins the loaded modules import and the blocks they expand. Each
//! plugin learns from all its blocks of a group, the project's sources, its
//! tests or a package, then gives the code of each block; the module is
//! checked with that code in place of its blocks.

use std::collections::{BTreeMap, HashMap};
use std::mem;
use std::path::Path;
use std::sync::Arc;

use flick_plugin::Block;

mod cache;
mod derive;
mod enums;
mod groups;
mod metadata;
mod published;
mod results;
mod sink;
mod watching;

#[cfg(feature = "native-project")]
pub(crate) use cache::PluginCache;
use published::Publications;
use results::Results;
use sink::Sink;
pub(super) use watching::{Watchers, Watching};

use super::{Loaded, Loader, Root};
use crate::diagnostics::{Diagnostic, codes};
use crate::plugin::derive::{Declared, declared};
use crate::plugin::expansion::Expanded;
use crate::plugin::reach::{Gate, Reach, Used};
use crate::plugin::render::{Rendered, render};
use crate::plugin::source::BlockSource;
use crate::plugin::written::user_type;
use crate::plugin::{EditorBlock, Expander, Failure, ROUNDS, blocks_under, first_party, placed};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::types;

/// The plugin of each package a module imports, or why it does not load.
type Plugins = HashMap<String, Result<Arc<dyn Expander>, String>>;

/// The heads of a module by the package of each, and the linked ones that
/// do not apply, by the official package it does not see, if any.
pub(super) struct Heads {
    heads: HashMap<String, String>,
    undeclared: HashMap<String, Option<&'static str>>,
}

/// Collected block state and reach inputs per `(group, package)`.
pub(super) type GroupStates = HashMap<(String, String), (Vec<u8>, Vec<Used>)>;

/// A group collected: its plugin's package, its members, their blocks,
/// its state, its gate and what `collect` reached.
type Collected = (
    String,
    Vec<usize>,
    Vec<Block>,
    Vec<u8>,
    Option<Arc<Gate>>,
    Vec<Used>,
);

/// A block of a loaded module and the package of its plugin.
pub(super) struct Found {
    module: usize,
    node: Node,
    source: BlockSource,
    package: String,
    plugin_id: String,
    /// A type declaration whose derived code goes after it.
    keep: bool,
    /// What the whole block stands for in the module: the block, or the
    /// class a `deriving` names.
    whole: Span,
    /// The types its code declares that name classes to derive.
    declared: Vec<Declared>,
}

impl Loader<'_> {
    /// Expands the plugin blocks of every loaded module, in rounds: the
    /// blocks of the modules first, then those inside the user's code of
    /// the blocks the round before expanded, at most [`ROUNDS`] deep.
    #[allow(clippy::too_many_lines)]
    pub(super) fn expand_plugins(&mut self) {
        let mut plugins: Plugins = self
            .preloaded_plugins
            .iter()
            .map(|(k, v)| (k.clone(), Ok(Arc::clone(v))))
            .collect();
        let mut diagnostics = Vec::new();
        let mut round = Vec::new();
        let mut editing = Vec::new();
        let mut heads = Vec::new();
        self.load_files(&mut plugins, &mut diagnostics);
        for (i, m) in self.modules.iter().enumerate() {
            heads.push(self.heads(m, &mut plugins, &mut diagnostics));
            let mut blocks = Vec::new();
            blocks_under(&m.parse.tree, &mut blocks);
            if blocks.is_empty() {
                continue;
            }
            let new = self.block_sources(m);
            let mut sink = Sink {
                plugins: &plugins,
                heads: &heads[i],
                found: &mut round,
                editing: &mut editing,
            };
            for node in blocks {
                sink.take(self, i, node, new(node), &mut diagnostics);
            }
        }
        let mut results = Results::new(self.host, self.cache.as_deref_mut());
        let mut expanded = Vec::new();
        let mut publications = Publications::new();
        let mut group_states = GroupStates::new();
        // the blocks of the modules, then those nested in 1 to ROUNDS blocks
        for _ in 0..=ROUNDS {
            if round.is_empty() {
                break;
            }
            let rendered = self.expand_found(
                &plugins,
                &mut results,
                &mut publications,
                &mut group_states,
                &mut round,
                &mut diagnostics,
                &mut editing,
            );
            let mut next = Vec::new();
            for (f, rendered) in round.iter().zip(&rendered) {
                let Some(rendered) = rendered else {
                    continue;
                };
                // the user's code of the block, where blocks of its own are
                let blocks = cache::nested_blocks_for(
                    self.cache.as_deref_mut(),
                    &self.modules[f.module],
                    &f.source,
                    &rendered.holes,
                );
                let mut sink = Sink {
                    plugins: &plugins,
                    heads: &heads[f.module],
                    found: &mut next,
                    editing: &mut editing,
                };
                for node in &blocks {
                    sink.take(
                        self,
                        f.module,
                        node,
                        f.source.nested(node),
                        &mut diagnostics,
                    );
                }
            }
            expanded.extend(mem::take(&mut round).into_iter().zip(rendered));
            round = next;
        }
        let derived = self.derive_blocks(
            &expanded,
            &group_states,
            &mut plugins,
            &mut results,
            &mut diagnostics,
        );
        expanded.extend(derived);
        diagnostics.extend(round.iter().map(|f| {
            failure(
                f,
                &f.package,
                &format!("is nested in more than {ROUNDS} blocks"),
            )
        }));
        results.finish(self.cache.as_deref_mut());
        for (i, block) in editing {
            self.modules[i].editing.push(block);
        }
        self.watchers = Watchers::new(self.watching(&mut plugins, &mut diagnostics));
        self.place_expanded(expanded, &mut diagnostics);
        self.diagnostics.extend(diagnostics);
    }

    /// The source of each block of `m`: its text, its module and what that
    /// module imports and sees.
    fn block_sources<'m>(&self, m: &'m Loaded) -> impl Fn(&Node) -> Option<BlockSource> + 'm {
        let shared: Arc<str> = Arc::from(self.sources.get(m.file).text.as_str());
        let imported = m.syntax.heads();
        let catalog = Arc::clone(&self.head_catalog);
        let enums = Arc::new(self.enums_seen(m));
        move |node: &Node| {
            let source = BlockSource::new(Arc::clone(&shared), m.file, node, Arc::clone(&imported));
            source.map(|s| {
                s.in_module(&m.name, &m.parse.tree)
                    .with_catalog(Arc::clone(&catalog))
                    .with_enums(Arc::clone(&enums))
            })
        }
    }

    /// The expansion of each module with blocks `expanded` gave code for.
    fn place_expanded(
        &mut self,
        expanded: Vec<(Found, Option<Rendered>)>,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let mut by_module: BTreeMap<usize, Vec<Expanded>> = BTreeMap::new();
        for (f, rendered) in expanded {
            if let Some(rendered) = rendered {
                by_module.entry(f.module).or_default().push(Expanded {
                    node: f.node,
                    rendered,
                    source: f.source,
                    plugin: f.package,
                    plugin_id: f.plugin_id,
                    keep: f.keep,
                    whole: (f.whole.start, f.whole.end),
                });
            }
        }
        for (i, mut blocks) in by_module {
            blocks.sort_by_key(|b| b.node.range());
            let (expansion, failed) = {
                let m = &self.modules[i];
                let text = &self.sources.get(m.file).text;
                cache::build_module_expansion(self.cache.as_deref_mut(), m, text, blocks)
            };
            diagnostics.extend(failed);
            self.modules[i].expansion = expansion;
        }
    }

    /// The heads of `m`, each with the package of its plugin: those of the
    /// plugins linked into the compiler, which need no import, and those its
    /// imports expose, loading each plugin once; why one does not load goes
    /// to `diagnostics`. A linked head applies where the module sees its
    /// package.
    fn heads(&self, m: &Loaded, plugins: &mut Plugins, diagnostics: &mut Vec<Diagnostic>) -> Heads {
        let std = first_party::PACKAGE;
        let seen = self.packages_of(&m.root);
        let mut heads = HashMap::new();
        let mut undeclared = HashMap::new();
        for rule in first_party::head_catalog()
            .rules()
            .iter()
            .filter(|r| r.implicit)
        {
            match first_party::applies(seen.as_deref(), &rule.module) {
                Ok(()) => {
                    heads.insert(rule.head.clone(), std.to_owned());
                }
                Err(owner) => {
                    undeclared.insert(rule.head.clone(), owner);
                }
            }
        }
        plugins.entry(std.to_owned()).or_insert_with(|| {
            first_party::plugin(std).ok_or_else(|| format!("`{std}` has no linked plugin"))
        });
        for import in m.syntax.imports.iter().filter(|i| !i.plugins.is_empty()) {
            let module = &import.module;
            let refuse = |why: String| {
                (import.plugins.iter())
                    .map(move |item| Diagnostic::error(codes::P035, why.clone(), item.span))
            };
            // a module of a package may come from the package cache
            let saved = self.precompiled.package_of(module);
            let root = self.by_name.get(module).map(|&j| &self.modules[j].root);
            let implicit = types::implicit_package_of(module);
            let package = match (root, saved) {
                (Some(Root::Package(name)), _) => name.clone(),
                (None, Some(name)) => name.to_owned(),
                (None, None) if implicit.is_some() => implicit.unwrap_or_default().to_owned(),
                (Some(_), _) => {
                    diagnostics.extend(refuse(format!(
                        "`{module}` is a module of this project: only a package provides a plugin"
                    )));
                    continue;
                }
                (None, None) if self.builtins().iter().any(|b| b.module == *module) => {
                    diagnostics.extend(refuse(format!(
                        "`{module}` is a built-in module, which provides no plugin"
                    )));
                    continue;
                }
                // the module is reported as unknown
                (None, None) => continue,
            };
            let package = first_party::plugin_owner(&package).to_owned();
            let plugin = self.load_plugin(plugins, &package);
            // its blocks still find it, to say they have no code, unless an
            // import of a plugin that loads gives the head
            let loaded = plugin.is_ok();
            if let Err(why) = plugin {
                diagnostics.extend(refuse(format!(
                    "the plugin of package `{package}` cannot be loaded: {why}"
                )));
            }
            for item in &import.plugins {
                if item.name == "result" {
                    diagnostics.push(Diagnostic::error(
                        codes::P044,
                        "`result` is a built-in block head (`result { … }`), so no plugin can give it",
                        item.span,
                    ));
                    continue;
                }
                if package != std && first_party::head_catalog().is_implicit(&item.name) {
                    diagnostics.push(Diagnostic::error(
                        codes::P044,
                        format!(
                            "`{}` is a head of `{std}`'s plugin, which every module has, so \
                             the plugin of `{package}` cannot give it",
                            item.name
                        ),
                        item.span,
                    ));
                    continue;
                }
                if loaded || !heads.contains_key(&item.name) {
                    heads.insert(item.name.clone(), package.clone());
                }
            }
        }
        Heads { heads, undeclared }
    }

    /// The code each block of `found` stands for, from its plugin: each
    /// plugin collects from its blocks of a group, in the order of their
    /// modules' names and places, and publishes what it learned; then it
    /// expands each block. A call whose result this or an earlier run
    /// already has is not made again.
    #[allow(clippy::too_many_arguments)]
    fn expand_found(
        &self,
        plugins: &Plugins,
        results: &mut Results,
        publications: &mut Publications,
        group_states: &mut GroupStates,
        found: &mut [Found],
        diagnostics: &mut Vec<Diagnostic>,
        editing: &mut Vec<(usize, EditorBlock)>,
    ) -> Vec<Option<Rendered>> {
        let mut rendered: Vec<Option<Rendered>> = found.iter().map(|_| None).collect();
        let states = self.collect_groups(plugins, results, publications, found, diagnostics);
        for (package, members, blocks, state, gate, collect_used) in states {
            let Some(Ok(plugin)) = plugins.get(&package) else {
                continue;
            };
            if let Some(&first_j) = members.first() {
                let grp = group(&self.modules[found[first_j].module].root);
                group_states
                    .entry((grp, package.clone()))
                    .or_insert_with(|| (state.clone(), collect_used.clone()));
            }
            let theirs = publications.get(&package);
            let mut seen = HashMap::new();
            for &j in &members {
                let f = &mut found[j];
                if let Some(theirs) = theirs {
                    let module = &self.modules[f.module];
                    let view = seen
                        .entry(f.module)
                        .or_insert_with(|| Arc::new(published::seen(module, theirs)));
                    f.source.see_published(Arc::clone(view));
                }
                let editor = EditorBlock::new(&f.source, &state, plugin);
                editing.push((f.module, editor));
            }
            for (&j, block) in members.iter().zip(&blocks) {
                let f = &mut found[j];
                plugin.id().clone_into(&mut f.plugin_id);
                f.source.reach = Reach::new(gate.clone());
                let expanded = results.expand(plugin.as_ref(), block, &state, &mut f.source);
                f.source.reach.used.extend(collect_used.iter().cloned());
                // what the host refused, whatever the plugin made of it
                for (code, message) in f.source.reach.problems.drain(..) {
                    diagnostics.push(Diagnostic::error(code, message, f.whole));
                }
                match expanded {
                    Ok(arena) => {
                        f.declared = declared(&arena, block, &|span| user_type(&f.source, span));
                        let len = u32::try_from(block.text.len()).expect("source fits in u32");
                        let aliases = self.modules[f.module].syntax.aliases();
                        match render(&arena, len, block.place, &aliases) {
                            Ok(code) => rendered[j] = Some(code),
                            Err(why) => diagnostics.push(failure(
                                f,
                                &package,
                                &format!("gave code that is not valid: {why}"),
                            )),
                        }
                    }
                    Err(Failure::Refused(refused)) => {
                        if refused.is_empty() && f.source.diagnostics.is_empty() {
                            diagnostics.push(failure(f, &package, "gave no code for this block"));
                        }
                        // the errors the compiler found in its holes say why
                        let parsed = f.source.diagnostics.is_empty();
                        diagnostics.extend(
                            (refused.iter())
                                .filter(|d| parsed || d.code.is_some())
                                .map(|d| refusal(f, &package, d)),
                        );
                    }
                    Err(Failure::Broken(why)) => {
                        diagnostics.push(failure(f, &package, &format!("failed: {why}")));
                    }
                }
                diagnostics.append(&mut f.source.diagnostics);
            }
        }
        rendered
    }
}

/// The group a module's blocks are collected with.
fn group(root: &Root) -> String {
    match root {
        Root::Source => "source".into(),
        Root::Test => "test".into(),
        Root::Proof => "proof".into(),
        Root::Package(name) => format!("package {name}"),
        Root::Other(_) => "other".into(),
    }
}

/// `P036` on the block of `found`: its plugin `package` `what`.
fn failure(found: &Found, package: &str, what: &str) -> Diagnostic {
    Diagnostic::error(
        codes::P036,
        format!("plugin `{package}` {what}"),
        found.whole,
    )
}

/// What the plugin `package` found wrong at a span of the block of `found`,
/// the whole of its frame meaning the whole block: under the plugin's own
/// code, or `P036` without one.
fn refusal(found: &Found, package: &str, d: &flick_plugin::Diagnostic) -> Diagnostic {
    let source = &found.source;
    let frame = Span::new(source.file(), source.start(), source.end());
    // a declaration of another module has no place here but the block
    placed(d, package, frame, found.whole, source.foreign())
}

impl Loader<'_> {
    /// The component of the plugin of the dependency `package`.
    #[cfg_attr(not(feature = "native-project"), allow(clippy::unused_self))]
    pub(super) fn component(&self, package: &str) -> Option<&Path> {
        #[cfg(feature = "native-project")]
        return self.packages.plugin(package);
        #[cfg(not(feature = "native-project"))]
        {
            let _ = package;
            None
        }
    }
}

impl Loader<'_> {
    /// `P042` at `at` when the manifest disables `what`, a head or a class, of
    /// the plugin of `package`.
    #[cfg_attr(not(feature = "native-project"), allow(clippy::unused_self))]
    pub(super) fn disabled(&self, package: &str, what: &str, at: Span) -> Option<Diagnostic> {
        #[cfg(not(feature = "native-project"))]
        {
            let _ = (package, what, at);
            None
        }
        #[cfg(feature = "native-project")]
        {
            let grants = self.project?.config.plugins.get(package)?;
            if !grants.disable.iter().any(|d| d == what) {
                return None;
            }
            let message = format!("the manifest disables `{what}` of the plugin of `{package}`");
            let d = Diagnostic::error(codes::P042, message, at);
            Some(match grants.span {
                Some(span) => d.with_related(span, "disabled here"),
                None => d,
            })
        }
    }
}
