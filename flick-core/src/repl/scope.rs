//! Session name/module/plugin scope tracking and phrase declaration detection.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use crate::iface::{Export, Namespace};
use crate::resolve::{Import, ItemKind};
use crate::source::FileId;
use crate::syntax::Parse;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::lex;

/// An `exposing` list names values one way and types, constructors and
/// classes another; a name of each kind is shadowed on its own.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Space {
    Value,
    Con,
    /// A module a phrase declares; only phrases' own names use it.
    Module,
}

impl Space {
    pub(super) fn of(namespace: Namespace) -> Self {
        match namespace {
            Namespace::Value => Space::Value,
            // shortcut: a type and a constructor of one name are shadowed
            // together, as `exposing (T)` names both; separate them if a
            // session ever needs the older one of the two unqualified
            Namespace::Type | Namespace::Constructor => Space::Con,
        }
    }
}

pub(super) type Name = (Space, String);

/// Where each name of the session comes from: the newest phrase that
/// defined it, or the module a phrase imported it from.
#[derive(Debug, Clone, Default)]
pub(super) struct Scope {
    /// The phrase that brought each name in and the module it is imported from.
    pub(super) names: BTreeMap<Name, (usize, String)>,
    /// Each module a phrase imported, with the newest alias given to it.
    pub(super) modules: BTreeMap<String, Option<String>>,
    /// Plugin block heads exposed from imported modules (`import M exposing (plugin h)`).
    pub(super) plugins: BTreeMap<String, BTreeSet<String>>,
}

impl Scope {
    /// The imports of a new phrase: each earlier phrase, exposing the names
    /// it still owns that the phrase does not define itself, then each
    /// module an earlier phrase imported, unless the phrase imports it again.
    /// Every name is exposed from one module only, so none is ambiguous.
    pub(super) fn imports(
        &self,
        phrases: &[String],
        own: &BTreeSet<Name>,
        again: &[Import],
        path: &dyn Fn(&str) -> String,
    ) -> String {
        let mut live: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for (name, (_, module)) in &self.names {
            if !own.contains(name) && !name.1.contains('$') {
                live.entry(module).or_default().push(&name.1);
            }
        }
        let mut out = String::new();
        // a phrase without live names is still imported, for its instances
        for module in phrases {
            line(&mut out, module, None, live.get(module.as_str()), None);
        }
        for (module, alias) in &self.modules {
            let redefined = (alias.clone()).is_some_and(|a| own.contains(&(Space::Module, a)));
            if !again.iter().any(|i| i.module == *module) && !redefined {
                let names = live.get(module.as_str());
                let plugins = self.plugins.get(module.as_str());
                line(&mut out, &path(module), alias.as_deref(), names, plugins);
            }
        }
        out
    }
}

fn line(
    out: &mut String,
    module: &str,
    alias: Option<&str>,
    names: Option<&Vec<&str>>,
    plugins: Option<&BTreeSet<String>>,
) {
    let _ = write!(out, "import {module}");
    if let Some(alias) = alias {
        let _ = write!(out, " as {alias}");
    }
    let has_names = names.is_some_and(|n| !n.is_empty());
    let has_plugins = plugins.is_some_and(|p| !p.is_empty());
    if has_names || has_plugins {
        out.push_str(" exposing (");
        let mut first = true;
        if let Some(names) = names {
            for name in names {
                if !first {
                    out.push_str(", ");
                }
                first = false;
                out.push_str(name);
            }
        }
        if let Some(plugins) = plugins {
            for plugin in plugins {
                if !first {
                    out.push_str(", ");
                }
                first = false;
                out.push_str("plugin ");
                out.push_str(plugin);
            }
        }
        out.push(')');
    }
    out.push('\n');
}

/// The name of `export` in the session.
pub(super) fn name_of(export: &Export) -> Name {
    (
        Space::of(export.entity.namespace),
        export.entity.name.clone(),
    )
}

/// The names `import` brings in, each with its export when `exports`, the
/// interface of the imported module, has it.
pub(super) fn imported<'e>(
    import: &Import,
    exports: &'e [Export],
) -> Vec<(Name, Option<&'e Export>)> {
    let found = |name: &str, space: Space| {
        let export = (exports.iter())
            .find(|e| e.entity.name == name && Space::of(e.entity.namespace) == space);
        ((space, name.to_owned()), export)
    };
    let mut brought = Vec::new();
    for item in &import.exposing {
        let members: Vec<&Export> = match item.kind {
            ItemKind::Value => {
                brought.push(found(&item.name, Space::Value));
                continue;
            }
            ItemKind::Con => {
                brought.push(found(&item.name, Space::Con));
                continue;
            }
            ItemKind::ConAll => {
                brought.push(found(&item.name, Space::Con));
                (exports.iter())
                    .filter(|e| e.parent.as_deref() == Some(&item.name))
                    .collect()
            }
            ItemKind::All => exports.iter().collect(),
        };
        brought.extend(members.into_iter().map(|e| (name_of(e), Some(e))));
    }
    brought
}

/// Whether `input` starts as a declaration does, so that it is checked as
/// one even when it does not parse.
pub(super) fn starts_declaration(input: &str, file: FileId) -> bool {
    let (tokens, _) = lex(input, file);
    let mut first = None;
    let mut second = None;
    for tok in tokens {
        if tok.kind.is_trivia() {
            continue;
        }
        if first.is_none() {
            first = Some(tok);
        } else {
            second = Some(tok);
            break;
        }
    }
    super::validate::starts_declaration_head(input, first, second)
}

impl Scope {
    /// Whether `parsed` should be wrapped as a REPL expression (`it = ...`) rather
    /// than checked as top-level declarations.
    pub(super) fn is_expression_phrase(&self, parsed: &Parse, input: &str, file: FileId) -> bool {
        if starts_declaration(input, file) || self.starts_named_block(input, file) {
            return false;
        }
        !parsed.diagnostics.is_empty()
            || (parsed.tree.nodes().next().is_some()
                && parsed.tree.nodes().all(|n| n.kind == K::PluginDecl))
    }

    /// Whether `input` starts with the head of an imported plugin and a name,
    /// as `machine Upload { … }` does: a block with a name declares it.
    fn starts_named_block(&self, input: &str, file: FileId) -> bool {
        let (tokens, _) = lex(input, file);
        let mut tokens = tokens.iter().filter(|tok| !tok.kind.is_trivia());
        let (Some(head), Some(name)) = (tokens.next(), tokens.next()) else {
            return false;
        };
        let head = &input[head.start as usize..head.end as usize];
        name.kind == K::Con && self.plugins.values().any(|heads| heads.contains(head))
    }
}

#[cfg(test)]
mod tests {
    use super::{Scope, Space};
    use std::collections::BTreeSet;

    #[test]
    fn scope_imports_preserves_exposed_plugin_heads() {
        let mut scope = Scope::default();
        scope.modules.insert("Ui".to_owned(), None);
        scope
            .plugins
            .entry("Ui".to_owned())
            .or_default()
            .extend(["ui".to_owned(), "component".to_owned()]);
        let out = scope.imports(&[], &BTreeSet::new(), &[], &|m| m.to_owned());
        assert_eq!(out, "import Ui exposing (plugin component, plugin ui)\n");

        scope
            .names
            .insert((Space::Con, "Ui".to_owned()), (0, "Ui".to_owned()));
        let with_type = scope.imports(&[], &BTreeSet::new(), &[], &|m| m.to_owned());
        assert_eq!(
            with_type,
            "import Ui exposing (Ui, plugin component, plugin ui)\n"
        );
    }
}
