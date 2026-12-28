//! What makes a completion more than a name: its documentation, a snippet
//! of its arguments, and the import that a name from elsewhere needs.

use std::collections::{HashMap, HashSet};

use super::Ide;
use super::complete::{Completion, CompletionKind, completion, item};
use super::expect::Expected;
use super::tree;
use crate::iface::{Entity, Namespace};
use crate::project::Analyzed;
use crate::resolve::import_edit;
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{builtins, sees_module};

/// The sort group of names that need a qualifier or an import.
const ELSEWHERE: u8 = 4;

/// The `///` comments and parameter names of a module's declarations.
struct Known {
    docs: HashMap<String, String>,
    params: HashMap<String, Vec<String>>,
}

impl Ide<'_> {
    /// Fills the documentation and argument snippets of top-level names,
    /// reading each module's source once.
    pub(super) fn enrich(&self, items: &mut [Completion]) {
        let mut known: HashMap<String, Option<Known>> = HashMap::new();
        for c in items.iter_mut() {
            let Some(module) = c.module.clone() else {
                continue;
            };
            let Some(k) = known
                .entry(module)
                .or_insert_with_key(|m| {
                    let source = self.source(m)?;
                    Some(Known {
                        docs: source.docs(),
                        params: params(&source.tree, &source.text),
                    })
                })
                .as_ref()
            else {
                continue;
            };
            c.documentation = k.docs.get(&c.label).cloned();
            if c.kind == CompletionKind::Value
                && let Some(names) = k.params.get(&c.label)
            {
                let head = c.snippet.clone().unwrap_or_else(|| c.label.clone());
                let args: Vec<String> = names
                    .iter()
                    .enumerate()
                    .map(|(i, n)| format!("${{{}:{n}}}", i + 1))
                    .collect();
                c.snippet = Some(format!("{head} {}", args.join(" ")));
            }
        }
    }

    /// Submodule completions inside `import Prefix.{ … }` (outside `exposing` and `as`).
    pub(super) fn import_group_modules(
        &self,
        file: FileId,
        offset: u32,
    ) -> Option<Vec<Completion>> {
        let m = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&m.tree, offset);
        let group = path.iter().rev().find(|n| n.kind == K::ImportGroup)?;
        if path.iter().any(|n| n.kind == K::Exposing) {
            return None;
        }
        if let Some(import_item) = path.iter().rev().find(|n| n.kind == K::ImportItem)
            && import_item
                .child_tokens()
                .any(|t| t.kind == K::AsKw && t.end <= offset)
        {
            return Some(Vec::new());
        }
        let decl = path.iter().rev().find(|n| n.kind == K::ImportDecl)?;
        let prefix: String = decl
            .nodes()
            .find(|n| n.kind == K::ModulePath)?
            .text(text)
            .split_whitespace()
            .collect();
        let prefix_dot = format!("{prefix}.");
        let existing: HashSet<String> = group
            .nodes()
            .filter(|n| n.kind == K::ImportItem)
            .filter_map(|n| n.nodes().find(|p| p.kind == K::ModulePath))
            .filter(|p| !(p.range().0 <= offset && offset <= p.range().1))
            .map(|p| p.text(text).split_whitespace().collect())
            .collect();
        let mut seen = HashSet::new();
        let mut out = Vec::new();
        let candidates = self
            .analysis
            .modules
            .iter()
            .filter(|x| !x.inline && x.name != m.name)
            .map(|x| x.name.as_str())
            .chain(
                builtins()
                    .iter()
                    .filter(|i| sees(m, &i.module))
                    .map(|i| i.module.as_str()),
            );
        for module in candidates {
            let Some(suffix) = module.strip_prefix(&prefix_dot) else {
                continue;
            };
            if existing.contains(suffix) || !seen.insert(suffix.to_owned()) {
                continue;
            }
            if let Some(iface) = self.interface(module)
                && iface.private
                && self
                    .analysis
                    .by_id(module)
                    .is_none_or(|owner| owner.package != m.package)
            {
                continue;
            }
            out.push(item(
                suffix,
                CompletionKind::Module,
                Some(module.to_owned()),
            ));
        }
        out.sort_by(|a, b| a.label.cmp(&b.label));
        Some(out)
    }

    /// Complete a bare type by exposing it, a module by importing it, and
    /// values and constructors by qualifying them as `Module.name`.
    pub(super) fn auto_imports(
        &self,
        file: FileId,
        offset: u32,
        in_scope: &[Completion],
        expected: Option<&Expected>,
    ) -> Vec<Completion> {
        let Some(m) = self.module(file) else {
            return Vec::new();
        };
        let text = self.text(file);
        // the word around `offset`, which may be its start or its end
        let ident = |c: char| c.is_ascii_alphanumeric() || c == '_';
        let at = offset as usize;
        let start = text[..at].trim_end_matches(ident).len();
        let end = text[at..]
            .find(|c: char| !ident(c))
            .map_or(text.len(), |i| at + i);
        let word = &text[start..end];
        // a short prefix matches too much to be useful
        if word.len() < 2 || word.starts_with(|c: char| c.is_ascii_digit()) {
            return Vec::new();
        }
        let path = tree::path_to(&m.tree, offset);
        let node = path.last().expect("path includes the root");
        if node.kind == K::NameType {
            if node.has_token(K::Dot) {
                return Vec::new();
            }
            let local: HashSet<_> = in_scope
                .iter()
                .filter(|c| c.kind == CompletionKind::Type)
                .map(|c| c.label.as_str())
                .collect();
            return self
                .type_imports(m, &path, |name| {
                    name.starts_with(word) && !local.contains(name)
                })
                .into_iter()
                .map(|i| {
                    let mut c = completion(i.export);
                    let path = self.import_path(i.module);
                    c.detail = Some(format!("import {path} exposing ({})", c.label));
                    c.sort = ELSEWHERE;
                    c.edits.push(i.edit);
                    c
                })
                .collect();
        }
        let imported: HashSet<String> = m
            .tree
            .nodes()
            .filter(|n| n.kind == K::ImportDecl)
            .flat_map(|n| m.import_entries(n, text))
            .map(|e| e.module)
            .collect();
        let local: HashSet<&str> = in_scope.iter().map(|c| c.label.as_str()).collect();
        let mut seen: HashSet<Entity> = HashSet::new();
        let mut out = Vec::new();
        for (interface, needs_import) in self.importable_modules(m) {
            let module = &interface.module;
            if imported.contains(module) {
                continue;
            }
            if node.kind == K::NameExpr
                && !node.has_token(K::Dot)
                && needs_import
                && module.starts_with(word)
                && !local.contains(module.as_str())
            {
                let mut c = item(
                    module,
                    CompletionKind::Module,
                    Some(format!("import {}", self.import_path(module))),
                );
                c.sort = ELSEWHERE;
                c.edits
                    .push(import_edit(&m.tree, file, &self.import_path(module)));
                out.push(c);
            }
            for e in &interface.exports {
                let name = &e.entity.name;
                if !name.starts_with(word)
                    || name.contains('$')
                    || local.contains(name.as_str())
                    || e.entity.namespace == Namespace::Type
                    || !seen.insert(e.entity.clone())
                {
                    continue;
                }
                // the constructor itself, not the type it shares a name with
                let mut c = completion(e);
                let qualified = format!("{module}.{name}");
                c.detail = Some(
                    c.detail
                        .map_or(qualified.clone(), |t| format!("{qualified} : {t}")),
                );
                c.snippet = Some(qualified);
                c.sort =
                    ELSEWHERE + expected.map_or(0, |x| x.misfit(self, c.kind, e.scheme.as_ref()));
                if needs_import {
                    c.edits
                        .push(import_edit(&m.tree, file, &self.import_path(module)));
                }
                out.push(c);
            }
        }
        out
    }
}

/// Whether `m` sees the built-in module `module`: a core one always, one of
/// an official package when its manifest declares the package.
pub(super) fn sees(m: &Analyzed, module: &str) -> bool {
    sees_module(m.packages.as_deref(), module)
}

/// The parameter names of each top-level function `let`.
fn params(root: &Node, text: &str) -> HashMap<String, Vec<String>> {
    let mut out = HashMap::new();
    for decl in root.nodes().filter(|n| n.kind == K::LetDecl) {
        let Some(name) = decl
            .nodes()
            .find(|n| n.kind == K::VarPat)
            .and_then(|p| p.child_tokens().find(|t| t.kind == K::Ident))
        else {
            continue;
        };
        let names: Vec<String> = decl
            .nodes()
            .filter(|n| n.kind == K::Params)
            .flat_map(Node::nodes)
            .map(
                |p| match (p.kind, p.child_tokens().find(|t| t.kind == K::Ident)) {
                    (K::VarPat, Some(t)) => t.text(text).to_owned(),
                    (K::UnitPat, _) => "()".to_owned(),
                    _ => "_".to_owned(),
                },
            )
            .collect();
        if !names.is_empty() {
            out.insert(name.text(text).to_owned(), names);
        }
    }
    out
}
