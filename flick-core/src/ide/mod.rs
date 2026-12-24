//! Editor queries over one [`Analysis`]: what a position names, where it
//! is declared, its source type, its references, renames and completions.
//! Positions are UTF-8 byte offsets; the language server converts them.

mod actions;
mod complete;
mod complete_foreign;
mod complete_section;
mod debug_sites;
mod enrich;
mod expect;
mod fields;
mod highlights;
mod hints;
mod hover;
mod imports;
mod navigate;
mod paths;
mod placeholders;
mod plugins;
#[cfg(not(target_arch = "wasm32"))]
mod proof_complete;
mod proof_symbols;
mod proofs;
mod provenance;
mod rename;
mod scope;
mod sections;
mod symbols;
mod tokens;
mod tree;

pub use actions::Action;
pub use complete::{Completion, CompletionKind};
pub use highlights::{Highlight, HighlightKind};
pub use hints::Help;
pub use hover::HoverCancelled;
pub use placeholders::{Decision, Spot, Substituted, fresh_prefix, substitute};
pub use proofs::ProofView;
pub use symbols::Outline;
pub use tokens::TOKEN_TYPES;

use std::path::PathBuf;

use crate::iface::{Entity, Interface, Namespace};
use crate::locals;
use crate::project::{Analysis, Analyzed};
use crate::resolve::{declarations, import_entries};
use crate::source::{FileId, SourceMap};
use crate::syntax::cst::{Node, Token};
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{self, Dict, Ref};

/// Where a declaration is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Target {
    /// A file of the analysis.
    File(FileId),
    /// The source of a built-in module, which the compiler carries.
    Builtin(String),
    /// A file of an installed package: its `.fl` or its `.iface`.
    Path(PathBuf),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Location {
    pub target: Target,
    pub start: u32,
    pub end: u32,
}

/// What a name refers to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Symbol {
    Entity(Entity),
    #[cfg(not(target_arch = "wasm32"))]
    /// A proof declaration, or the law of a class.
    Proof {
        module: String,
        class: Option<String>,
        name: String,
    },
    /// A module qualifier or an import/module path.
    Module(String),
    /// An operation of the service `service` of `module`.
    Operation {
        module: String,
        service: String,
        name: String,
    },
    /// A method of the instance `instance` (its head as written) of `module`.
    InstanceMethod {
        module: String,
        instance: String,
        method: String,
    },
    /// A local, by its binder.
    Local {
        file: FileId,
        binder: (u32, u32),
        name: String,
    },
    /// The field `label` of the record type alias `record` of `module`: a
    /// label whose record the checker typed as that alias.
    Field {
        module: String,
        record: String,
        label: String,
    },
}

pub struct Ide<'a> {
    pub analysis: &'a Analysis,
    pub sources: &'a SourceMap,
}

impl<'a> Ide<'a> {
    fn module(&self, file: FileId) -> Option<&Analyzed> {
        self.analysis.by_file(file)
    }

    fn text(&self, file: FileId) -> &str {
        &self.sources.get(file).text
    }

    /// The interface of any module the analysis knows.
    pub fn interface(&self, module: &str) -> Option<&'a Interface> {
        if let Some(m) = self.analysis.module(module) {
            return Some(&m.interface);
        }
        #[cfg(feature = "native-project")]
        if let Some((iface, _)) = self.analysis.packages.get(module) {
            return Some(iface);
        }
        types::builtins().iter().find(|i| i.module == module)
    }

    /// The symbol at `offset` of `file`, with the range of the name there.
    pub fn symbol_at(&self, file: FileId, offset: u32) -> Option<(Symbol, (u32, u32))> {
        let m = self.module(file)?;
        let text = self.text(file);
        #[cfg(not(target_arch = "wasm32"))]
        if let Some(symbol) = self.proof_symbol_at(file, offset) {
            return Some(symbol);
        }
        if let Some(symbol) = self.module_at(m, offset) {
            return Some(symbol);
        }
        if let Some(found) = self.companion_owner_at(m, offset) {
            return Some(found);
        }
        if let Some((range, r)) = tree::innermost(m.typing.names.iter(), offset)
            && let Some(node) = tree::find(&m.tree, range)
            && let Some(token) = tree::last_name(node)
            && token.start <= offset
            && offset <= token.end
        {
            let at = (token.start, token.end);
            let symbol = match r {
                Ref::Local => {
                    let name = token.text(text).to_owned();
                    let binder = match m.typing.binders.get(&range) {
                        Some(&binder) => binder,
                        None => locals::binder(&m.tree, range.0, &name, text)?,
                    };
                    Symbol::Local { file, binder, name }
                }
                Ref::PackedField { .. } => return None,
                #[cfg(not(target_arch = "wasm32"))]
                Ref::Value { module, name } if proof_symbols::is_lemma(module) => {
                    proof_symbols::lemma_symbol(&m.name, name)
                }
                Ref::Value { module, name } => match name.split_once('$') {
                    Some((ty, _)) => entity(module, Namespace::Type, ty),
                    None => entity(module, Namespace::Value, name),
                },
                Ref::Method { module, name } => {
                    match m.typing.dicts.get(&range).and_then(|d| d.first()) {
                        Some(Dict::Instance {
                            module: im,
                            name: instance,
                            ..
                        }) => Symbol::InstanceMethod {
                            module: im.clone(),
                            instance: instance.clone(),
                            method: name.clone(),
                        },
                        _ => entity(module, Namespace::Value, name),
                    }
                }
                Ref::Constructor(c) => entity(&c.module, Namespace::Constructor, &c.name),
                Ref::Operation { service, name, .. } => {
                    let (module, service) = service.rsplit_once('.')?;
                    Symbol::Operation {
                        module: module.to_owned(),
                        service: service.to_owned(),
                        name: name.clone(),
                    }
                }
                Ref::ServiceTag(key) => {
                    let (module, name) = key.rsplit_once('.')?;
                    entity(module, Namespace::Type, name)
                }
            };
            return Some((symbol, at));
        }
        if let Some(found) = Self::generated_name_at(m, offset) {
            return Some(found);
        }
        if let Some((range, (module, name))) = tree::innermost(m.typing.type_names.iter(), offset) {
            // a class of `deriving` is a bare token, without a node
            let at = tree::find(&m.tree, range)
                .and_then(tree::last_name)
                .map_or(range, |t| (t.start, t.end));
            return Some((entity(module, Namespace::Type, name), at));
        }
        self.field_symbol_at(file, offset)
            .or_else(|| self.declared_at(m, file, offset))
    }

    /// A name of a plugin's code at the user's word it stands for, as
    /// `Users` of a query for `Users.table`, which no node of the module
    /// holds: a companion is its type's.
    fn generated_name_at(m: &Analyzed, offset: u32) -> Option<(Symbol, (u32, u32))> {
        let (range, r) = tree::innermost(m.typing.names.iter(), offset)?;
        if tree::find(&m.tree, range).is_some() {
            return None;
        }
        let Ref::Value { module, name } = r else {
            return None;
        };
        let symbol = match name.split_once('$') {
            Some((ty, _)) => entity(module, Namespace::Type, ty),
            None => entity(module, Namespace::Value, name),
        };
        Some((symbol, range))
    }

    /// `Public` in `Api.Public.api`: the type that owns a companion, named
    /// just before it.
    fn companion_owner_at(&self, m: &Analyzed, offset: u32) -> Option<(Symbol, (u32, u32))> {
        let (range, r) = tree::innermost(m.typing.names.iter(), offset)?;
        let Ref::Value { module, name } = r else {
            return None;
        };
        let (owner, _) = name.split_once('$')?;
        let names: Vec<_> = tree::path_to(&m.tree, offset)
            .into_iter()
            .find(|n| n.kind == K::NameExpr && n.range() == range)?
            .child_tokens()
            .filter(|t| matches!(t.kind, K::Con | K::Ident))
            .collect();
        let token = names.iter().rev().nth(1)?;
        (token.start <= offset && offset <= token.end && token.text(self.text(m.file)) == owner)
            .then(|| {
                (
                    entity(module, Namespace::Type, owner),
                    (token.start, token.end),
                )
            })
    }

    fn module_at(&self, m: &Analyzed, offset: u32) -> Option<(Symbol, (u32, u32))> {
        let text = self.text(m.file);
        let path = tree::path_to(&m.tree, offset);
        for &node in path.iter().rev() {
            if !node
                .child_tokens()
                .any(|t| t.kind == K::Con && t.start <= offset && offset <= t.end)
            {
                continue;
            }
            if !matches!(
                node.kind,
                K::NameExpr
                    | K::NameType
                    | K::ConPat
                    | K::ModulePath
                    | K::ImportDecl
                    | K::ImportItem
            ) {
                continue;
            }
            let mut names: Vec<_> = node
                .child_tokens()
                .filter(|t| matches!(t.kind, K::Con | K::Ident))
                .collect();
            if matches!(node.kind, K::NameExpr | K::NameType | K::ConPat) {
                names.pop();
            }
            if !names.iter().any(|t| t.start <= offset && offset <= t.end) {
                continue;
            }
            let module = if node.kind == K::ImportDecl {
                node.nodes()
                    .find(|n| n.kind == K::ModulePath)?
                    .text(text)
                    .split_whitespace()
                    .collect()
            } else if node.kind == K::ImportItem {
                let decl = path.iter().rev().find(|n| n.kind == K::ImportDecl)?;
                import_entries(decl, text)
                    .into_iter()
                    .find(|e| e.item.is_some_and(|i| i.range() == node.range()))?
                    .module
            } else {
                let qualifier = names
                    .iter()
                    .map(|t| t.text(text))
                    .collect::<Vec<_>>()
                    .join(".");
                if node.kind == K::ModulePath {
                    if let Some(decl) = path.iter().rev().find(|n| n.kind == K::ImportDecl)
                        && path.iter().any(|n| n.kind == K::ImportItem)
                    {
                        import_entries(decl, text)
                            .into_iter()
                            .find(|e| e.path.range() == node.range())
                            .map_or(qualifier, |e| e.module)
                    } else {
                        qualifier
                    }
                } else {
                    self.unalias(m, qualifier)
                }
            };
            if self.interface(&module).is_some() {
                return Some((
                    Symbol::Module(module),
                    (names.first()?.start, names.last()?.end),
                ));
            }
            // `Api.Users.api` on `Api`: the qualifier up to the cursor, when
            // the whole one is no module
            let upto = names
                .iter()
                .position(|t| offset <= t.end)
                .map_or(names.len(), |i| i + 1);
            if upto < names.len()
                && let Some(module) = self.qualifier_module(m, &names[..upto])
            {
                return Some((
                    Symbol::Module(module),
                    (names.first()?.start, names[upto - 1].end),
                ));
            }
        }
        None
    }

    /// The module the qualifier `names` stands for, by an import's alias or
    /// as written, if the analysis knows it.
    fn qualifier_module(&self, m: &Analyzed, names: &[Token]) -> Option<String> {
        let text = self.text(m.file);
        let qualifier = names
            .iter()
            .map(|t| t.text(text))
            .collect::<Vec<_>>()
            .join(".");
        let module = self.unalias(m, qualifier);
        self.interface(&module).is_some().then_some(module)
    }

    /// The module `qualifier` stands for in `m`: the one an import names
    /// with this alias, or `qualifier` as written.
    fn unalias(&self, m: &Analyzed, qualifier: String) -> String {
        let text = self.text(m.file);
        m.tree
            .nodes()
            .filter(|n| n.kind == K::ImportDecl)
            .flat_map(|n| import_entries(n, text))
            .find(|e| e.alias.as_deref() == Some(qualifier.as_str()))
            .map_or(qualifier, |e| e.module)
    }

    /// A declaration's own name, a binder, or a name in `exposing`.
    fn declared_at(&self, m: &Analyzed, file: FileId, offset: u32) -> Option<(Symbol, (u32, u32))> {
        let text = self.text(file);
        for d in declarations(&m.tree, text, file) {
            if d.span.start <= offset && offset <= d.span.end {
                return Some((
                    entity(&m.name, d.namespace, &d.name),
                    (d.span.start, d.span.end),
                ));
            }
        }
        let path = tree::path_to(&m.tree, offset);
        let node = path.last()?;
        let token = tree::name_token_at(node, offset)?;
        let at = (token.start, token.end);
        let name = token.text(text);
        // the name of a declaration a plugin block gives, written in the block
        let generated = m.expansion.as_ref().map(|e| e.declarations());
        if let Some(d) = (generated.iter().flatten())
            .find(|d| d.name == name && d.span.start <= token.start && token.end <= d.span.end)
        {
            return Some((entity(&m.name, d.namespace, &d.name), at));
        }
        if let Some(symbol) = instance_member(m, &path, token.start, name) {
            return Some((symbol, at));
        }
        if let Some(symbol) = service_member(m, &path, token.start, name, text) {
            return Some((symbol, at));
        }
        match node.kind {
            K::VarPat => Some((
                Symbol::Local {
                    file,
                    binder: at,
                    name: name.to_owned(),
                },
                at,
            )),
            K::NameType if token.kind == K::Ident => {
                let binder = locals::binder(&m.tree, token.start, name, text)?;
                Some((
                    Symbol::Local {
                        file,
                        binder,
                        name: name.to_owned(),
                    },
                    at,
                ))
            }
            K::ExposeItem => {
                let namespace = if token.kind == K::Con {
                    Namespace::Type
                } else {
                    Namespace::Value
                };
                let module = path
                    .iter()
                    .rev()
                    .find(|n| n.kind == K::ImportDecl)
                    .and_then(|decl| {
                        let item = path.iter().rev().find(|n| n.kind == K::ImportItem);
                        import_entries(decl, text)
                            .into_iter()
                            .find(|e| match item {
                                Some(item) => e.item.is_some_and(|i| i.range() == item.range()),
                                None => e.item.is_none(),
                            })
                            .map(|e| e.module)
                    })
                    .unwrap_or_else(|| m.name.clone());
                // an imported name is declared where its module says
                let owner = self
                    .interface(&module)
                    .and_then(|i| i.find(namespace, name).map(|e| e.entity.module.clone()))
                    .unwrap_or(module);
                Some((entity(&owner, namespace, name), at))
            }
            _ => None,
        }
    }
}

/// An operation's own name in its service declaration.
fn service_member(
    m: &Analyzed,
    path: &[&Node],
    start: u32,
    name: &str,
    text: &str,
) -> Option<Symbol> {
    let i = path.iter().rposition(|n| n.kind == K::Members)?;
    let decl = path.get(i.checked_sub(1)?)?;
    let member = path.get(i + 1)?;
    let own = member.child_tokens().find(|t| t.kind == K::Ident)?;
    if decl.kind != K::ServiceDecl || member.kind != K::Signature || own.start != start {
        return None;
    }
    Some(Symbol::Operation {
        module: m.name.clone(),
        service: tree::name_of(decl, K::Con, text)?.to_owned(),
        name: name.to_owned(),
    })
}

/// A method's own name in an `instance`: at its signature or its `let`.
fn instance_member(m: &Analyzed, path: &[&Node], start: u32, name: &str) -> Option<Symbol> {
    let i = path.iter().rposition(|n| n.kind == K::Members)?;
    let decl = path[i.checked_sub(1)?];
    let member = path.get(i + 1)?;
    let own = match member.kind {
        K::Signature => member.child_tokens().find(|t| t.kind == K::Ident),
        K::LetDecl => member
            .nodes()
            .next()?
            .child_tokens()
            .find(|t| t.kind == K::Ident),
        _ => None,
    }?;
    if decl.kind != K::InstanceDecl || own.start != start {
        return None;
    }
    let info = m.typing.instances.iter().find(|i| i.span == decl.range())?;
    Some(Symbol::InstanceMethod {
        module: m.name.clone(),
        instance: info.name.clone(),
        method: name.to_owned(),
    })
}

fn entity(module: &str, namespace: Namespace, name: &str) -> Symbol {
    Symbol::Entity(Entity {
        module: module.to_owned(),
        namespace,
        name: name.to_owned(),
    })
}
#[cfg(test)]
mod accessor_tests;
#[cfg(test)]
mod accessor_types_tests;
#[cfg(test)]
mod block_locals_tests;
#[cfg(test)]
mod clause_tests;
#[cfg(test)]
mod companion_tests;
#[cfg(test)]
mod component_hover_tests;
#[cfg(test)]
mod contract_hover_tests;
#[cfg(test)]
mod enum_hover_tests;
#[cfg(test)]
mod field_references_tests;
#[cfg(test)]
mod field_rename_refusal_tests;
#[cfg(all(test, feature = "native-project"))]
mod foreign_meta_tests;
#[cfg(test)]
mod gadt_hover_tests;
#[cfg(test)]
mod hints_tests;
#[cfg(test)]
mod hover_tests;
#[cfg(test)]
mod kind_hover_tests;
#[cfg(test)]
mod let_else_tests;
#[cfg(test)]
mod migration_tests;
#[cfg(test)]
mod operator_hover_tests;
#[cfg(test)]
mod optional_paths_tests;
#[cfg(test)]
mod paths_tests;
#[cfg(test)]
mod pattern_tests;
#[cfg(test)]
mod placeholders_tests;
#[cfg(test)]
mod privacy_tests;
#[cfg(test)]
mod rank_tests;
#[cfg(test)]
mod reexport_tests;
#[cfg(test)]
mod rename_safety_tests;
#[cfg(test)]
mod rename_tests;
#[cfg(test)]
mod result_tests;
#[cfg(test)]
mod section_completion_tests;
#[cfg(test)]
mod section_tests;
#[cfg(test)]
mod set_tests;
#[cfg(all(test, feature = "native-project"))]
mod std_prelude_tests;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_host;
#[cfg(test)]
mod use_tests;
#[cfg(test)]
mod variable_hover_tests;
#[cfg(test)]
mod variance_hover_tests;
#[cfg(test)]
mod via_tests;
