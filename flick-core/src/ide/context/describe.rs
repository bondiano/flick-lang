//! What an answer says of one name: its signature, row and place.

use super::place;
use super::{
    Declaration, Definition, EffectRow, Graph, Name, NameKind, Place, Reference, Standing,
};
use crate::ide::hover::as_written;
use crate::ide::{Ide, Location, Symbol, Target};
use crate::iface::{Decl, Entity, Export, Namespace};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{Form, Operation, Range, STD_PRELUDE, show_signature, written};

impl Ide<'_> {
    pub fn declaration(&self, graph: &Graph, name: &Name, limit: usize) -> Declaration {
        let definition = graph.definition(name).map(|(_, d)| d);
        let mut uses = self.uses(graph, name);
        let omitted_uses = uses.len().saturating_sub(limit);
        uses.truncate(limit);
        let export = self.export(name);
        let (signature, effects) = match name.kind {
            NameKind::Value => self.value_signature(name, export),
            NameKind::Operation => self.operation_signature(name),
            NameKind::Type => (self.type_signature(name), None),
            NameKind::Instance => (Some(format!("instance {}", written(&name.name))), None),
        };
        // a type error leaves a hole in a written type as well
        let holes = signature.is_none() || effects == Some(EffectRow::Unknown);
        let annotated = definition.is_none_or(|d| d.annotated);
        let reached = match name.kind {
            NameKind::Value => graph.reached_by_error(name),
            // written, not inferred: only an error in it says it is wrong
            _ => definition.is_some_and(|d| d.broken),
        };
        let standing = match reached {
            _ if holes => Standing::Unknown,
            false => Standing::Checked,
            true if annotated => Standing::Unconfirmed,
            true => Standing::Unknown,
        };
        Declaration {
            reference: self.reference(name),
            exposed: self.exposed(name),
            signature,
            annotated,
            standing,
            effects: match standing {
                Standing::Unknown => effects.map(|_| EffectRow::Unknown),
                _ => effects,
            },
            place: self.place_of(name, definition),
            uses: uses.iter().map(|used| self.reference(used)).collect(),
            omitted_uses,
        }
    }

    /// `name` as a program writes it: a library's by the outermost module
    /// that exposes it, `List.each` for the one `List.Core` declares, or by
    /// the prelude.
    pub(super) fn reference(&self, name: &Name) -> Reference {
        let namespace = match name.kind {
            NameKind::Value => Some(Namespace::Value),
            NameKind::Type => Some(Namespace::Type),
            NameKind::Operation | NameKind::Instance => None,
        };
        let own = (self.analysis.by_id(&name.module)).is_some_and(|m| m.package.is_none());
        let facade = namespace.filter(|_| !own).and_then(|namespace| {
            (name.module.match_indices('.'))
                .map(|(at, _)| &name.module[..at])
                .chain([STD_PRELUDE])
                .find(|outer| {
                    (self.interface(outer))
                        .and_then(|i| i.find(namespace, &name.name))
                        .is_some_and(|e| e.entity.module == name.module)
                })
        });
        Reference {
            module: written(facade.unwrap_or(&name.module)).into_owned(),
            name: written(&name.name).replace('$', "."),
            kind: name.kind,
        }
    }

    pub(super) fn export(&self, name: &Name) -> Option<&Export> {
        let namespace = match name.kind {
            NameKind::Value => Namespace::Value,
            NameKind::Type => Namespace::Type,
            NameKind::Operation | NameKind::Instance => return None,
        };
        match self.analysis.by_id(&name.module) {
            Some(m) => m.typing.declarations.find(namespace, &name.name),
            None => self.interface(&name.module)?.find(namespace, &name.name),
        }
    }

    /// What a use of `name` requires by its type alone, whatever errors reach
    /// it; `None` for what has no type of a value.
    pub(super) fn row(&self, name: &Name) -> Option<EffectRow> {
        match name.kind {
            NameKind::Value => {
                let scheme = self.export(name).and_then(|e| e.scheme.as_ref());
                Some(scheme.map_or(EffectRow::Unknown, EffectRow::of))
            }
            NameKind::Operation => self.operation_signature(name).1,
            NameKind::Type | NameKind::Instance => None,
        }
    }

    fn exposed(&self, name: &Name) -> bool {
        let (namespace, owner) = match name.kind {
            NameKind::Value => (Namespace::Value, name.name.as_str()),
            NameKind::Type => (Namespace::Type, name.name.as_str()),
            NameKind::Operation => (
                Namespace::Type,
                name.name.split('.').next().unwrap_or_default(),
            ),
            // an instance is seen wherever its type is
            NameKind::Instance => return true,
        };
        (self.interface(&name.module)).is_some_and(|i| i.find(namespace, owner).is_some())
    }

    fn value_signature(
        &self,
        name: &Name,
        export: Option<&Export>,
    ) -> (Option<String>, Option<EffectRow>) {
        let shown = name.name.replace('$', ".");
        let scheme = export.and_then(|e| e.scheme.as_ref());
        let signature = (self.signature(&name.module, &name.name))
            .or_else(|| scheme.map(show_signature))
            .map(|ty| format!("{shown} : {}", one_line(&ty)));
        let row = scheme.map_or(EffectRow::Unknown, EffectRow::of);
        (signature, Some(row))
    }

    fn operation_signature(&self, name: &Name) -> (Option<String>, Option<EffectRow>) {
        let found = name.name.rsplit_once('.').and_then(|(service, operation)| {
            let service = Name::new(&name.module, service, NameKind::Type);
            let export = self.export(&service)?;
            let found = operations(export).iter().find(|o| o.name == operation)?;
            Some((service, found))
        });
        let Some((service, operation)) = found else {
            return (None, Some(EffectRow::Unknown));
        };
        let signature = (self.operation_hover(&service.module, &service.name, &operation.name))
            .map_or_else(
                || format!("{} : {}", name.name, show_signature(&operation.ty)),
                |(shown, _)| one_line(&shown),
            );
        let label = format!("{}.{}", service.module, service.name);
        let row = EffectRow::of(&operation.ty).requiring(&label);
        (Some(signature), Some(row))
    }

    /// The declaration of a type as written, without comments and without
    /// the bodies a class gives its methods.
    fn type_signature(&self, name: &Name) -> Option<String> {
        let entity = Symbol::Entity(Entity {
            module: name.module.clone(),
            namespace: Namespace::Type,
            name: name.name.clone(),
        });
        let source = self.source(&name.module)?;
        let at = self.definition(&entity)?.start;
        let node = source.tree.nodes().find(|n| within(n, at))?;
        // a plugin block has no declaration to show
        if !matches!(
            node.kind,
            K::TypeDecl
                | K::TypeLetDecl
                | K::ErrorDecl
                | K::ClassDecl
                | K::ServiceDecl
                | K::KindDecl
        ) {
            return Some(format!("type {}", name.name));
        }
        let bodies: Vec<Range> = (node.nodes())
            .filter(|n| node.kind == K::ClassDecl && n.kind == K::Members)
            .flat_map(Node::nodes)
            .filter(|n| n.kind == K::LetDecl)
            .map(Node::range)
            .collect();
        let from = node.range().0;
        let shown = as_written(node, &source.text);
        if bodies.is_empty() {
            return Some(without_comments(&shown));
        }
        let mut kept = String::new();
        let mut at = from;
        for (start, end) in bodies {
            kept.push_str(source.text.get(at as usize..start as usize)?);
            at = end;
        }
        kept.push_str(source.text.get(at as usize..node.range().1 as usize)?);
        Some(without_comments(&kept))
    }

    fn place_of(&self, name: &Name, definition: Option<&Definition>) -> Option<Place> {
        if let Some(definition) = definition {
            let file = self.analysis.by_id(&name.module)?.file;
            let source = self.sources.get(file);
            return Some(place(&source.path, &source.text, definition.selection));
        }
        let entity = |namespace| {
            Symbol::Entity(Entity {
                module: name.module.clone(),
                namespace,
                name: name.name.clone(),
            })
        };
        let symbol = match name.kind {
            NameKind::Value => entity(Namespace::Value),
            NameKind::Type => entity(Namespace::Type),
            NameKind::Operation => {
                let (service, operation) = name.name.rsplit_once('.')?;
                Symbol::Operation {
                    module: name.module.clone(),
                    service: service.to_owned(),
                    name: operation.to_owned(),
                }
            }
            NameKind::Instance => return None,
        };
        let Location { target, start, end } = self.definition(&symbol)?;
        match target {
            Target::File(file) => {
                let source = self.sources.get(file);
                Some(place(&source.path, &source.text, (start, end)))
            }
            Target::Builtin(_) => None,
            Target::Path(path) => {
                let text = self.source(&name.module).map(|s| s.text)?;
                Some(place(&path.display().to_string(), &text, (start, end)))
            }
        }
    }
}

/// The operations of the service `export`, none of anything else.
pub(super) fn operations(export: &Export) -> &[Operation] {
    match export.definition.as_deref().map(|d| &d.form) {
        Some(Form::Service { operations, .. }) if export.decl == Decl::Service => operations,
        _ => &[],
    }
}

fn within(node: &Node, at: u32) -> bool {
    let (start, end) = node.range();
    start <= at && at < end
}

fn one_line(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// `text` without the lines that are only a comment and the empty ones.
fn without_comments(text: &str) -> String {
    (text.lines())
        .filter(|line| !matches!(line.trim_start(), l if l.is_empty() || l.starts_with("//")))
        .map(str::trim_end)
        .collect::<Vec<_>>()
        .join("\n")
}
