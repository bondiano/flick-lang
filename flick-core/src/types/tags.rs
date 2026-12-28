//! Declaration tags (`@owner`, `@maker`, `@sync`, `@sync reader`) and
//! watched tag-flow reporting for plugins.

use std::collections::HashMap;
use std::mem;

use super::Elem;
use super::env::Form;
use super::lang::{self, Sync};
use super::open_blocks::members;
use super::ty::{Norm, Type};
use super::typing::Ref;
use super::{Checker, Range, let_parts};
use crate::iface::{self, Export, Interface, Namespace};
use crate::sort::sort_dyn;
use crate::source::Span;
use crate::syntax::attr::attr_parts;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::sugar::on_use_application;
use flick_plugin::{CallSite, Enclosing, Lacking, Tagged};

pub(super) type TagEntries = Vec<(String, Vec<String>)>;

impl Checker<'_> {
    /// Collects services marked `@sync` or `@sync reader` from this module's
    /// declarations and from all known interfaces.
    pub fn declare_sync_services(&mut self, decls: &[&Node]) {
        let own = lang::sync_services_in(decls.iter().copied(), self.text, &self.env.module);
        self.typing.sync_services = own.iter().map(|s| (s.name.clone(), s.reader)).collect();
        let mut services = own;
        for interface in self.env.known_interfaces() {
            for (tag, reader) in [(iface::SYNC, false), (iface::SYNC_READER, true)] {
                for (name, of) in interface.tags.get(tag).into_iter().flatten() {
                    let module = of.first().unwrap_or(&interface.module);
                    let label = format!("{module}.{name}");
                    if let Some(existing) = services.iter_mut().find(|s| s.label == label) {
                        existing.reader |= reader;
                    } else {
                        services.push(Sync {
                            module: module.clone(),
                            name: name.clone(),
                            label,
                            reader,
                        });
                    }
                }
            }
        }
        sort_dyn(&mut services, &mut |a, b| a.label.cmp(&b.label));
        self.sync_services = services;
    }

    /// Returns the `@sync` metadata for `module.name`, if it is marked `@sync`.
    pub(super) fn sync_service(&self, module: &str, name: &str) -> Option<&Sync> {
        self.sync_services
            .iter()
            .find(|s| s.module == module && s.name == name)
    }

    /// The `@sync` and `@sync reader` tags an interface publishes: exported
    /// services of this module, plus non-builtin `@sync` services re-exported
    /// or referenced in exported signatures and definitions.
    pub(super) fn exported_sync(&self, interface: &Interface) -> (TagEntries, TagEntries) {
        let own = &self.env.module;
        let mut sync = Vec::new();
        let mut readers = Vec::new();
        let mut record_external = |module: &str, name: &str| {
            if module != own
                && !self.env.is_builtin(module)
                && let Some(service) = self.sync_service(module, name)
            {
                let entry = (service.name.clone(), vec![service.module.clone()]);
                if service.reader {
                    readers.push(entry);
                } else {
                    sync.push(entry);
                }
            }
        };
        for export in &interface.exports {
            if export.entity.module != *own {
                if export.entity.namespace == Namespace::Type {
                    record_external(&export.entity.module, &export.entity.name);
                }
                continue;
            }
            if let Some(scheme) = &export.scheme {
                scheme.visit(&mut |t| {
                    if let Type::Con { module, name } = t {
                        record_external(module, name);
                    }
                });
            }
            if let Some(def) = &export.definition {
                match &def.form {
                    Form::Alias { body, .. } => body.visit(&mut |t| {
                        if let Type::Con { module, name } = t {
                            record_external(module, name);
                        }
                    }),
                    Form::Service { operations, .. } => {
                        for op in operations {
                            op.ty.visit(&mut |t| {
                                if let Type::Con { module, name } = t {
                                    record_external(module, name);
                                }
                            });
                        }
                    }
                    _ => {}
                }
            }
        }
        let exported = |name: &str| {
            let entity =
                |e: &Export| e.entity.namespace == Namespace::Type && e.entity.name == name;
            interface
                .exports
                .iter()
                .any(|e| e.entity.module == *own && entity(e))
        };
        for (name, reader) in &self.typing.sync_services {
            if exported(name) {
                let entry = (name.clone(), Vec::new());
                if *reader {
                    readers.push(entry);
                } else {
                    sync.push(entry);
                }
            }
        }
        sort_dyn(&mut sync, &mut |a, b| a.cmp(b));
        sync.dedup();
        sort_dyn(&mut readers, &mut |a, b| a.cmp(b));
        readers.dedup();
        (sync, readers)
    }

    /// The services marked `@owner`: this module's, and those of the modules
    /// whose interfaces it knows.
    fn declare_owners(&mut self, decls: &[&Node]) {
        let module = self.env.module.clone();
        let own = marked(decls, self.text, iface::OWNER, K::Con);
        let mut owners: Vec<String> = own.iter().map(|name| format!("{module}.{name}")).collect();
        for interface in self.env.known_interfaces() {
            for (name, _) in interface.tags.get(iface::OWNER).into_iter().flatten() {
                owners.push(format!("{}.{name}", interface.module));
            }
        }
        self.typing.owner_services = own;
        self.owners = owners;
    }

    /// The top-level functions of this module marked `@maker` or calling a
    /// maker outside a deferred task or owner-scoped handler, each with the
    /// maker it reaches.
    pub fn makers(&mut self, decls: &[&Node]) {
        self.declare_owners(decls);
        for name in marked(decls, self.text, iface::MAKER, K::Ident) {
            let maker = format!("{}.{name}", self.env.module);
            self.typing.makers.insert(name, maker);
        }
        let mut functions: Vec<(String, &Node)> = Vec::new();
        for decl in members(decls).filter(|d| d.kind == K::LetDecl) {
            let parts = let_parts(decl, self.text);
            let syntactic = parts.is_function();
            let (Some(name), Some(body)) = (parts.name, parts.body) else {
                continue;
            };
            // what is made under an `@owner` service belongs to that service's
            // handler: such a function is no maker to its callers
            let entity = self.env.entity(Namespace::Value, &name);
            if (self.env.value(&entity)).is_some_and(|ty| needs_owner(ty, &self.owners)) {
                continue;
            }
            if syntactic {
                functions.push((name, body));
            } else if let Some(alias) = alias(body)
                && let Some(Ref::Value { module, name: of }) = self.typing.names.get(&alias.range())
                && let Some(maker) = self.maker(module, of)
            {
                self.typing.makers.insert(name, maker);
            }
        }
        // a function calling one found in this pass is found in the next
        loop {
            let mut changed = false;
            for (name, body) in &functions {
                if self.typing.makers.contains_key(name) {
                    continue;
                }
                let mut found = Vec::new();
                self.made(body, &mut found);
                if let Some((.., maker)) = found.into_iter().next() {
                    self.typing.makers.insert(name.clone(), maker);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    /// The `@maker` target that `module.name` is or transitively calls.
    fn maker(&self, module: &str, name: &str) -> Option<String> {
        if module == self.env.module {
            return self.typing.makers.get(name).cloned();
        }
        let interface = self.env.interface(module)?;
        interface
            .tagged(iface::MAKER, name)
            .map(|_| format!("{module}.{name}"))
    }

    /// The makers named under `node`, outside deferred tasks: where, the name
    /// as written, and the maker it reaches.
    pub(super) fn made(&self, node: &Node, out: &mut Vec<(Range, String, String)>) {
        let mut pending = vec![node];
        while let Some(node) = pending.pop() {
            if matches!(node.kind, K::TaskExpr | K::LazyExpr) {
                continue;
            }
            if let Some(Ref::Value { module, name }) = self.typing.names.get(&node.range())
                && let Some(maker) = self.maker(module, name)
            {
                let written = if *module == self.env.module {
                    name.clone()
                } else {
                    format!("{module}.{name}")
                };
                out.push((node.range(), written, maker));
            }
            pending.extend(node.nodes().collect::<Vec<_>>().into_iter().rev());
        }
    }
}

impl Checker<'_> {
    /// The places that name a `@maker` inside a function, for plugins that
    /// watch the tag: each with the enclosing functions up to the nearest
    /// `task`, whose rows describe the enclosing context.
    pub fn tagged_references(&mut self, decls: &[&Node]) {
        if !self.options.watched.tag(iface::MAKER) {
            return;
        }
        let heads: HashMap<Range, Type> = (self.typing.pending_types.iter())
            .map(|(at, ty)| (*at, ty.clone()))
            .collect();
        let mut found = Vec::new();
        for decl in members(decls).filter(|d| d.kind == K::LetDecl) {
            let parts = let_parts(decl, self.text);
            let function = (!parts.params.is_empty()).then_some((parts.name, parts.body));
            let function = function.and_then(|(name, body)| Some((name?, body?)));
            let Some((name, body)) = function else {
                self.tagged_under(decl, &heads, &mut Vec::new(), &mut found);
                continue;
            };
            // the body of a top-level function is inside each of its arrows
            let mut around = Vec::new();
            let entity = self.env.entity(Namespace::Value, &name);
            let mut ty = self.env.value(&entity).cloned();
            while let Some(Type::Fun { result, .. }) = ty.as_ref().map(|t| self.bare(t)) {
                around.extend(ty.as_ref().and_then(|t| self.enclosing(t)));
                ty = Some(*result);
            }
            self.tagged_under(body, &heads, &mut around, &mut found);
        }
        self.typing.call_sites.extend(found);
    }

    fn tagged_under(
        &self,
        node: &Node,
        heads: &HashMap<Range, Type>,
        around: &mut Vec<Enclosing>,
        out: &mut Vec<CallSite>,
    ) {
        if matches!(node.kind, K::TaskExpr | K::LazyExpr) {
            // what a task does runs later, outside the functions around it
            let fresh = &mut Vec::new();
            return (node.nodes()).for_each(|child| self.tagged_under(child, heads, fresh, out));
        }
        if node.kind == K::BinExpr {
            // a chain of operators enters no function: its nodes, then its operands
            let (spine, left) = node.left_spine();
            for n in &spine {
                self.tagged_at(n, around, out);
            }
            self.tagged_under(left, heads, around, out);
            for child in spine.iter().rev().flat_map(|n| n.nodes().skip(1)) {
                self.tagged_under(child, heads, around, out);
            }
            return;
        }
        if node.kind == K::UseStmt {
            return on_use_application(node, |app| self.tagged_under(app, heads, around, out));
        }
        let entered = matches!(node.kind, K::FunExpr | K::ClauseFunExpr)
            .then(|| {
                (node.child_tokens()).find(|t| matches!(t.kind, K::FunKw | K::Backslash | K::UseKw))
            })
            .flatten()
            .and_then(|keyword| heads.get(&(keyword.start, keyword.end)))
            .and_then(|ty| self.enclosing(ty));
        let depth = around.len();
        around.extend(entered);
        self.tagged_at(node, around, out);
        for child in node.nodes() {
            self.tagged_under(child, heads, around, out);
        }
        around.truncate(depth);
    }

    /// The call site of a maker `node` names, inside the functions `around`.
    fn tagged_at(&self, node: &Node, around: &[Enclosing], out: &mut Vec<CallSite>) {
        if let Some(Ref::Value { module, name }) = self.typing.names.get(&node.range())
            && let Some(reaches) = self.maker(module, name)
            && !around.is_empty()
        {
            let (start, end) = node.range();
            let named = if *module == self.env.module {
                name.clone()
            } else {
                format!("{module}.{name}")
            };
            out.push(CallSite {
                module: module.clone(),
                name: name.clone(),
                span: flick_plugin::Span { start, end },
                arguments: Vec::new(),
                refinement: None,
                binding: None,
                generated: start >= self.generated,
                tagged: Some(Tagged {
                    tag: iface::MAKER.to_owned(),
                    named,
                    reaches,
                    inside: around.iter().rev().cloned().collect(),
                }),
                lacking: None,
            });
        }
    }

    /// Tells the plugins that watch a service of the row of `bound`, the
    /// function expected at `span`, what the code there asks for beyond it:
    /// `what` as the refusal words it, and the services as shown, their
    /// labels and the errors.
    pub(crate) fn lacking_under(
        &mut self,
        bound: &Type,
        span: Span,
        what: &str,
        (services, labels, errors): (&[String], &[Elem], &[String]),
    ) {
        let Some(allowed) = self.enclosing(bound) else {
            return;
        };
        for service in &allowed.services {
            let watched = (service.rsplit_once('.'))
                .filter(|(module, name)| self.options.watched.holds(module, name));
            let Some((module, name)) = watched else {
                continue;
            };
            self.typing.call_sites.push(CallSite {
                module: module.to_owned(),
                name: name.to_owned(),
                span: flick_plugin::Span {
                    start: span.start,
                    end: span.end,
                },
                arguments: Vec::new(),
                refinement: None,
                binding: None,
                generated: span.start >= self.generated,
                tagged: None,
                lacking: Some(Lacking {
                    allowed: allowed.clone(),
                    what: what.to_owned(),
                    services: services.to_vec(),
                    labels: (labels.iter())
                        .filter_map(|l| l.name().map(str::to_owned))
                        .collect(),
                    errors: errors.to_vec(),
                }),
            });
        }
    }

    /// The function `ty` is, as a place inside it is told of it: the
    /// services of its arrow by name, and whether its row is open.
    pub(super) fn enclosing(&self, ty: &Type) -> Option<Enclosing> {
        let Type::Fun { effects, .. } = self.bare(ty) else {
            return None;
        };
        let services = effects.map(|e| self.store.normalize(&e.services));
        let names = |row: &Norm| {
            (row.entries.iter())
                .filter_map(|(l, _)| l.name().map(str::to_owned))
                .collect()
        };
        Some(Enclosing {
            services: services.as_ref().map_or_default(names),
            open: services.is_some_and(|row| !row.tails.is_empty()),
        })
    }
}

/// The one name a body is, inside parentheses.
fn alias(body: &Node) -> Option<&Node> {
    let mut statements = body.nodes();
    let (Some(mut node), None) = (statements.next(), statements.next()) else {
        return None;
    };
    while node.kind == K::ParenExpr {
        node = node.nodes().next()?;
    }
    matches!(node.kind, K::NameExpr | K::Path).then_some(node)
}

/// Whether a stage of `ty` needs one of the services `owners`.
fn needs_owner(ty: &Type, owners: &[String]) -> bool {
    let mut found = false;
    ty.visit(&mut |t| {
        if let Type::Fun {
            effects: Some(effects),
            ..
        } = t
        {
            effects.services.visit(&mut |s| {
                found |= matches!(s, Type::Row(row) if row.entries.iter().any(|(l, _)| owners.iter().any(|o| l == o.as_str())));
            });
        }
    });
    found
}

/// The names of the declarations an attribute `@tag` stands before: each by
/// its first token of `kind`, an identifier of a value or the name of a type.
pub(super) fn marked(decls: &[&Node], text: &str, tag: &str, kind: K) -> Vec<String> {
    let mut out = Vec::new();
    let mut pending = false;
    for decl in decls {
        if decl.kind == K::Attribute {
            pending |=
                attr_parts(decl, text).is_some_and(|parts| !parts.namespaced && parts.name == tag);
            continue;
        }
        if mem::take(&mut pending)
            && let Some(name) = decl.child_tokens().find(|t| t.kind == kind)
        {
            out.push(name.text(text).to_owned());
        }
    }
    out
}
