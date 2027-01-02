//! What the definitions of the project use, read from the typed tables of
//! its modules rather than the lowered IR, which a project with an error
//! does not have: that is when an editor or an agent asks.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use serde::Serialize;

use super::super::symbols::{declaration_ranges, enclosing};
use super::super::{Ide, tree};
use crate::diagnostics::{Diagnostic, Severity};
use crate::fmt::canonical;
use crate::iface::{Decl, Namespace};
use crate::project::Analyzed;
use crate::resolve::{Declared, declarations};
use crate::source::Span;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{Range, Ref};

/// What a [`Name`] names.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum NameKind {
    Value,
    /// A type, service, error, class or kind.
    Type,
    /// An operation of a service, named `Service.operation`.
    Operation,
    /// An instance, named by its head.
    Instance,
}

/// A top-level name as the checker resolved it, by the module it is
/// declared in.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Name {
    pub module: String,
    pub name: String,
    pub kind: NameKind,
}

impl Name {
    pub(super) fn new(module: &str, name: &str, kind: NameKind) -> Self {
        Self {
            module: module.to_owned(),
            name: name.to_owned(),
            kind,
        }
    }
}

/// A top-level definition of a project module.
#[derive(Debug)]
pub struct Definition {
    pub name: Name,
    pub decl: Option<Decl>,
    /// Its name, or the whole of an instance.
    pub selection: Range,
    /// The whole declaration and the signature written for it.
    pub range: Range,
    pub signature: Option<Range>,
    /// Whether its type is written: errors in what it uses do not reach
    /// those who use it.
    pub annotated: bool,
    /// An error is reported inside it.
    pub broken: bool,
    /// What it uses directly and where, itself aside, in source order.
    pub uses: Vec<(Range, Name)>,
}

#[derive(Debug, Default)]
pub struct Module {
    /// In source order.
    pub definitions: Vec<Definition>,
    /// The modules it imports, by id.
    pub imports: BTreeSet<String>,
    /// An error outside any definition, here or in a module it imports,
    /// leaves names of the module without a meaning.
    pub loose: bool,
}

/// The definitions of every module of the project.
#[derive(Debug, Default)]
pub struct Graph {
    pub modules: BTreeMap<String, Module>,
    /// Whether any module has an error to follow.
    errors: bool,
    places: HashMap<Name, (String, usize)>,
}

/// Part of a module and the definitions it belongs to.
struct Region {
    range: Range,
    owners: Vec<usize>,
    /// Types are named in signatures and type declarations; those in a body
    /// say nothing a caller sees.
    types: bool,
}

/// Whether `d` keeps the checker from knowing what the program means: a
/// longer form than the project's policy asks for does not.
pub(super) fn is_error(d: &Diagnostic) -> bool {
    d.severity == Severity::Error && !canonical::CODES.contains(&d.code)
}

impl Graph {
    pub fn of(ide: &Ide<'_>) -> Self {
        let mut modules: BTreeMap<String, Module> = (ide.analysis.modules.iter())
            .filter(|m| m.package.is_none())
            .map(|m| (m.name.clone(), module(ide, m)))
            .collect();
        spread(&mut modules);
        let places = (modules.iter())
            .flat_map(|(id, m)| {
                (m.definitions.iter().enumerate())
                    .map(move |(i, d)| (d.name.clone(), (id.clone(), i)))
            })
            .collect();
        let errors = (modules.values()).any(|m| m.loose || m.definitions.iter().any(|d| d.broken));
        Self {
            modules,
            errors,
            places,
        }
    }

    pub fn definition(&self, name: &Name) -> Option<(&Module, &Definition)> {
        let (module, at) = self.places.get(name)?;
        let module = self.modules.get(module)?;
        Some((module, module.definitions.get(*at)?))
    }

    /// Whether an error reaches what the checker says of `name`: one in it,
    /// or in a definition its type is inferred from.
    pub fn reached_by_error(&self, name: &Name) -> bool {
        if !self.errors {
            return false;
        }
        let mut seen = BTreeSet::from([name]);
        let mut pending = vec![name];
        while let Some(at) = pending.pop() {
            let Some((module, definition)) = self.definition(at) else {
                continue;
            };
            if definition.broken || module.loose {
                return true;
            }
            for (_, used) in &definition.uses {
                let annotated = (self.definition(used)).is_some_and(|(_, d)| d.annotated);
                if !annotated && seen.insert(used) {
                    pending.push(used);
                }
            }
        }
        false
    }
}

/// Marks the modules that import, at any distance, a loose one.
fn spread(modules: &mut BTreeMap<String, Module>) {
    loop {
        let reached: Vec<String> = (modules.iter())
            .filter(|(_, m)| !m.loose)
            .filter(|(_, m)| {
                (m.imports.iter()).any(|i| modules.get(i).is_some_and(|imported| imported.loose))
            })
            .map(|(id, _)| id.clone())
            .collect();
        if reached.is_empty() {
            return;
        }
        for id in reached {
            if let Some(m) = modules.get_mut(&id) {
                m.loose = true;
            }
        }
    }
}

fn module(ide: &Ide<'_>, m: &Analyzed) -> Module {
    let text = ide.text(m.file);
    let ranges = declaration_ranges(&m.tree);
    let generated = m.expansion.as_ref().map(|e| e.declarations());
    let declared: Vec<Declared> = declarations(&m.tree, text, m.file)
        .into_iter()
        .chain(generated.into_iter().flatten())
        .collect();
    let mut definitions = Vec::new();
    let mut regions: Vec<Region> = Vec::new();
    let mut own = |range: Range, owner: usize, types: bool| match regions
        .iter_mut()
        .find(|r| r.range == range)
    {
        Some(region) => region.owners.push(owner),
        None => regions.push(Region {
            range,
            owners: vec![owner],
            types,
        }),
    };
    for d in declared.iter().filter(|d| !d.signature && !nested(d)) {
        let at = (d.span.start, d.span.end);
        let owner = definitions.len();
        let range = enclosing(&ranges, at);
        own(range, owner, d.decl != Decl::Let);
        let signatures = (declared.iter())
            .filter(|s| s.signature && s.parent.is_none())
            .filter(|s| s.namespace == d.namespace && s.name == d.name);
        let mut signature = None;
        for written in signatures {
            let at = enclosing(&ranges, (written.span.start, written.span.end));
            own(at, owner, true);
            signature = Some(at);
        }
        let kind = match d.namespace {
            Namespace::Type => NameKind::Type,
            _ => NameKind::Value,
        };
        definitions.push(Definition {
            name: Name::new(&m.name, &d.name, kind),
            decl: Some(d.decl),
            selection: at,
            range,
            signature,
            annotated: signature.is_some() || d.decl != Decl::Let,
            broken: false,
            uses: Vec::new(),
        });
    }
    for definition in written_instances(m) {
        own(definition.selection, definitions.len(), false);
        definitions.push(definition);
    }
    regions.sort_by_key(|r| r.range);
    let region = |at: Range| {
        let i = regions.partition_point(|r| r.range.0 <= at.0);
        (i.checked_sub(1).map(|i| &regions[i])).filter(|r| at.1 <= r.range.1)
    };
    let mut loose = false;
    for d in ide.analysis.diagnostics.iter().filter(|d| is_error(d)) {
        match d.span {
            Some(span) if span.file == m.file => match region((span.start, span.end)) {
                Some(region) => {
                    for &owner in &region.owners {
                        definitions[owner].broken = true;
                    }
                }
                None => loose = true,
            },
            // another module's errors are its own; one of the manifest is
            // about what every module can import
            Some(span) => loose |= ide.analysis.by_file(span.file).is_none(),
            None => loose = true,
        }
    }
    let written = (m.typing.type_names.iter())
        .map(|(at, (module, name))| (place(m, *at), Name::new(module, name, NameKind::Type)))
        .filter(|(at, _)| region(*at).is_some_and(|r| r.types));
    for (at, name) in references(ide, m).into_iter().chain(written) {
        let Some(region) = region(at) else { continue };
        for &owner in &region.owners {
            if definitions[owner].name != name {
                definitions[owner].uses.push((at, name.clone()));
            }
        }
    }
    for definition in &mut definitions {
        definition.uses.sort();
        definition.uses.dedup();
    }
    definitions.sort_by_key(|d| d.selection);
    Module {
        definitions,
        imports: imports(m, text),
        loose,
    }
}

/// The instances `m` declares; a derived one is part of its type.
fn written_instances(m: &Analyzed) -> impl Iterator<Item = Definition> {
    (m.typing.instances.iter())
        .filter(|i| i.module == m.name)
        .filter(|i| tree::find(&m.tree, i.span).is_some_and(|n| n.kind == K::InstanceDecl))
        .map(|instance| Definition {
            name: Name::new(&m.name, &instance.name, NameKind::Instance),
            decl: None,
            selection: instance.span,
            range: instance.span,
            signature: None,
            annotated: true,
            broken: false,
            uses: Vec::new(),
        })
}

/// Constructors, methods and kind members are part of their type or class.
fn nested(d: &Declared) -> bool {
    d.parent.is_some()
}

fn imports(m: &Analyzed, text: &str) -> BTreeSet<String> {
    (m.tree.nodes())
        .filter(|n| n.kind == K::ImportDecl)
        .flat_map(|decl| m.import_entries(decl, text))
        .map(|entry| entry.module)
        .collect()
}

/// Where `at` is in the source: generated code is where its block stands.
fn place(m: &Analyzed, at: Range) -> Range {
    match &m.expansion {
        Some(e) => {
            let span = e.place(Span::new(m.file, at.0, at.1));
            (span.start, span.end)
        }
        None => at,
    }
}

/// Each top-level name an expression or a pattern of `m` refers to and
/// where, locals aside, with the instances its constraints chose.
fn references(ide: &Ide<'_>, m: &Analyzed) -> Vec<(Range, Name)> {
    let mut out = Vec::new();
    for (at, r) in &m.typing.names {
        let name = match r {
            Ref::Local | Ref::PackedField { .. } => continue,
            Ref::Value { module, name } | Ref::Method { module, name } => {
                Name::new(module, name, NameKind::Value)
            }
            Ref::Constructor(c) => match constructed(ide, m, &c.module, &c.name) {
                Some(ty) => Name::new(&c.module, &ty, NameKind::Type),
                None => continue,
            },
            Ref::Operation { service, name, .. } => match service.rsplit_once('.') {
                Some((module, service)) => {
                    let name = format!("{service}.{name}");
                    Name::new(module, &name, NameKind::Operation)
                }
                None => continue,
            },
            Ref::ServiceTag(service) => match service.rsplit_once('.') {
                Some((module, service)) => Name::new(module, service, NameKind::Type),
                None => continue,
            },
        };
        out.push((place(m, *at), name));
    }
    for (at, dicts) in &m.typing.dicts {
        for dict in dicts {
            dict.each_global(&mut |instance, module, name| {
                let kind = if instance {
                    NameKind::Instance
                } else {
                    NameKind::Value
                };
                out.push((place(m, *at), Name::new(module, name, kind)));
            });
        }
    }
    out
}

/// The type of the constructor `name` of `module`, as `m` sees it.
pub(super) fn constructed(ide: &Ide<'_>, m: &Analyzed, module: &str, name: &str) -> Option<String> {
    let export = if module == m.name {
        m.typing.declarations.find(Namespace::Constructor, name)
    } else {
        ide.interface(module)?.find(Namespace::Constructor, name)
    }?;
    export.parent.clone()
}
