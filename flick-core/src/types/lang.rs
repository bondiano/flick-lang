//! Lang items: the built-in entities the compiler itself relies on. A
//! built-in module marks one with `@lang name` before its declaration (or
//! before a constructor), and the compiler asks for it by [`Lang`] instead
//! of spelling its module and name, so the library may move or rename it.

#[cfg(test)]
use std::cell::Cell;
use tracing::debug;

use crate::clock::{micros, timed};
use crate::iface::{Entity, Namespace};
use crate::resolve::specializations::fresh_name;
use crate::source::SourceMap;
use crate::syntax::attr::{SpecializeMode, specialize_mode};
use crate::syntax::{self, attr::attr_parts, cst::Node, kind::SyntaxKind as K};
use crate::world::PerWorld;

pub use crate::syntax::lang::Lang;

/// Where a lang item is declared.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Item {
    pub module: String,
    pub namespace: Namespace,
    pub name: String,
    /// `module.name`, as a service row spells it.
    pub label: String,
    /// The official package that declares it, none for the language.
    pub package: Option<String>,
}

impl Item {
    /// Whether the item is `module.name`.
    pub fn is(&self, module: &str, name: &str) -> bool {
        self.module == module && self.name == name
    }

    pub fn entity(&self) -> Entity {
        Entity {
            module: self.module.clone(),
            namespace: self.namespace,
            name: self.name.clone(),
        }
    }
}

/// A service marked `@sync`: its operations run at once, without a runtime.
/// A `reader` only reads, so a stage that has it lends it to code that runs
/// later, as the clauses of a `for`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Sync {
    pub module: String,
    pub name: String,
    /// `module.name`, as a service row spells it.
    pub label: String,
    pub reader: bool,
}

/// The type-level primitives of the core library, by lang item, each with
/// the number of arguments it takes. A lang item is their identity in a
/// body an interface stores; its declaration gives their kinds.
pub(super) const PRIMITIVES: [(Lang, usize); 17] = [
    (Lang::RowLabels, 1),
    (Lang::RowLookup, 2),
    (Lang::RowHasKey, 2),
    (Lang::RowMapTypes, 2),
    (Lang::RowFilterKeys, 2),
    (Lang::RowRenameKeys, 2),
    (Lang::RowOverlay, 2),
    (Lang::SymbolAppend, 2),
    (Lang::SymbolUncons, 1),
    (Lang::SymbolCons, 2),
    (Lang::SymbolUpper, 1),
    (Lang::SymbolLower, 1),
    (Lang::SymbolCodePoint, 1),
    (Lang::SymbolSlice, 3),
    (Lang::SymbolSplit, 2),
    (Lang::ServicesHasName, 2),
    (Lang::ErrorsHasName, 2),
];

/// How many arguments the primitive `op` takes, if it is one.
pub fn primitive_arity(op: Lang) -> Option<usize> {
    PRIMITIVES
        .iter()
        .find_map(|&(lang, arity)| (lang == op).then_some(arity))
}

/// The version of the roles this compiler reads: their names, the package
/// that owns each, and their schemes. An official package names the version
/// it declares its roles for, `roles` in `[package]` of its manifest, and is
/// built in only with this one. A change to a role a provider declares bumps
/// it.
pub const ROLES_ABI: u32 = 1;

/// Roles the compiler reads together: a provider declares all of a family or
/// none of it.
const FAMILIES: [&[Lang]; 3] = [
    &[
        Lang::Into,
        Lang::IntoMethod,
        Lang::IntoIdentity,
        Lang::From,
        Lang::FromValue,
        Lang::TryInto,
    ],
    &[
        Lang::Generic,
        Lang::GenericSum,
        Lang::GenericCon,
        Lang::GenericField,
    ],
    &[Lang::Server, Lang::ServerFunction, Lang::ServerGuarded],
];

/// The lang items of a set of modules, indexed by [`Lang`], and the
/// services they mark `@sync`.
#[derive(Debug)]
pub struct Table {
    items: Vec<Option<Item>>,
    /// Grouped by module so head reduction skips ordinary constructors cheaply.
    row_operations: Vec<(String, Vec<(String, Lang)>)>,
    pub sync: Vec<Sync>,
    /// Why the modules cannot serve as the built-in ones: a role declared
    /// twice, by a package that does not own it, or only in part, or a role
    /// of the language that the language does not declare.
    pub problems: Vec<String>,
}

impl Table {
    /// The lang items the modules `sources` declare, as `(module, text)`,
    /// each a module of the language.
    pub fn of(sources: &[(&str, &str)]) -> Table {
        Self::provided(sources.iter().map(|&(module, text)| (None, module, text)))
    }

    /// The lang items the modules `sources` declare, as `(package, module,
    /// text)` with no package for a module of the language. A role counts
    /// only from the package that owns it, and once.
    pub fn provided<'s>(
        sources: impl IntoIterator<Item = (Option<&'s str>, &'s str, &'s str)>,
    ) -> Table {
        let mut table = Table {
            items: vec![None; Lang::ALL.len()],
            row_operations: Vec::new(),
            sync: Vec::new(),
            problems: Vec::new(),
        };
        for (package, module, text) in sources {
            // most modules declare none: only one that may is parsed
            if !may_declare(text) {
                continue;
            }
            let mut map = SourceMap::default();
            let file = map.add(format!("<builtin>/{module}.fl"), text);
            let parse = syntax::parse(text, file);
            table.sync.extend(sync_services(&parse.tree, text, module));
            for (lang, namespace, name) in declared(&parse.tree, text) {
                if lang.package() != package {
                    table.problems.push(format!(
                        "`{module}` of {} declares `@lang {}`, a role of {}",
                        owner(package),
                        lang.name(),
                        owner(lang.package())
                    ));
                    continue;
                }
                if let Some(old) = &table.items[lang as usize] {
                    let twice = format!(
                        "`@lang {}` is declared twice, in `{}` and `{module}`",
                        lang.name(),
                        old.module
                    );
                    table.problems.push(twice);
                    continue;
                }
                let name = name.unwrap_or_else(|| module.to_owned());
                table.items[lang as usize] = Some(Item {
                    label: format!("{module}.{name}"),
                    module: module.to_owned(),
                    namespace,
                    name,
                    package: package.map(str::to_owned),
                });
            }
        }
        for family in FAMILIES {
            let (declared, missing): (Vec<Lang>, Vec<Lang>) =
                family.iter().partition(|&&lang| table.find(lang).is_some());
            if let (Some(first), Some(gap)) = (declared.first(), missing.first()) {
                table.problems.push(format!(
                    "{} declares `@lang {}` without `@lang {}`",
                    owner(first.package()),
                    first.name(),
                    gap.name()
                ));
            }
        }
        for &lang in Lang::ALL {
            if lang.package().is_none() && table.find(lang).is_none() {
                (table.problems).push(format!("the language declares no `@lang {}`", lang.name()));
            }
        }
        for (role, _) in PRIMITIVES {
            if let Some(item) = &table.items[role as usize] {
                if let Some((_, ops)) = table
                    .row_operations
                    .iter_mut()
                    .find(|(module, _)| module == &item.module)
                {
                    ops.push((item.name.clone(), role));
                } else {
                    table
                        .row_operations
                        .push((item.module.clone(), vec![(item.name.clone(), role)]));
                }
            }
        }
        table
    }

    pub(crate) fn row_operation(&self, module: &str, name: &str) -> Option<Lang> {
        let (_, ops) = self
            .row_operations
            .iter()
            .find(|(owner, _)| owner == module)?;
        ops.iter()
            .find_map(|(item, role)| (item == name).then_some(*role))
    }

    /// The declaration of `lang`, if the modules declare it.
    pub fn find(&self, lang: Lang) -> Option<&Item> {
        self.items[lang as usize].as_ref()
    }

    /// The values among the lang items that `module` declares.
    pub fn values_of(&self, module: &str) -> impl Iterator<Item = &str> {
        (self.items.iter().flatten())
            .filter(move |item| item.namespace == Namespace::Value && item.module == module)
            .map(|item| item.name.as_str())
    }

    pub fn get(&self, lang: Lang) -> &Item {
        self.find(lang)
            .unwrap_or_else(|| panic!("no built-in module declares `@lang {}`", lang.name()))
    }
}

/// Who declares a role: the language, or the official package `package`.
fn owner(package: Option<&str>) -> String {
    package.map_or_else(
        || "the language".to_owned(),
        |package| format!("the package `{package}`"),
    )
}

/// Whether `text` may hold a `@lang` or a `@sync` attribute: an `@` whose
/// next word is one of them, however they are spaced, or one that no word
/// follows, which only parsing tells apart.
fn may_declare(text: &str) -> bool {
    text.match_indices('@').any(|(at, _)| {
        let rest = text[at + 1..].trim_start();
        let end = rest.find(|c: char| !(c.is_alphanumeric() || c == '_'));
        let word = end.map_or(rest, |end| &rest[..end]);
        word.is_empty() || word == "lang" || word == "sync"
    })
}

/// The lang items of the built-in modules.
pub fn table() -> &'static Table {
    static TABLE: PerWorld<Table> = PerWorld::new();
    #[cfg(test)]
    if let Some(table) = OVERRIDE.with(Cell::get) {
        return table;
    }
    TABLE.get_or_init(|| {
        let sources = (super::builtin_sources().iter())
            .map(|&(module, text)| (super::implicit_package_of(module), module, text));
        let (table, elapsed) = timed(|| Table::provided(sources));
        debug!(?elapsed, micros = micros(elapsed), "lang items found");
        table
    })
}

#[cfg(test)]
thread_local! {
    static OVERRIDE: Cell<Option<&'static Table>> = const { Cell::new(None) };
}

/// Runs `f` with the lang items of `table` instead of the built-in ones, on
/// this thread.
#[cfg(test)]
pub fn with_table<R>(table: Table, f: impl FnOnce() -> R) -> R {
    let table: &'static Table = Box::leak(Box::new(table));
    let old = OVERRIDE.with(|o| o.replace(Some(table)));
    let out = f();
    OVERRIDE.with(|o| o.set(old));
    out
}

/// Why the built-in modules of this world cannot serve this compiler: what
/// their roles do not fit.
pub fn problems() -> &'static [String] {
    &table().problems
}

/// The declaration of `lang` among the built-in modules.
pub fn item(lang: Lang) -> &'static Item {
    table().get(lang)
}

/// The module that declares `lang`, if a built-in module does.
pub fn module_of(lang: Lang) -> Option<&'static str> {
    table().find(lang).map(|item| item.module.as_str())
}

/// `module.name` of `lang`, as a service row spells it, if the modules
/// declare it.
pub fn label(lang: Lang) -> Option<&'static str> {
    table().find(lang).map(|item| item.label.as_str())
}

/// The services of `Host.Live`: those a runner provides at the root, so a
/// row that lacks one may safely gain it, and an entry without a runner
/// gets those its `main` names.
pub const HOST_SERVICES: [&str; 6] = [
    "Host.Console",
    "Host.Clock",
    "Host.Random",
    "Host.Environment",
    "Host.Arguments",
    "Host.Process",
];

/// Whether the service `name` is one of [`HOST_SERVICES`].
pub fn is_host_service(name: &str) -> bool {
    HOST_SERVICES.contains(&name)
}

/// The module whose names every module sees unqualified.
pub fn prelude() -> &'static str {
    &item(Lang::Prelude).module
}

/// Whether `module.name` is the lang item `lang`; nothing is an item the
/// built-in modules leave out.
pub fn is(lang: Lang, module: &str, name: &str) -> bool {
    table().find(lang).is_some_and(|item| item.is(module, name))
}

/// The services of `module` an attribute `@sync` or `@sync reader` stands
/// before.
fn sync_services(tree: &Node, text: &str, module: &str) -> Vec<Sync> {
    sync_services_in(tree.nodes(), text, module)
}

/// The services among `decls` of `module` an attribute `@sync` or
/// `@sync reader` stands before.
pub(super) fn sync_services_in<'a>(
    decls: impl IntoIterator<Item = &'a Node>,
    text: &str,
    module: &str,
) -> Vec<Sync> {
    let mut out = Vec::new();
    let mut pending = None;
    for child in decls {
        if child.kind == K::Attribute {
            if let Some(parts) = attr_parts(child, text)
                && !parts.namespaced
                && parts.name == "sync"
            {
                let reader = child
                    .child_tokens()
                    .find(|t| t.start >= parts.name_end)
                    .is_some_and(|w| w.kind == K::Ident && w.text(text) == "reader");
                pending = Some(reader);
            }
            continue;
        }
        if let Some(reader) = pending.take()
            && child.kind == K::ServiceDecl
            && let Some(name) = first(child, K::Con, text)
        {
            out.push(Sync {
                label: format!("{module}.{name}"),
                module: module.to_owned(),
                name,
                reader,
            });
        }
    }
    out
}

/// The `@lang` attributes of a module with the names they mark: `None` for
/// the module itself, an attribute before its header.
pub fn declared(tree: &Node, text: &str) -> Vec<(Lang, Namespace, Option<String>)> {
    let mut found = Vec::new();
    collect(tree, text, &mut found);
    found
}

fn has_effect_annotation(node: &Node) -> bool {
    node.kind == K::EffectAnnot || node.nodes().any(has_effect_annotation)
}

fn collect(node: &Node, text: &str, found: &mut Vec<(Lang, Namespace, Option<String>)>) {
    let mut pending: Option<Lang> = None;
    let mut specialization = None;
    for child in node.nodes() {
        match child.kind {
            // `@derive` beside `@lang` marks the same declaration
            K::Attribute => {
                pending = lang_of(child, text).or(pending);
                specialization = specialize_mode(child, text).or(specialization);
            }
            K::Members => collect(child, text, found),
            K::TypeDecl | K::KindDecl => {
                let namespace = if child.kind == K::KindDecl {
                    Namespace::Type
                } else {
                    Namespace::Constructor
                };
                for variant in child.nodes().filter(|n| n.kind == K::Variant) {
                    if let Some(lang) = variant
                        .nodes()
                        .filter(|n| n.kind == K::Attribute)
                        .find_map(|a| lang_of(a, text))
                    {
                        let name = first(variant, K::Con, text);
                        found.push((lang, namespace, name));
                    }
                }
            }
            _ => {}
        }
        if child.kind == K::Attribute {
            continue;
        }
        if let Some(lang) = pending.take() {
            let (lang, namespace, mut name) = marked(lang, child, text);
            // These roles denote the direct-call version of the unified
            // function, including when its body is generated automatically.
            let mode = specialization.or_else(|| {
                (matches!(
                    lang,
                    Lang::OptionBind | Lang::ResultBind | Lang::ListFilter | Lang::ListFilterMap
                ) && child.kind == K::Signature
                    && has_effect_annotation(child))
                .then_some(SpecializeMode::Pure)
            });
            if let (Some(mode), Some(owner)) = (mode, &name) {
                name = Some(fresh_name(owner, mode, |_| false));
            }
            found.push((lang, namespace, name));
        }
        specialization = None;
        if matches!(child.kind, K::ClassDecl | K::ServiceDecl) {
            collect(child, text, found);
        }
    }
}

/// The lang item `lang` marks on `decl`.
fn marked(lang: Lang, decl: &Node, text: &str) -> (Lang, Namespace, Option<String>) {
    match decl.kind {
        K::ModuleHeader => (lang, Namespace::Type, None),
        K::TypeDecl | K::KindDecl | K::ErrorDecl | K::ClassDecl | K::ServiceDecl => {
            (lang, Namespace::Type, first(decl, K::Con, text))
        }
        _ => (lang, Namespace::Value, first(decl, K::Ident, text)),
    }
}

/// The text of the first token of `kind` right under `node`.
fn first(node: &Node, kind: K, text: &str) -> Option<String> {
    node.child_tokens()
        .find(|t| t.kind == kind)
        .map(|t| t.text(text).to_owned())
}

/// The attributes of `tree`, at any depth.
pub fn attributes(tree: &Node) -> Vec<&Node> {
    let mut found = Vec::new();
    let mut stack = vec![tree];
    while let Some(node) = stack.pop() {
        for child in node.nodes() {
            if child.kind == K::Attribute {
                found.push(child);
            } else {
                stack.push(child);
            }
        }
    }
    found
}

/// The lang item an attribute names, if it is `@lang item`.
pub fn lang_of(attribute: &Node, text: &str) -> Option<Lang> {
    let parts = attr_parts(attribute, text)?;
    if parts.namespaced || parts.name != "lang" {
        return None;
    }
    let args: Vec<(K, &str)> = attribute
        .child_tokens()
        .filter(|t| t.start >= parts.name_end)
        .map(|t| (t.kind, t.text(text)))
        .collect();
    match args[..] {
        [(K::Ident, item)] => Lang::from_name(item),
        _ => None,
    }
}

#[cfg(test)]
#[path = "lang_tests.rs"]
mod tests;
