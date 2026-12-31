//! What a module says of itself before its declarations: its name, what it
//! exposes and what it imports.
//!
//! The parts that serde skips are of modules a later process parses again,
//! see [`ModuleSyntax::is_only_names`], or come from the run.

use std::sync::Arc;

use serde::{Deserialize, Serialize};

use crate::source::{FileId, Span};
use crate::syntax::cst::Node;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModuleSyntax {
    pub header: Option<Header>,
    pub imports: Vec<Import>,
    /// Imports written inside inline module bodies, used for dependency
    /// loading and cache invalidation, not the enclosing module's scope.
    pub inline_imports: Vec<Import>,
    /// Named parameterized module applications declared by this file.
    #[serde(skip)]
    pub applications: Vec<ModuleApplication>,
    /// The heads of std's plugin its imports expose that a block of it
    /// writes as only an import lets it, without `{`: `cli Main`.
    pub bodiless: Vec<String>,
    /// `tests` at the head of its first top-level `suite` or `test` block:
    /// the blocks declare the module's `tests`, which it exports unnamed.
    pub tests: Option<Item>,
    /// The imports the module does not write: `Std.Prelude` with
    /// `exposing (..)` in a project that declares `std`. Its names stand
    /// below those of the written imports, and no rule of written imports,
    /// unused or clashing, applies to it.
    #[serde(skip)]
    pub implicit: Vec<Import>,
    /// The official packages whose built-in modules it may import: those
    /// its manifest declares, with those they use, or the host's. `None`,
    /// all of them: a built-in module, or a file checked on its own.
    #[serde(skip)]
    pub packages: Option<Vec<&'static str>>,
    /// The module paths its imports write whose ids are others.
    #[serde(skip)]
    pub ids: Ids,
}

/// Module paths as a source writes them, each with the id of its module.
pub type Ids = Arc<[(String, String)]>;

impl ModuleSyntax {
    /// Whether it holds no part of the tree: only names and their places.
    #[cfg(feature = "native-project")]
    pub(crate) fn is_only_names(&self) -> bool {
        self.applications.is_empty()
            && self.header.as_ref().is_none_or(|header| {
                header.parameter_groups.is_empty()
                    && header.parameters.is_empty()
                    && header.result.is_none()
                    && header.body.is_none()
                    && header.materialized_body.is_none()
            })
    }

    /// Moves all it names to `file`.
    #[cfg(feature = "native-project")]
    pub(crate) fn place_in(&mut self, file: FileId) {
        fn each(items: &mut [Item], file: FileId) {
            for item in items {
                item.span.file = file;
            }
        }
        if let Some(header) = &mut self.header {
            header.span.file = file;
            let spans = (header.when.iter_mut()).chain(&mut header.modules);
            for (_, span) in spans {
                span.file = file;
            }
            each(header.exposing.as_deref_mut().unwrap_or_default(), file);
        }
        for import in (self.imports.iter_mut()).chain(&mut self.inline_imports) {
            import.span.file = file;
            each(&mut import.exposing, file);
            each(&mut import.plugins, file);
        }
        each(self.tests.as_mut_slice(), file);
    }

    /// Imports `module` with `exposing (..)` among the imports the module
    /// does not write, at its header.
    pub fn import_implicitly(&mut self, module: &str, file: FileId) {
        let span = (self.header.as_ref()).map_or(Span::new(file, 0, 0), |h| h.span);
        self.implicit.push(Import {
            module: module.to_owned(),
            span,
            alias: None,
            exposing: vec![Item {
                kind: ItemKind::All,
                name: String::new(),
                span,
            }],
            plugins: Vec::new(),
        });
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Header {
    pub name: String,
    pub private: bool,
    /// Span of the module path.
    pub span: Span,
    /// `@when "<cond>"` condition before the module header, with the span of
    /// its string literal.
    pub when: Option<(String, Span)>,
    /// `None` without `exposing`: the module exports nothing.
    pub exposing: Option<Vec<Item>>,
    /// The paths of `module M` in `exposing`, each with its span: imported
    /// modules the module's importers reach by their qualifiers.
    pub modules: Vec<(String, Span)>,
    /// Static module parameters of a parameterized source file.
    #[serde(skip)]
    pub parameters: Vec<ModuleParam>,
    #[serde(skip)]
    pub result: Option<Node>,
    #[serde(skip)]
    pub parameter_groups: Vec<usize>,
    /// An expression-bodied file parameterized; structure bodies remain top-level declarations.
    #[serde(skip)]
    pub body: Option<Node>,
    /// Concrete value selected by elaborating an expression-bodied module.
    #[serde(skip)]
    pub materialized_body: Option<String>,
}

#[derive(Debug, Clone)]
pub struct ModuleParam {
    pub name: String,
    pub span: Span,
    pub signature: Node,
}

#[derive(Debug, Clone)]
pub struct ModuleApplication {
    pub expression: Node,
    pub annotation: Option<Node>,
    pub name: String,
    pub template: String,
    pub template_span: Span,
    pub arguments: Vec<String>,
    pub argument_spans: Vec<Span>,
    pub span: Span,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Import {
    pub module: String,
    /// Span of the module path.
    pub span: Span,
    pub alias: Option<String>,
    pub exposing: Vec<Item>,
    /// The heads of plugin blocks it exposes, `plugin head`, each with the
    /// span of its item.
    pub plugins: Vec<Item>,
}

impl ModuleSyntax {
    /// The items of its `exposing`, then `tests` when its blocks declared it,
    /// which `flick test` finds by the export.
    pub fn exported(&self, declared: impl Fn(&str) -> bool) -> impl Iterator<Item = &Item> {
        let header = self.header.as_ref();
        let items = header
            .and_then(|h| h.exposing.as_deref())
            .unwrap_or_default();
        items
            .iter()
            .chain(self.tests.iter().filter(move |i| declared(&i.name)))
    }

    /// The heads of plugin blocks its imports expose.
    pub fn heads(&self) -> Arc<[String]> {
        (self.imports.iter())
            .flat_map(|i| i.plugins.iter().map(|p| p.name.clone()))
            .collect()
    }

    /// The modules its imports name only by an alias, each with it: where
    /// generated code, which names a module by its path, says the alias.
    pub fn aliases(&self) -> Vec<(String, String)> {
        let imports = &self.imports;
        (imports.iter().chain(&self.implicit))
            .filter(|i| !(imports.iter()).any(|j| j.module == i.module && j.alias.is_none()))
            .filter_map(|i| Some((i.module.clone(), i.alias.clone()?)))
            .collect()
    }
}

impl Import {
    /// The prefix of qualified names: the alias, else the module path.
    pub fn qualifier(&self) -> &str {
        self.alias.as_deref().unwrap_or(&self.module)
    }
}

/// One entry of an `exposing (…)` list.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Item {
    pub kind: ItemKind,
    /// Empty for `..`.
    pub name: String,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ItemKind {
    /// `name`
    Value,
    /// `Type`, or a constructor
    Con,
    /// `Type(..)`
    ConAll,
    /// `..`
    All,
}
