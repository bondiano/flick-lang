//! Component entry points can be invoked without the native driver.
//! Recompute the request from reached operations in both check and generate.

use std::collections::BTreeMap;
#[cfg(not(target_arch = "wasm32"))]
use std::collections::BTreeSet;

#[cfg(not(target_arch = "wasm32"))]
use crate::Capability;
use crate::{BuildRequest, Diagnostic, ModuleRole, Severity, Span};
use flick_ir::{
    ARENA_MODULE, Module, ModuleRef, ModuleView, Program, ProgramView, STORAGE_CAPABILITY_VERSION,
    Span as Site,
};

fn roots<'a>(
    request: &'a BuildRequest,
    lang: &'a [flick_ir::LangItem],
) -> impl Iterator<Item = &'a str> {
    lang.iter()
        .map(|lang| lang.module.as_str())
        .chain(
            request
                .modules
                .iter()
                .filter(|m| m.role == ModuleRole::Own)
                .map(|m| m.name.as_str()),
        )
        .chain(request.entries.iter().map(|e| e.symbol.module.as_str()))
        .chain(request.exports.iter().map(|e| e.symbol.module.as_str()))
        .chain(request.test_roots.iter().map(|root| root.module.as_str()))
        .chain(
            request
                .root_handlers
                .iter()
                .flat_map(|root| [root.handler.module.as_str(), root.service.module.as_str()]),
        )
}

fn reached_views<'a>(
    request: &BuildRequest,
    program: &'a ProgramView<'a>,
) -> Vec<&'a ModuleView<'a>> {
    program.reached_views(roots(request, &program.lang))
}

fn own_modules(request: &BuildRequest) -> impl Iterator<Item = &str> {
    (request.modules.iter())
        .filter(|m| m.role == ModuleRole::Own)
        .map(|m| m.name.as_str())
}

/// The items the request starts from: the lang items, and the entries,
/// exports, test roots and root handlers it names.
fn item_roots<'a>(
    request: &'a BuildRequest,
    lang: &'a [flick_ir::LangItem],
) -> impl Iterator<Item = (&'a str, &'a str)> {
    let symbol = |s: &'a crate::Symbol| (s.module.as_str(), s.name.as_str());
    (lang.iter().map(|l| (l.module.as_str(), l.name.as_str())))
        .chain(request.entries.iter().map(move |e| symbol(&e.symbol)))
        .chain(request.exports.iter().map(move |e| symbol(&e.symbol)))
        .chain(request.test_roots.iter().map(symbol))
        .chain(
            (request.root_handlers.iter())
                .flat_map(move |root| [symbol(&root.handler), symbol(&root.service)]),
        )
}

/// The items of `program` the request runs, module by module, as
/// [`Program::reached_items_from`] gives them.
fn reached_items(request: &BuildRequest, program: &Program) -> Vec<Vec<bool>> {
    let modules: Vec<_> = program.modules.iter().collect();
    let roots = item_roots(request, &program.lang);
    Program::reached_items_from(&modules, own_modules(request), roots)
}

/// Like `Program::storage_requirements`, including the explicit entry points
/// and service handlers of this backend request: only the items the request
/// runs count. Keep the first use site.
pub fn storage_requirements(
    request: &BuildRequest,
    program: &Program,
) -> BTreeMap<&'static str, Site> {
    storage_requirements_view(request, &program.as_view())
}

/// Same storage requirement scan as [`storage_requirements`], directly over a
/// borrowed [`ProgramView`] with per-module span remapping.
pub fn storage_requirements_view(
    request: &BuildRequest,
    program: &ProgramView<'_>,
) -> BTreeMap<&'static str, Site> {
    let mut requirements = BTreeMap::new();
    let roots = item_roots(request, &program.lang);
    let reached = program.reached_items_from(own_modules(request), roots);
    for (view, items) in program.modules.iter().zip(reached) {
        if !view.module.demands_storage() {
            continue;
        }
        (view.module.read()).each_storage_requirement_in(&items, |name, site| {
            requirements
                .entry(name)
                .or_insert_with(|| view.files.map_span(site));
        });
    }
    requirements
}

/// The arena locations the reached modules name, keeping the first use
/// site. Only witnesses of the built-in `Arena` module count.
pub fn location_requirements_view(
    request: &BuildRequest,
    program: &ProgramView<'_>,
) -> BTreeMap<&'static str, Site> {
    let mut requirements = BTreeMap::new();
    let builtin = |view: &ModuleView<'_>| view.builtin && view.module.name() == ARENA_MODULE;
    if !program.modules.iter().any(builtin) {
        return requirements;
    }
    let names_none = |module: ModuleRef<'_>| {
        let globals = module.facts().map(|facts| &facts.globals);
        globals.is_some_and(|globals| globals.iter().all(|(module, _)| module != ARENA_MODULE))
    };
    for view in reached_views(request, program) {
        if names_none(view.module) {
            continue;
        }
        view.module.read().each_location_requirement(|name, site| {
            requirements
                .entry(name)
                .or_insert_with(|| view.files.map_span(site));
        });
    }
    requirements
}

fn declared(request: &BuildRequest, name: &str) -> bool {
    request
        .target
        .required_capabilities
        .iter()
        .any(|cap| cap.name == name && cap.version == STORAGE_CAPABILITY_VERSION)
}

pub(crate) fn undeclared_view(request: &BuildRequest, program: &ProgramView<'_>) -> Option<String> {
    for (name, span) in storage_requirements_view(request, program) {
        if !declared(request, name) {
            return Some(format!(
                "IR uses undeclared storage capability `{name}` at {}:{}..{}",
                span.file.index(),
                span.start,
                span.end
            ));
        }
    }
    None
}

fn unsupported(name: &str, site: Option<Site>) -> Vec<Diagnostic> {
    vec![Diagnostic {
        code: "P012".into(),
        severity: Severity::Error,
        message: format!("unsupported or undeclared storage capability `{name}`"),
        span: site.map(|span| Span {
            file: span.file.index(),
            start: span.start,
            end: span.end,
        }),
        notes: Vec::new(),
    }]
}

/// Validate the private instruction subset implemented by a component.
/// Device, placement and allocation requests are never inferred from ordinary
/// local storage. An advertised class does not authorize an arbitrary operation.
pub fn check_storage(
    request: &BuildRequest,
    program: &Program,
    supported: &[&str],
) -> Result<(), Vec<Diagnostic>> {
    check_items(
        request,
        program,
        &reached_items(request, program),
        supported,
    )
}

/// [`check_storage`] of a unit, whose request does not tell which of its
/// items the program runs: all of them count.
pub fn check_unit_storage(
    request: &BuildRequest,
    program: &Program,
    supported: &[&str],
) -> Result<(), Vec<Diagnostic>> {
    check_items(
        request,
        program,
        &all_items(program.modules.iter()),
        supported,
    )
}

fn all_items<'a>(modules: impl Iterator<Item = &'a Module>) -> Vec<Vec<bool>> {
    modules.map(|m| vec![true; m.items.len()]).collect()
}

/// The capabilities [`check_unit_storage`] demands of the request for `module`.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn unit_capabilities(module: ModuleRef<'_>) -> Vec<Capability> {
    if !module.demands_storage() {
        return Vec::new();
    }
    let module = module.read();
    let mut names = BTreeSet::new();
    let items = vec![true; module.items.len()];
    module.each_storage_requirement_in(&items, |name, _| {
        names.insert(name);
    });
    let capability = |name: &str| Capability {
        name: name.into(),
        version: STORAGE_CAPABILITY_VERSION.into(),
    };
    names.into_iter().map(capability).collect()
}

fn check_items(
    request: &BuildRequest,
    program: &Program,
    items: &[Vec<bool>],
    supported: &[&str],
) -> Result<(), Vec<Diagnostic>> {
    for (module, items) in program.modules.iter().zip(items) {
        let mut missing = None;
        module.each_storage_requirement_in(items, |name, span| {
            if !declared(request, name) || !supported.contains(&name) {
                missing.get_or_insert((name, span));
            }
        });
        module.each_unsupported_private_storage_in(items, |name, span| {
            if !(name == flick_ir::HOST_STACK_CAPABILITY && supported.contains(&name)) {
                missing.get_or_insert((name, span));
            }
        });
        if let Some((name, span)) = missing {
            return Err(unsupported(name, Some(span)));
        }
    }
    // A caller can also omit an instruction while retaining its requirement
    // in the header, or supply two different versions of the same capability.
    for cap in &request.target.required_capabilities {
        if (cap.name.starts_with("storage.")
            || cap.name.starts_with("memory.")
            || cap.name.starts_with("ownership."))
            && (!supported.contains(&cap.name.as_str())
                || cap.version != STORAGE_CAPABILITY_VERSION)
        {
            return Err(unsupported(&cap.name, None));
        }
    }
    Ok(())
}
