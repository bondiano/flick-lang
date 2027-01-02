//! Module assembly, generator setup, document printing, and re-export emission.

#[cfg(feature = "component")]
use std::collections::BTreeMap;
use std::collections::{BTreeSet, HashMap, HashSet};
#[cfg(feature = "component")]
use std::fmt::Write as _;
#[cfg(any(feature = "component", not(target_arch = "wasm32")))]
use std::mem;
use std::slice;

#[cfg(feature = "release-opt")]
use flick_backend_support::ownership::ModuleOwnershipPlan;
use flick_ir::Namespace;
#[cfg(feature = "source-maps")]
use flick_ir::Span;
#[cfg(feature = "source-maps")]
use flick_pretty::Position;
use flick_pretty::{Document, DocumentArena, docvec};

#[cfg(feature = "component")]
use super::ModuleFormat;
use super::doc::{WIDTH, lines};
use super::exports::sync_exports;
use super::{Gen, Options, Output, adapter, group, items, kernel, names, relative};
#[cfg(feature = "release-opt")]
use super::{foreign, layout, release, unbox_option};
use crate::codegen::exports::reexports;
use crate::ir::{Item, ItemKind, Module};

pub(super) fn js_at_inner(
    module: &Module,
    options: &Options,
    physical: &str,
    location: &dyn Fn(&str, &str) -> Option<String>,
    #[cfg(feature = "component")] format: ModuleFormat,
) -> Output {
    let arena = DocumentArena::new();
    let a = &arena;
    #[cfg(feature = "component")]
    let mut g = Gen::new(module, options, a, format);
    #[cfg(not(feature = "component"))]
    let mut g = Gen::new(module, options, a);
    g.physical = physical;
    g.location = location;
    if !options.rt {
        g.sync_exports = sync_exports(&module.exports);
        // the wrapper of a Sync export is the runtime's
        g.runtime |= !g.sync_exports.is_empty();
    }
    #[cfg(any(feature = "component", not(target_arch = "wasm32")))]
    let mut typed = options
        .typescript
        .and_then(|modules| modules.get(physical))
        .cloned();
    #[cfg(any(feature = "component", not(target_arch = "wasm32")))]
    if let Some(typed) = &mut typed {
        g.annotations = mem::take(&mut typed.annotations);
    }
    let body = g.items(&module.items);
    let mut header = Vec::new();
    #[cfg(any(feature = "component", not(target_arch = "wasm32")))]
    if let Some(typed) = &typed
        && !typed.imports.is_empty()
    {
        header.push(text(a, &typed.imports));
    }
    let here = options.path(physical);
    header.extend(g.imports_of(&here));
    let mut sections = Vec::new();
    if !header.is_empty() {
        sections.push(lines(a, header));
    }
    for preamble in &module.preambles {
        if !preamble.code.trim().is_empty() {
            sections.push(raw_lines(a, &preamble.code));
        }
    }
    #[cfg(any(feature = "component", not(target_arch = "wasm32")))]
    sections.extend(
        typed
            .iter()
            .flat_map(|t| &t.declarations)
            .map(|d| text(a, d)),
    );
    for (alias, code) in &g.inline_foreign {
        let annot = if options.typescript() { ": any" } else { "" };
        sections.push(docvec![
            a,
            "const ",
            a.alloc_str(alias),
            annot,
            " = (",
            a.line(),
            raw_lines(a, code),
            a.line(),
            ");"
        ]);
    }
    #[cfg(feature = "release-opt")]
    sections.extend(g.eq_defs.iter().chain(&g.dict_defs).map(|s| s.doc));
    sections.extend(body);
    sections.extend(g.pending_op_defs.iter().chain(&g.stage_defs).map(|s| s.doc));
    let mut code = a.join(sections, a.lines(2));
    // a module exposing what it imports: JS consumers find it here too
    let mut barrel = Vec::new();
    if physical == module.name && !options.builtins.contains(&module.name.as_str()) {
        #[cfg(feature = "component")]
        let (lines, modules) = module_reexports(module, options, &here, format);
        #[cfg(not(feature = "component"))]
        let (lines, modules) = module_reexports(module, options, &here);
        if !lines.is_empty() {
            code = docvec![a, code, a.line(), text(a, &lines)];
        }
        barrel = modules;
    }
    let mut output = print(
        docvec![a, code, a.line()],
        // Release preserves its compact list layout; debug is laid out for reading.
        if options.release { usize::MAX } else { WIDTH },
        #[cfg(feature = "source-maps")]
        &g.spans,
        #[cfg(feature = "source-maps")]
        &g.names,
    );
    output.imports = g.imports.into_iter().collect();
    #[cfg(any(feature = "component", not(target_arch = "wasm32")))]
    output
        .imports
        .extend(typed.into_iter().flat_map(|t| t.modules));
    output.imports.extend(barrel);
    output
}

/// Lines of text another part of the compiler wrote, without the newline
/// that ends them.
fn text<'d>(a: &'d DocumentArena<'d>, lines: &str) -> Document<'d> {
    a.text(a.alloc_str(lines.trim_end_matches('\n')))
}

fn module_reexports(
    module: &Module,
    options: &Options,
    here: &str,
    #[cfg(feature = "component")] format: ModuleFormat,
) -> (String, Vec<String>) {
    #[cfg(feature = "component")]
    if format != ModuleFormat::Esm {
        return module_reexports_non_esm(module, options, here, format);
    }
    let path = |m: &str| relative(here, &options.path(m));
    let entities: Vec<(&str, Namespace, &str)> = (module.exports.reexports.iter())
        .filter(|r| {
            r.namespace != Namespace::Type || reexported_type_declared(options, &r.module, &r.name)
        })
        .map(|r| (r.module.as_str(), r.namespace, r.name.as_str()))
        .collect();
    reexports(&entities, &path)
}

fn reexported_type_declared(options: &Options, module: &str, name: &str) -> bool {
    #[cfg(any(feature = "component", not(target_arch = "wasm32")))]
    {
        let Some(modules) = options.typescript else {
            return false;
        };
        let Some(typed) = modules.get(module) else {
            return true;
        };
        typed.declarations.iter().any(|decl| {
            decl.lines().any(|line| {
                let rest = line
                    .strip_prefix("export type ")
                    .or_else(|| line.strip_prefix("export interface "));
                rest.and_then(|s| s.strip_prefix(name))
                    .is_some_and(|after| after.starts_with([' ', '<', '=', '{']))
            })
        })
    }
    #[cfg(not(any(feature = "component", not(target_arch = "wasm32"))))]
    {
        let _ = (options, module, name);
        false
    }
}

#[cfg(feature = "component")]
fn module_reexports_non_esm(
    module: &Module,
    options: &Options,
    here: &str,
    format: ModuleFormat,
) -> (String, Vec<String>) {
    let target = if format == ModuleFormat::Cjs {
        "exports"
    } else {
        "$exp"
    };
    let req = if format == ModuleFormat::Cjs {
        "require"
    } else {
        "$req"
    };
    let mut by_mod: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    for r in &module.exports.reexports {
        if r.namespace == Namespace::Type {
            continue;
        }
        by_mod
            .entry(r.module.as_str())
            .or_default()
            .push(names::ident(&r.name));
    }
    let mut out = String::new();
    let mut modules = Vec::new();
    for (i, (m, ids)) in by_mod.into_iter().enumerate() {
        let spec = if format == ModuleFormat::Cjs {
            relative(here, &options.path(m))
        } else {
            m.to_owned()
        };
        let _ = writeln!(out, "const $re{i} = {req}({});", names::string(&spec));
        for id in ids {
            let _ = writeln!(out, "{target}.{id} = $re{i}.{id};");
        }
        modules.push(m.to_owned());
    }
    (out, modules)
}

/// Multi-line raw foreign code emitted line-by-line via `a.line()` so source
/// map line numbers stay exact without adding indentation.
fn raw_lines<'d>(a: &'d DocumentArena<'d>, code: &str) -> Document<'d> {
    let trimmed = code.trim_end_matches('\n');
    let lines = trimmed.split('\n').map(|line| a.text(a.alloc_str(line)));
    a.join(lines, a.line()).set_nesting(a, 0)
}

impl<'a, 'd> Gen<'a, 'd> {
    #[allow(clippy::too_many_lines)]
    fn new(
        module: &'a Module,
        options: &'a Options<'a>,
        a: &'d DocumentArena<'d>,
        #[cfg(feature = "component")] format: ModuleFormat,
    ) -> Self {
        let calls = kernel::calls(options.rt);
        let groups = group::groups(&module.name, &module.items, calls);
        let grouped = group::grouped(&module.name, &module.items, &groups, calls);
        #[cfg(feature = "release-opt")]
        let layouts = if options.release {
            layout::of_module(module, options)
        } else {
            HashMap::new()
        };
        Gen {
            a,
            module: &module.name,
            physical: &module.name,
            location: &|_, _| None,
            optimize: None,
            options,
            #[cfg(feature = "component")]
            format,
            labels: &module.labels,
            #[cfg(feature = "source-maps")]
            names: HashMap::new(),
            imports: BTreeSet::new(),
            foreign: Vec::new(),
            inline_foreign: Vec::new(),
            runtime: false,
            effect: false,
            kernel: options.rt,
            temps: 0,
            givens: Vec::new(),
            #[cfg(feature = "source-maps")]
            spans: Vec::new(),
            buf: Vec::new(),
            generator: false,
            sync: false,
            limit: None,
            collector: None,
            owner: None,
            tail: None,
            groups,
            grouped,
            views: HashMap::new(),
            vars: HashSet::new(),
            rests: HashMap::new(),
            #[cfg(any(feature = "component", not(target_arch = "wasm32")))]
            annotations: HashMap::new(),
            sync_exports: HashMap::new(),
            #[cfg(feature = "release-opt")]
            workers: if options.release {
                let exported = |name: &str| {
                    #[cfg(any(feature = "component", not(target_arch = "wasm32")))]
                    let is_host = module.exports.host.iter().any(|h| h.name == name);
                    #[cfg(not(any(feature = "component", not(target_arch = "wasm32"))))]
                    let is_host = false;
                    module.exports.values.iter().any(|v| v.name == name)
                        || is_host
                        || module
                            .initialization
                            .prefixes
                            .iter()
                            .any(|p| p.bindings.iter().any(|n| n == name))
                };
                let exported_shape = |name: &str| {
                    options
                        .worker(&module.name, name)
                        .map(|w| (w.dicts, w.arity))
                };
                release::workers(
                    &module.name,
                    &module.items,
                    &|name| layouts.contains_key(name),
                    &exported,
                    &exported_shape,
                )
            } else {
                HashMap::new()
            },
            #[cfg(feature = "release-opt")]
            layouts,
            #[cfg(feature = "release-opt")]
            layout: None,
            aliases: HashMap::new(),
            constructors: module
                .items
                .iter()
                .filter_map(|item| match &item.kind {
                    ItemKind::Constructor(c) => Some(names::ident(&c.name)),
                    _ => None,
                })
                .collect(),
            #[cfg(feature = "release-opt")]
            direct_foreigns: if options.release && !options.typescript() {
                foreign::plain_foreigns(&module.items, &module.name, options)
            } else {
                HashMap::new()
            },
            #[cfg(feature = "release-opt")]
            callback_foreigns: if options.release && !options.typescript() {
                foreign::plain_callback_foreigns(&module.items, &module.name, options)
            } else {
                HashMap::new()
            },
            #[cfg(feature = "release-opt")]
            direct: if options.release {
                direct_for_module(module, options)
            } else {
                HashMap::new()
            },
            has_local_missing_adapter: options.rt
                && !options.effect_bridge.available()
                && module.items.iter().any(|item| {
                    matches!(&item.kind, ItemKind::Foreign(f) if adapter::foreign_missing_message(&module.name, f, options.resolved).is_some())
                }),
            local_adapter_stubs: if options.adapter_stubs.is_none() {
                adapter::collect_adapter_stubs(
                    slice::from_ref(module),
                    options.resolved,
                    options.rt,
                    options.effect_bridge,
                )
            } else {
                HashMap::new()
            },
            #[cfg(feature = "release-opt")]
            module_types: module
                .types
                .iter()
                .map(|decl| (decl.name.as_str(), decl))
                .collect(),
            #[cfg(feature = "release-opt")]
            eq_helpers: HashMap::new(),
            #[cfg(feature = "release-opt")]
            eq_defs: Vec::new(),
            #[cfg(feature = "release-opt")]
            dict_helpers: HashMap::new(),
            #[cfg(feature = "release-opt")]
            method_helpers: HashMap::new(),
            #[cfg(feature = "release-opt")]
            dict_defs: Vec::new(),
            op_helpers: HashMap::new(),
            pending_op_defs: Vec::new(),
            emitted_items: HashSet::new(),
            fn_depth: 0,
            stage_defs: Vec::new(),
            #[cfg(feature = "release-opt")]
            unboxed_option_lists: HashSet::new(),
            #[cfg(feature = "release-opt")]
            unboxed_options: HashSet::new(),
            #[cfg(feature = "release-opt")]
            local_uncurried: HashMap::new(),
            #[cfg(feature = "release-opt")]
            hoisted_somes: unbox_option::collect_hoisted_somes(&module.items, options.lang),
            #[cfg(feature = "release-opt")]
            ownership_plan: if options.release {
                ModuleOwnershipPlan::for_module(module, &|_, _| None)
            } else {
                ModuleOwnershipPlan::empty()
            },
            direct_loops: Vec::new(),
            switch_depth: 0,
        }
    }
}

/// The module's code, printed once, with the position of each source
/// cursor as a mapping: the span and Flick name of its mark.
fn print(
    code: Document<'_>,
    width: usize,
    #[cfg(feature = "source-maps")] spans: &[Span],
    #[cfg(feature = "source-maps")] names: &HashMap<usize, String>,
) -> Output {
    let mut out = String::new();
    #[cfg(feature = "source-maps")]
    {
        let mut mappings = Vec::new();
        let mut observe = |mark: usize, at: Position| {
            mappings.push((
                u32::try_from(at.line).unwrap_or(u32::MAX),
                u32::try_from(at.utf16_column).unwrap_or(u32::MAX),
                spans[mark],
                names.get(&mark).cloned(),
            ));
        };
        // writing into a `String` cannot fail
        let _ = code.pretty_print_observed(width, &mut out, &mut observe);
        Output {
            code: out,
            mappings,
            imports: Vec::new(),
        }
    }
    #[cfg(not(feature = "source-maps"))]
    {
        let _ = code.pretty_print(width, &mut out);
        Output {
            code: out,
            imports: Vec::new(),
        }
    }
}

/// Direct-method constants for `module`, preserving every method that
/// importers recorded from reference IR before built-in optimization (#1069).
#[cfg(feature = "release-opt")]
fn direct_for_module(module: &Module, options: &Options<'_>) -> HashMap<(String, String), String> {
    let mut direct = release::direct_constants(&module.items);
    for item in &module.items {
        if let ItemKind::Instance { info, methods } = &item.kind {
            for (method, _) in methods {
                if options.is_direct(&module.name, &info.name, method) {
                    direct
                        .entry((info.name.clone(), method.clone()))
                        .or_insert_with(|| format!("{}${method}", names::instance(&info.name)));
                }
            }
        }
    }
    direct
}

/// Includes optional release workers and direct instance methods, whose
/// physical owner is the same as the binding that defines them.
pub(crate) fn runtime_exports(item: &Item) -> Vec<String> {
    #[cfg_attr(
        not(feature = "release-opt"),
        expect(unused_mut, reason = "extended when release-opt is enabled")
    )]
    let mut symbols = items::defined(item);
    #[cfg(feature = "release-opt")]
    {
        // a symbol no module has is one nothing looks up
        if let Some((name, worker)) = release::exported_worker(item, &|_| Some(0)) {
            let id = names::ident(name);
            symbols.push(format!("{id}${}", worker.total()));
            if worker.raw_callbacks.is_some() {
                symbols.push(format!("{id}$u{}", worker.arity));
            }
        }
        symbols.extend(
            release::direct_methods(item)
                .into_iter()
                .map(|(instance, method)| format!("{}${method}", names::instance(instance))),
        );
    }
    symbols
}
