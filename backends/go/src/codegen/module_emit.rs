//! The Go code of one module, in a whole program or from what its code may read
//! of the others.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::mem;

use flick_backend_support::opt::{TransientCaps, TransientPlan};
use flick_backend_support::ownership::ModuleOwnershipPlan;
use flick_backend_support::reach::{self, Key};
use flick_ir::{ItemKind, Module};
use flick_pretty::DocumentArena;

use super::file_emit::InitMode;
use super::main_file::item_order;
use super::order::{
    TypeShapes, built_dicts, collect_shapes_with_fun, has_initializer, is_prunable_instance,
};
use super::shape::{Shape, settled};
use super::{
    Gen, Input, ListConversionSite, RUNTIME_PACKAGE, RefSync, Unsupported, adt_derive, go_type, own,
};

/// Per-module codegen outputs kept separate until any newly-live prunable
/// zero-context instances have their dictionary declarations appended.
pub(super) struct ModuleEmit {
    pub(super) code: String,
    pub(super) has_init: bool,
    pub(super) has_runtime_import: bool,
    pub(super) once: Vec<String>,
    pub(super) modules: BTreeSet<String>,
    pub(super) sources: BTreeMap<String, String>,
    pub(super) go_imports: BTreeSet<String>,
    pub(super) list_conversions: Vec<ListConversionSite>,
    pub(super) diagnostics: Vec<Unsupported>,
    pub(super) type_shapes: TypeShapes,
    pub(super) used_instance_dicts: HashSet<Key>,
    /// The dictionaries it lacks, with those they build.
    pub(super) prunable: BTreeMap<String, Vec<Key>>,
}

pub(super) struct ModuleEmitCtx<'a> {
    pub input: &'a Input<'a>,
    pub known: &'a Known<'a>,
    pub decls: &'a go_type::TypeDecls<'a>,
    pub specialized: bool,
    pub ref_sync: RefSync,
    pub init_mode: InitMode,
}

/// What the reached items of a program tell the code of its modules.
pub(super) struct Known<'a> {
    pub shapes: HashMap<Key, Shape>,
    pub settled: HashSet<Key>,
    pub derived: adt_derive::DerivedInstances<'a>,
    pub records: own::Records,
    pub fields: own::CtorFields,
}

impl Known<'_> {
    pub fn of(
        input: &Input,
        modules: &[&Module],
        decls: &go_type::TypeDecls<'_>,
        reached: &HashSet<(usize, usize)>,
        specialized: bool,
    ) -> Self {
        let shapes = collect_shapes_with_fun(input, modules, decls, reached, specialized);
        let reached_items = reached
            .iter()
            .map(|&(m, i)| (&*modules[m].name, &modules[m].items[i]));
        Self {
            settled: settled(reached_items, &shapes),
            derived: adt_derive::derived_instances(modules, input.lang),
            records: own::records(modules, input.lang, decls),
            fields: own::fields(modules, input.lang, decls),
            shapes,
        }
    }
}

/// What the release code of one module knows of the whole program.
pub struct ReleaseUnit<'a> {
    pub single_fiber: bool,
    /// The dictionaries of the module that code somewhere uses, when known.
    pub live_dicts: &'a [String],
}

/// Emits module `m` of a program alone: the items at `items` are reached, and
/// of the other modules `input` has only what its code may read. Also the
/// names of the items it has initializers for, when each item has its own.
pub(super) fn emit_alone(
    input: &Input,
    m: usize,
    items: &[usize],
    release: Option<&ReleaseUnit<'_>>,
) -> (ModuleEmit, Vec<String>) {
    let decls = go_type::type_decls(input.own, input.builtins);
    let modules: Vec<&Module> = input.own.iter().chain(input.builtins).copied().collect();
    let index = reach::index(&modules);
    let reached: HashSet<(usize, usize)> = (index.values().copied())
        .filter(|&(n, i)| n != m || items.contains(&i))
        .collect();
    let specialized = release.is_some();
    let known = Known::of(input, &modules, &decls, &reached, specialized);
    let ctx = ModuleEmitCtx {
        input,
        known: &known,
        decls: &decls,
        specialized,
        ref_sync: if release.is_some_and(|unit| unit.single_fiber) {
            RefSync::SingleFiber
        } else {
            RefSync::Concurrent
        },
        init_mode: if specialized {
            InitMode::PerItem
        } else {
            InitMode::ModuleWhenNonEmpty
        },
    };
    let module = modules[m];
    let order = item_order(module, items, &index);
    let mut emitted = emit_module(&ctx, m, module, &order);
    let mut initialized = Vec::new();
    if let Some(unit) = release {
        let is_live = |dict: &str| unit.live_dicts.iter().any(|live| live == dict);
        append_live_instance_dicts(&ctx, m, module, &order, &is_live, &mut emitted);
        let items = order.iter().map(|&i| &module.items[i]);
        initialized.extend(
            items
                .filter(|item| has_initializer(&module.name, &item.kind, &known.shapes))
                .filter_map(|item| reach::defined(item).into_iter().next()),
        );
    }
    (emitted, initialized)
}

pub(super) fn emit_module(
    ctx: &ModuleEmitCtx<'_>,
    m: usize,
    module: &Module,
    order: &[usize],
) -> ModuleEmit {
    let prunable = ctx.prunable(module, order);
    let arena = DocumentArena::new();
    let mut g = Gen::new(&module.name, &ctx.known.shapes, ctx.input, &arena);
    g.conv.is_own = m < ctx.input.own.len();
    g.specialized = ctx.specialized;
    g.ref_sync = ctx.ref_sync;
    g.settled = Some(&ctx.known.settled);
    g.records = Some(&ctx.known.records);
    g.fields = Some(&ctx.known.fields);
    g.decls = Some(ctx.decls);
    g.derived = Some(&ctx.known.derived);
    g.init_mode = ctx.init_mode;
    g.skip_instance_dicts = Some(&prunable);
    if ctx.specialized {
        g.transient_plan = TransientPlan::for_module(
            module,
            ctx.input.builtins,
            ctx.input.lang,
            TransientCaps::ALL_GO,
        );
        g.ownership_plan = ModuleOwnershipPlan::for_module(module, &|mod_name, item_name| {
            ctx.input
                .own
                .iter()
                .chain(ctx.input.builtins.iter())
                .find(|m| m.name == mod_name)
                .and_then(|m| {
                    m.exports
                        .values
                        .iter()
                        .find(|v| v.name == item_name)
                        .and_then(|v| v.ownership.clone())
                })
        });
    }
    let code = g.module(module, order);
    // the spans of a built-in module are in no source of the build
    let diagnostics = mem::take(&mut g.errors)
        .into_iter()
        .map(|(message, span)| Unsupported {
            message,
            span: span.filter(|_| m < ctx.input.own.len()),
        })
        .collect();
    let mut type_shapes = TypeShapes::default();
    type_shapes.absorb_gen(&mut g);
    let runtime_import_line = format!("import \"{RUNTIME_PACKAGE}\"");
    let has_runtime_import =
        g.go_import_idents.contains("flickrt") || code.contains(&runtime_import_line);
    ModuleEmit {
        code,
        has_init: g.has_init,
        has_runtime_import,
        once: g.once,
        modules: g.modules,
        sources: g.sources,
        go_imports: g.go_imports.into_keys().collect(),
        list_conversions: g.list_conversions,
        diagnostics,
        type_shapes,
        used_instance_dicts: g.used_instance_dicts,
        prunable,
    }
}

/// Emits and appends only the dictionary declarations and initializers that
/// `emitted` lacks and code that `is_live` uses, avoiding full module
/// re-emission.
pub(super) fn append_live_instance_dicts(
    ctx: &ModuleEmitCtx<'_>,
    m: usize,
    module: &Module,
    order: &[usize],
    is_live: &dyn Fn(&str) -> bool,
    emitted: &mut ModuleEmit,
) {
    let lacks = |i: &usize| {
        matches!(&module.items[*i].kind, ItemKind::Instance { info, .. }
            if emitted.prunable.contains_key(&info.name) && is_live(&info.name))
    };
    let indices: Vec<usize> = order.iter().copied().filter(lacks).collect();
    if indices.is_empty() {
        return;
    }
    let arena = DocumentArena::new();
    let mut g = Gen::new(&module.name, &ctx.known.shapes, ctx.input, &arena);
    g.conv.is_own = m < ctx.input.own.len();
    g.specialized = ctx.specialized;
    g.ref_sync = ctx.ref_sync;
    g.settled = Some(&ctx.known.settled);
    g.records = Some(&ctx.known.records);
    g.fields = Some(&ctx.known.fields);
    g.decls = Some(ctx.decls);
    g.derived = Some(&ctx.known.derived);
    g.init_mode = ctx.init_mode;
    g.once = mem::take(&mut emitted.once);
    let extra = g.live_instance_dict_decls(module, &indices);
    emitted.type_shapes.absorb_gen(&mut g);
    emitted.once = g.once;
    emitted.modules.extend(g.modules);
    emitted
        .diagnostics
        .extend(
            mem::take(&mut g.errors)
                .into_iter()
                .map(|(message, span)| Unsupported {
                    message,
                    span: span.filter(|_| m < ctx.input.own.len()),
                }),
        );
    if extra.is_empty() {
        return;
    }
    if !emitted.has_runtime_import {
        let header = "package main";
        if let Some(rest) = emitted.code.strip_prefix(header) {
            emitted.code = format!("{header}\n\nimport \"{RUNTIME_PACKAGE}\"{rest}");
            emitted.has_runtime_import = true;
        }
    }
    if !emitted.code.ends_with('\n') {
        emitted.code.push('\n');
    }
    emitted.code.push('\n');
    emitted.code.push_str(&extra);
}

impl ModuleEmitCtx<'_> {
    /// The dictionaries of `items` of `module` that code without a use of them
    /// needs not have, with those they build.
    fn prunable(&self, module: &Module, items: &[usize]) -> BTreeMap<String, Vec<Key>> {
        let prunable = |&i: &usize| {
            let kind = &module.items[i].kind;
            let ItemKind::Instance { info, .. } = kind else {
                return None;
            };
            let known = self.known;
            is_prunable_instance(self.input, kind, &known.settled, &known.shapes)
                .then(|| (info.name.clone(), built_dicts(info)))
        };
        if self.specialized {
            items.iter().filter_map(prunable).collect()
        } else {
            BTreeMap::new()
        }
    }
}
