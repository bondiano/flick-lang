//! Whole-program Go compilation driver: entry resolution, stack-value constant
//! inlining, module emission, and final output assembly.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::{iter, mem, slice};

use flick_backend_support::opt::{TransientCaps, TransientPlan};
use flick_backend_support::ownership::ModuleOwnershipPlan;
use flick_backend_support::reach::{self, Key};
use flick_backend_support::suites::suite_name;
use flick_ir::{ItemKind, Module};
use flick_pretty::{Document, DocumentArena, Documentable};

use super::const_inline::inline_value_hoisted_constants;
use super::file_emit::{InitMode, finish_output, root_keys};
use super::layout::{call, list};
use super::main_file::item_order;
use super::order::{
    TypeShapes, close_live_instance_dicts, collect_shapes_with_fun, is_prunable_instance,
    resolve_entry_func,
};
use super::shape::Shape;
use super::single_fiber::is_single_fiber_program;
use super::sources::build_entry_file;
use super::{
    Gen, Input, Output, RefSync, Unsupported, adt_derive, foreign_sig, go_type, names, own,
};

/// Compiles the program that runs `main` of `input.entry`, or the tests
/// of `input.suites`.
pub fn go(input: &Input) -> Output {
    go_with_mode(input, false)
}

/// Compiles `input` with release specialization lowerings enabled.
pub fn go_release(input: &Input) -> Output {
    go_with_mode(input, true)
}

fn go_with_mode(input: &Input, specialized: bool) -> Output {
    let decls = go_type::type_decls(input.own, input.builtins);
    let adjusted: Vec<Cow<'_, Module>> = input
        .own
        .iter()
        .chain(input.builtins)
        .copied()
        .map(|m| inline_value_hoisted_constants(m, input.lang, &decls))
        .collect();
    let modules: Vec<&Module> = adjusted.iter().map(Cow::as_ref).collect();
    let modules = &modules[..];
    let index = reach::index(modules);
    // main.go's documents
    let a = &DocumentArena::new();
    if input.test || !input.suites.is_empty() {
        let start = tests_start(a, input.suites);
        return compile(
            input,
            modules,
            &decls,
            &index,
            a,
            (start, input.suites, specialized),
        );
    }
    let main: Key = (input.entry.to_owned(), "main".to_owned());
    let mut diagnostics = Vec::new();
    let Some((
        main_target,
        Shape::Func {
            dicts: 0,
            params: 1,
            types,
            ..
        },
    )) = resolve_entry_func(input, modules, &decls, &index, &main)
    else {
        diagnostics.push(Unsupported::new(format!(
            "the go target runs a `main` of one parameter, and `{}` has none",
            input.entry
        )));
        return Output {
            files: Vec::new(),
            diagnostics,
            packages: Vec::new(),
            go_imports: BTreeSet::new(),
            list_conversions: Vec::new(),
        };
    };
    let start = main_start(a, &main_target, types.nullary);
    let entry = input.entry.to_owned();
    compile(
        input,
        modules,
        &decls,
        &index,
        a,
        (start, slice::from_ref(&entry), specialized),
    )
}

/// The call of the function `main` stands for.
pub(super) fn main_start<'a>(
    a: &'a DocumentArena<'a>,
    (module, name): &Key,
    nullary: bool,
) -> Document<'a> {
    let unit = (!nullary).then(|| a.text("flickrt.Unit"));
    let arguments = iter::once(a.text("fb")).chain(unit);
    call(a, names::func(module, name), arguments)
}

/// What a test program runs: `flickrt.RunTests` on the `tests` of each suite.
fn tests_start<'a>(a: &'a DocumentArena<'a>, suites: &[String]) -> Document<'a> {
    let suites = suites.iter().map(|m| {
        let suite = [
            format!("{:?}", suite_name(m)).to_doc(a),
            names::var(m, "tests").to_doc(a),
        ];
        list(a, "{", suite, "}")
    });
    let suites = list(a, "[]flickrt.Suite{", suites, "}");
    call(a, "flickrt.RunTests", [a.text("fb"), suites])
}

/// Per-module codegen outputs kept separate until any newly-live prunable
/// zero-context instances have their dictionary declarations appended.
pub(super) struct ModuleEmit {
    pub(super) code: String,
    pub(super) has_init: bool,
    has_runtime_import: bool,
    once: Vec<String>,
    pub(super) modules: BTreeSet<String>,
    pub(super) sources: BTreeMap<String, String>,
    pub(super) go_imports: BTreeSet<String>,
    list_conversions: Vec<super::ListConversionSite>,
    pub(super) diagnostics: Vec<Unsupported>,
    pub(super) type_shapes: TypeShapes,
    used_instance_dicts: HashSet<Key>,
}

struct ModuleEmitCtx<'a> {
    input: &'a Input<'a>,
    known: &'a Known,
    decls: &'a go_type::TypeDecls<'a>,
    specialized: bool,
    ref_sync: RefSync,
    init_mode: InitMode,
}

/// What the reached items of a program tell the code of its modules.
struct Known {
    shapes: HashMap<Key, Shape>,
    settled: HashSet<Key>,
    derived: adt_derive::DerivedInstances,
    records: own::Records,
    fields: own::CtorFields,
}

impl Known {
    fn of(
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
            settled: super::shape::settled(reached_items, &shapes),
            derived: adt_derive::derived_instances(modules, input.lang),
            records: own::records(modules, input.lang, decls),
            fields: own::fields(modules, input.lang, decls),
            shapes,
        }
    }
}

/// Emits module `m` of a debug program alone: the items at `items` are
/// reached, and of the other modules `input` has only what its code may read.
pub(super) fn emit_alone(input: &Input, m: usize, items: &[usize]) -> ModuleEmit {
    let decls = go_type::type_decls(input.own, input.builtins);
    let modules: Vec<&Module> = input.own.iter().chain(input.builtins).copied().collect();
    let index = reach::index(&modules);
    let reached: HashSet<(usize, usize)> = (index.values().copied())
        .filter(|&(n, i)| n != m || items.contains(&i))
        .collect();
    let known = Known::of(input, &modules, &decls, &reached, false);
    let ctx = ModuleEmitCtx {
        input,
        known: &known,
        decls: &decls,
        specialized: false,
        ref_sync: RefSync::Concurrent,
        init_mode: InitMode::ModuleWhenNonEmpty,
    };
    let order = item_order(modules[m], items, &index);
    emit_module(&ctx, m, modules[m], &order, None)
}

fn emit_module(
    ctx: &ModuleEmitCtx<'_>,
    m: usize,
    module: &Module,
    order: &[usize],
    skip_instance_dicts: Option<&HashSet<String>>,
) -> ModuleEmit {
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
    g.skip_instance_dicts = skip_instance_dicts;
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
    let runtime_import_line = format!("import \"{}\"", super::RUNTIME_PACKAGE);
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
    }
}

/// Emits and appends only the dictionary declarations and initializers for
/// live prunable zero-context instances of `module`, avoiding full module
/// re-emission.
fn append_live_instance_dicts(
    ctx: &ModuleEmitCtx<'_>,
    m: usize,
    module: &Module,
    indices: &[usize],
    emitted: &mut ModuleEmit,
) {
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
    let extra = g.live_instance_dict_decls(module, indices);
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
            emitted.code = format!("{header}\n\nimport \"{}\"{rest}", super::RUNTIME_PACKAGE);
            emitted.has_runtime_import = true;
        }
    }
    if !emitted.code.ends_with('\n') {
        emitted.code.push('\n');
    }
    emitted.code.push('\n');
    emitted.code.push_str(&extra);
}

struct EmittedProgram {
    modules: Vec<(usize, ModuleEmit)>,
    skipped_instance_dicts: HashSet<(usize, usize)>,
}

/// Emits every reached module and, in release mode, omits dictionary variables
/// and initializers for pure zero-context instances no live Go code references.
fn emit_all_modules(
    ctx: &ModuleEmitCtx<'_>,
    modules: &[&Module],
    index: &HashMap<Key, (usize, usize)>,
    reached: &HashSet<(usize, usize)>,
) -> EmittedProgram {
    let mut prunable_by_key: HashMap<Key, (usize, usize)> = HashMap::new();
    let mut prunable_by_mod: HashMap<usize, HashSet<String>> = HashMap::new();
    if ctx.specialized {
        for &(m, i) in reached {
            let item = &modules[m].items[i];
            if is_prunable_instance(ctx.input, &item.kind, &ctx.known.settled, &ctx.known.shapes)
                && let ItemKind::Instance { info, .. } = &item.kind
            {
                prunable_by_key.insert((modules[m].name.clone(), info.name.clone()), (m, i));
                prunable_by_mod
                    .entry(m)
                    .or_default()
                    .insert(info.name.clone());
            }
        }
    }

    let mut seen = HashSet::new();
    let mut emitted_modules: Vec<(usize, Vec<usize>, ModuleEmit)> = Vec::new();
    for (m, module) in modules.iter().enumerate() {
        let items: Vec<usize> = (0..module.items.len())
            .filter(|&i| reached.contains(&(m, i)))
            .collect();
        if items.is_empty() || !seen.insert(module.name.clone()) {
            continue;
        }
        let order = item_order(module, &items, index);
        let emitted = emit_module(ctx, m, module, &order, prunable_by_mod.get(&m));
        emitted_modules.push((m, order, emitted));
    }

    let mut skipped_instance_dicts: HashSet<(usize, usize)> = HashSet::new();
    if !prunable_by_key.is_empty() {
        let mut live_dicts: HashSet<Key> = HashSet::new();
        for (_, _, emitted) in &emitted_modules {
            live_dicts.extend(emitted.used_instance_dicts.iter().cloned());
        }
        close_live_instance_dicts(modules, &prunable_by_key, &mut live_dicts);
        for (key, &at) in &prunable_by_key {
            if !live_dicts.contains(key) {
                skipped_instance_dicts.insert(at);
            }
        }
        for (m, order, emitted) in &mut emitted_modules {
            let Some(prunable_names) = prunable_by_mod.get(m) else {
                continue;
            };
            let module = modules[*m];
            let live_indices: Vec<usize> = order
                .iter()
                .copied()
                .filter(|&i| {
                    matches!(
                        &module.items[i].kind,
                        ItemKind::Instance { info, .. }
                            if prunable_names.contains(&info.name)
                                && live_dicts.contains(&(module.name.clone(), info.name.clone()))
                    )
                })
                .collect();
            if live_indices.is_empty() {
                continue;
            }
            append_live_instance_dicts(ctx, *m, module, &live_indices, emitted);
        }
    }

    let modules = emitted_modules
        .into_iter()
        .map(|(m, _, emitted)| (m, emitted))
        .collect();
    EmittedProgram {
        modules,
        skipped_instance_dicts,
    }
}

#[derive(Clone, Copy)]
pub(super) enum CompileTarget<'a> {
    Main {
        start: Document<'a>,
        roots: &'a [String],
    },
    Sources,
}

/// The program of the items `roots` reach, whose `main.go`, of documents
/// of `a`, initializes the modules of `roots` and runs `start`.
fn compile<'a>(
    input: &Input,
    modules: &[&Module],
    decls: &go_type::TypeDecls<'_>,
    index: &HashMap<Key, (usize, usize)>,
    a: &'a DocumentArena<'a>,
    (start, roots, specialized): (Document<'a>, &'a [String], bool),
) -> Output {
    let (reached, missing) = reach::reachable(modules, index, &root_keys(input, roots));
    compile_reached(
        input,
        modules,
        decls,
        index,
        a,
        (reached, missing),
        CompileTarget::Main { start, roots },
        specialized,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn compile_reached<'a>(
    input: &Input,
    modules: &[&Module],
    decls: &go_type::TypeDecls<'_>,
    index: &HashMap<Key, (usize, usize)>,
    a: &'a DocumentArena<'a>,
    (reached, missing): (HashSet<(usize, usize)>, Vec<String>),
    target: CompileTarget<'a>,
    specialized: bool,
) -> Output {
    let mut diagnostics = Vec::new();
    for module in missing {
        diagnostics.push(Unsupported::new(format!(
            "the module `{module}` of a package is not available on the go target yet"
        )));
    }
    foreign_sig::validate_typed_bindings(input, modules, decls, &mut diagnostics);
    let known = Known::of(input, modules, decls, &reached, specialized);
    let item_initializers = specialized || modules.iter().any(|m| !m.initialization.is_empty());
    let init_mode = if item_initializers {
        InitMode::PerItem
    } else {
        InitMode::ModuleWhenNonEmpty
    };
    let ref_sync = match target {
        CompileTarget::Main { .. }
            if is_single_fiber_program(input, modules, &reached, specialized) =>
        {
            RefSync::SingleFiber
        }
        CompileTarget::Main { .. } | CompileTarget::Sources => RefSync::Concurrent,
    };
    let ctx = ModuleEmitCtx {
        input,
        known: &known,
        decls,
        specialized,
        ref_sync,
        init_mode,
    };

    let EmittedProgram {
        modules: emitted_modules,
        skipped_instance_dicts,
    } = emit_all_modules(&ctx, modules, index, &reached);

    let mut files = Vec::new();
    let mut sources = BTreeMap::new();
    let mut go_imports = BTreeSet::new();
    let mut list_conversions = Vec::new();
    let mut deps: HashMap<String, BTreeSet<String>> = HashMap::new();
    let mut has_init: HashSet<String> = HashSet::new();
    let mut type_shapes = TypeShapes::default();
    for (m, emitted) in emitted_modules {
        let mod_name = &modules[m].name;
        diagnostics.extend(emitted.diagnostics);
        if emitted.has_init {
            has_init.insert(mod_name.clone());
        }
        type_shapes.merge(emitted.type_shapes);
        deps.insert(mod_name.clone(), emitted.modules);
        sources.extend(emitted.sources);
        go_imports.extend(emitted.go_imports);
        list_conversions.extend(emitted.list_conversions);
        files.push((names::file(mod_name), emitted.code));
    }
    list_conversions.sort();
    list_conversions.dedup();
    let entry_file = build_entry_file(
        a,
        input,
        modules,
        &known.shapes,
        index,
        &reached,
        &skipped_instance_dicts,
        item_initializers,
        &deps,
        &has_init,
        target,
    );
    finish_output(
        a,
        modules,
        &reached,
        entry_file,
        files,
        sources,
        type_shapes,
        &known.records,
        &known.fields,
        diagnostics,
        go_imports,
        list_conversions,
    )
}
