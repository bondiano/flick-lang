//! Whole-program Go compilation driver: entry resolution, stack-value constant
//! inlining, module emission, and final output assembly.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::{iter, slice};

use flick_backend_support::reach::{self, Key};
use flick_backend_support::suites::suite_name;
use flick_ir::Module;
use flick_pretty::{Document, DocumentArena, Documentable};

use super::const_inline::inline_value_hoisted_constants;
use super::file_emit::{InitMode, finish_output, root_keys};
use super::layout::{call, list};
use super::main_file::item_order;
use super::module_emit::{
    Known, ModuleEmit, ModuleEmitCtx, append_live_instance_dicts, emit_module,
};
use super::order::{TypeShapes, close_live_instance_dicts, resolve_entry_func};
use super::shape::Shape;
use super::single_fiber::is_single_fiber_program;
use super::sources::build_entry_file;
use super::{Input, Output, RefSync, Unsupported, foreign_sig, go_type, names};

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
        let emitted = emit_module(ctx, m, module, &order);
        emitted_modules.push((m, order, emitted));
    }
    let prunable: HashMap<Key, Vec<Key>> = (emitted_modules.iter())
        .flat_map(|(m, _, emitted)| {
            let name = &modules[*m].name;
            let dicts = emitted.prunable.iter();
            dicts.map(move |(dict, built)| ((name.clone(), dict.clone()), built.clone()))
        })
        .collect();
    let mut live: HashSet<Key> = (emitted_modules.iter())
        .flat_map(|(_, _, emitted)| emitted.used_instance_dicts.iter().cloned())
        .collect();
    close_live_instance_dicts(&prunable, &mut live);
    for (m, order, emitted) in &mut emitted_modules {
        let module = modules[*m];
        let is_live = |dict: &str| live.contains(&(module.name.clone(), dict.to_owned()));
        append_live_instance_dicts(ctx, *m, module, order, &is_live, emitted);
    }
    let skipped = prunable.keys().filter(|key| !live.contains(*key));
    EmittedProgram {
        skipped_instance_dicts: skipped.map(|key| index[key]).collect(),
        modules: (emitted_modules.into_iter())
            .map(|(m, _, emitted)| (m, emitted))
            .collect(),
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
