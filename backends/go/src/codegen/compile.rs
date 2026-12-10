//! Whole-program Go compilation driver: entry resolution, stack-value constant
//! inlining, module emission, and final output assembly.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::{iter, mem, slice};

use flick_backend_support::reach::{self, Key};
use flick_backend_support::suites::suite_name;
use flick_ir::{Expr, ExprKind, ItemKind, Module};
use flick_pretty::{Document, DocumentArena, Documentable};

use super::file_emit::{InitMode, finish_output, main_run_call, root_keys};
use super::layout::{call, list};
use super::main_file::item_order;
use super::order::{TypeShapes, collect_shapes};
use super::shape::{Shape, shape};
use super::{Gen, Input, Output, Unsupported, adt_derive, foreign_sig, go_type, names, own};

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
    let main_shape = index
        .get(&main)
        .map(|&(m, i)| shape(input, &decls, &modules[m].name, &modules[m].items[i].kind));
    let Some(Shape::Func {
        dicts: 0,
        params: 1,
        types,
        ..
    }) = main_shape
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
    let fb = a.text("fb");
    let unit = (!types.nullary).then(|| a.text("flickrt.Unit"));
    let start = call(a, names::func(&main.0, &main.1), iter::once(fb).chain(unit));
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

/// Inlines optimizer-hoisted `$c_*` constants whose Go representation is already
/// an allocation-free stack value (`Opt` or closed value `Adt`), keeping
/// heap-allocated `*flickrt.Data` constants hoisted as package variables.
fn inline_value_hoisted_constants<'a>(
    module: &'a Module,
    lang: &flick_backend_support::Known<'_>,
    decls: &go_type::TypeDecls<'_>,
) -> Cow<'a, Module> {
    let mut inlinable: HashMap<&str, &Expr> = HashMap::new();
    for item in &module.items {
        if let ItemKind::Value {
            name,
            dicts,
            ty,
            body,
            ..
        } = &item.kind
            && name.starts_with("$c_")
            && dicts.is_empty()
            && matches!(
                go_type::GoType::of(lang, decls, ty.as_deref().or(body.ty.as_deref())),
                Some(go_type::GoType::Opt(_) | go_type::GoType::Adt(_))
            )
        {
            inlinable.insert(name.as_str(), body);
        }
    }
    if inlinable.is_empty() {
        return Cow::Borrowed(module);
    }
    let replacements: HashMap<String, Expr> = inlinable
        .into_iter()
        .map(|(k, v)| (k.to_owned(), v.clone()))
        .collect();
    let mod_name = module.name.clone();
    let mut cloned = module.clone();
    for item in &mut cloned.items {
        match &mut item.kind {
            ItemKind::Value { name, body, .. } => {
                if !replacements.contains_key(name) {
                    replace_local_globals(body, &mod_name, &replacements);
                }
            }
            ItemKind::Destructure { body, .. } => {
                replace_local_globals(body, &mod_name, &replacements);
            }
            ItemKind::Instance { methods, .. } => {
                for (_, m) in methods {
                    replace_local_globals(m, &mod_name, &replacements);
                }
            }
            ItemKind::Foreign(f) => {
                if let Some(catch) = &mut f.catch {
                    replace_local_globals(catch, &mod_name, &replacements);
                }
            }
            ItemKind::Constructor(_) | ItemKind::Service { .. } => {}
        }
    }
    Cow::Owned(cloned)
}

fn replace_local_globals(e: &mut Expr, module: &str, replacements: &HashMap<String, Expr>) {
    if let ExprKind::Global {
        module: m, name, ..
    } = &e.kind
        && m == module
        && let Some(val) = replacements.get(name)
    {
        let mut copy = val.clone();
        copy.span = e.span;
        if copy.ty.is_none() {
            copy.ty.clone_from(&e.ty);
        }
        *e = copy;
        return;
    }
    e.each_child_mut(&mut |c| replace_local_globals(c, module, replacements));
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

/// The program of the items `roots` reach, whose `main.go`, of documents
/// of `a`, initializes the modules of `roots` and runs `start`.
fn compile<'a>(
    input: &Input,
    modules: &[&Module],
    decls: &go_type::TypeDecls<'_>,
    index: &HashMap<Key, (usize, usize)>,
    a: &'a DocumentArena<'a>,
    (start, roots, specialized): (Document<'a>, &[String], bool),
) -> Output {
    let mut diagnostics = Vec::new();
    let (reached, missing) = reach::reachable(modules, index, &root_keys(input, roots));
    for module in missing {
        diagnostics.push(Unsupported::new(format!(
            "the module `{module}` of a package is not available on the go target yet"
        )));
    }
    foreign_sig::validate_typed_bindings(input, modules, decls, &mut diagnostics);
    let shapes = collect_shapes(input, modules, decls, &reached);
    let reached_items = reached
        .iter()
        .map(|&(m, i)| (&*modules[m].name, &modules[m].items[i]));
    let settled = super::shape::settled(reached_items, &shapes);
    let derived = adt_derive::derived_instances(modules, input.lang);
    let item_initializers = specialized || modules.iter().any(|m| !m.initialization.is_empty());
    let mut files = Vec::new();
    let mut sources = BTreeMap::new();
    let mut go_imports = BTreeSet::new();
    let mut list_conversions = Vec::new();
    // the modules each module's initialization reads
    let mut deps: HashMap<String, BTreeSet<String>> = HashMap::new();
    let mut has_init: HashSet<String> = HashSet::new();
    let mut seen = HashSet::new();
    let (mut type_shapes, records, fields) = (
        TypeShapes::default(),
        own::records(modules, input.lang, decls),
        own::fields(input.own, input.lang, decls),
    );
    for (m, module) in modules.iter().enumerate() {
        let items: Vec<usize> = (0..module.items.len())
            .filter(|&i| reached.contains(&(m, i)))
            .collect();
        if items.is_empty() || !seen.insert(module.name.clone()) {
            continue;
        }
        let arena = DocumentArena::new();
        let mut g = Gen::new(&module.name, &shapes, input, &arena);
        g.conv.is_own = m < input.own.len();
        g.specialized = specialized;
        g.settled = Some(&settled);
        g.records = Some(&records);
        g.fields = Some(&fields);
        g.decls = Some(decls);
        g.derived = Some(&derived);
        g.init_mode = if item_initializers {
            InitMode::PerItem
        } else {
            InitMode::ModuleWhenNonEmpty
        };
        let order = item_order(module, &items, index);
        let code = g.module(module, &order);
        // the spans of a built-in module are in no source of the build
        diagnostics.extend(mem::take(&mut g.errors).into_iter().map(|(message, span)| {
            Unsupported {
                message,
                span: span.filter(|_| m < input.own.len()),
            }
        }));
        if g.has_init {
            has_init.insert(module.name.clone());
        }
        type_shapes.absorb_gen(&mut g);
        deps.insert(module.name.clone(), g.modules);
        sources.extend(g.sources);
        go_imports.extend(g.go_imports.into_keys());
        list_conversions.extend(g.list_conversions);
        files.push((names::file(&module.name), code));
    }
    list_conversions.sort();
    list_conversions.dedup();
    let run = main_run_call(
        a,
        input,
        modules,
        decls,
        index,
        &reached,
        item_initializers,
        roots,
        &deps,
        &has_init,
        start,
    );
    finish_output(
        a,
        modules,
        &reached,
        run,
        files,
        sources,
        type_shapes,
        &records,
        &fields,
        diagnostics,
        go_imports,
        list_conversions,
    )
}
