//! Compilation in units: the program is planned from the outlines of its
//! modules, each module is compiled from its own IR and the outlines its code
//! may read, and what the modules report makes the files of the whole program.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use flick_backend_support::reach::{self, Key};
use flick_ir::Module;
use flick_pretty::DocumentArena;
use serde::{Deserialize, Serialize};

use super::arith::Native;
use super::compile::main_start;
use super::file_emit::{emit_type_files, run_call};
pub use super::main_file::uses_first;
use super::main_file::{self, init_call, module_inits};
pub use super::module_emit::ReleaseUnit;
use super::module_emit::emit_alone;
use super::order::{TypeShapes, close_live_instance_dicts, resolve_entry_func};
use super::packages::{self, Packages};
use super::record::RecordShape;
use super::runtime::RuntimeUse;
use super::shape::Shape;
use super::{Input, Unsupported, foreign_sig, go_type, names, own};
use crate::inline::imported_packages;

/// What the files of the whole program are made of beside the reports.
#[derive(Serialize, Deserialize)]
pub struct Whole {
    entry: String,
    /// The function the program runs, and whether it takes no argument.
    main: (Key, bool),
    /// The items a release program may initialize, in that order, each by its
    /// module and the first name it defines.
    order: Option<Vec<Key>>,
    /// The modules with code, in the order of their files, and their packages.
    modules: Vec<String>,
    places: Packages,
    packages: Vec<String>,
    zones: bool,
    records: BTreeMap<Key, RecordShape>,
    fields: BTreeMap<(String, String, String), Vec<Option<Native>>>,
}

/// What the files of the program that runs `main` of `input.entry` are
/// made of. The modules of `input` hold their declarations, their foreign items
/// and what `main` stands for; `reached` are those of them the program reaches,
/// and `modules` those with code, in the order of their files, in the packages
/// of `places`; `order` is that of a release program's initializers. `None` for
/// a program that is compiled as a whole, which then also tells what is wrong.
pub fn plan(
    input: &Input,
    reached: Vec<(usize, usize)>,
    modules: Vec<String>,
    places: Packages,
    order: Option<Vec<Key>>,
) -> Option<Whole> {
    if !binds(input) {
        return None;
    }
    let given: Vec<&Module> = input.own.iter().chain(input.builtins).copied().collect();
    let decls = go_type::type_decls(input.own, input.builtins);
    let index = reach::index(&given);
    let main = (input.entry.to_owned(), "main".to_owned());
    let (function, shape) = resolve_entry_func(input, &given, &decls, &index, &main)?;
    let Shape::Func {
        dicts: 0,
        params: 1,
        types,
        ..
    } = shape
    else {
        return None;
    };
    let reached = reached.into_iter().collect();
    let packages = main_file::packages(&given, &reached);
    Some(Whole {
        entry: input.entry.to_owned(),
        main: (function, types.nullary),
        order,
        modules,
        places,
        packages: packages.into_iter().map(str::to_owned).collect(),
        zones: main_file::zones(&given, &reached),
        records: own::records(&given, input.lang, &decls)
            .into_iter()
            .collect(),
        fields: own::fields(&given, input.lang, &decls)
            .into_iter()
            .collect(),
    })
}

/// Whether the modules of `input` have foreign items of the types their
/// bindings tell and are initialized in an order their names tell.
pub fn binds(input: &Input) -> bool {
    let given: Vec<&Module> = input.own.iter().chain(input.builtins).copied().collect();
    // shortcut: items of such a program are initialized one by one, in an order
    // only their bodies tell; plan it when programs with lexical scopes are slow
    if given.iter().any(|m| !m.initialization.is_empty()) {
        return false;
    }
    let decls = go_type::type_decls(input.own, input.builtins);
    let mut diagnostics = Vec::new();
    foreign_sig::validate_typed_bindings(input, &given, &decls, &mut diagnostics);
    diagnostics.is_empty()
}

/// What the files of the whole program depend on in the code of one module.
#[derive(Serialize, Deserialize)]
pub struct Report {
    has_init: bool,
    /// The modules its code reads.
    modules: BTreeSet<String>,
    /// The foreign Go files it brings.
    sources: Vec<String>,
    go_imports: BTreeSet<String>,
    shapes: TypeShapes,
    runtime: RuntimeUse,
    /// In release, the items it has initializers for, by their first names.
    initialized: Vec<String>,
    /// The instances whose dictionaries its code uses.
    used_dicts: BTreeSet<Key>,
    /// The dictionaries it lacks unless some code uses them, with those they
    /// build.
    prunable: BTreeMap<String, Vec<Key>>,
}

impl Report {
    /// Whether another module may ask this one for a dictionary it lacks.
    pub fn lacks_dicts(&self) -> bool {
        !self.prunable.is_empty()
    }
}

/// The dictionaries the modules of a release program lack but for which there
/// is a use, by module.
pub fn live_dicts<'a>(
    reports: impl Iterator<Item = (&'a str, &'a Report)> + Clone,
) -> BTreeMap<String, Vec<String>> {
    let of_module = |(module, report): (&'a str, &'a Report)| {
        (report.prunable.iter())
            .map(|(dict, built)| ((module.to_owned(), dict.clone()), built.clone()))
    };
    let prunable: HashMap<Key, Vec<Key>> = reports.clone().flat_map(of_module).collect();
    let used = reports.flat_map(|(_, report)| report.used_dicts.iter().cloned());
    let mut live: HashSet<Key> = used.collect();
    close_live_instance_dicts(&prunable, &mut live);
    let mut by_module: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for key in prunable.into_keys().filter(|key| live.contains(key)) {
        by_module.entry(key.0).or_default().push(key.1);
    }
    for dicts in by_module.values_mut() {
        dicts.sort();
    }
    by_module
}

/// The Go files of one module, by path in the Go module, and its report.
pub struct Emitted {
    pub files: Vec<(String, String)>,
    pub report: Report,
}

/// The files of the module at `m` of `input`, whose items at `items` are
/// reached. Of the other modules `input` has the outlines its code may read,
/// and `places` the packages of those with code; `release` is set for a
/// release program.
pub fn emit(
    input: &Input,
    m: usize,
    items: &[usize],
    places: &Packages,
    release: Option<&ReleaseUnit<'_>>,
) -> Result<Emitted, Vec<Unsupported>> {
    let (mut emitted, initialized) = emit_alone(input, m, items, release);
    if !emitted.diagnostics.is_empty() {
        return Err(emitted.diagnostics);
    }
    let module = input.own.iter().chain(input.builtins).nth(m);
    let module = module.expect("the module it emitted");
    for text in emitted.sources.values() {
        emitted.go_imports.extend(imported_packages(text));
    }
    let refused = || vec![Unsupported::new("the Go code of a module cannot be read")];
    let package = places.get(&module.name).ok_or_else(refused)?;
    let code = packages::module_file(&emitted.code, &module.name, places).ok_or_else(refused)?;
    let mut files = vec![(packages::path(package, &names::file(&module.name)), code)];
    for (name, text) in &emitted.sources {
        let text = packages::with_imports(text, package, places).ok_or_else(refused)?;
        files.push((packages::path(package, name), text));
    }
    let sources = emitted.sources.into_keys().collect();
    let report = Report {
        has_init: emitted.has_init,
        modules: emitted.modules,
        sources,
        go_imports: emitted.go_imports,
        shapes: emitted.type_shapes,
        runtime: RuntimeUse::of_code(&files),
        initialized,
        used_dicts: emitted.used_instance_dicts.into_iter().collect(),
        prunable: emitted.prunable,
    };
    Ok(Emitted { files, report })
}

/// The files of a program and what they need.
pub struct Concluded {
    /// Without the text of a file of one module.
    pub files: Vec<(String, Option<String>)>,
    pub packages: Vec<String>,
    pub go_imports: BTreeSet<String>,
    pub runtime: RuntimeUse,
}

/// The files of the whole program, from what its modules reported, which have
/// the dictionaries `live`. `None` when the reports are not those of the plan
/// or two modules bring the same file.
pub fn conclude(
    whole: &Whole,
    mut reports: BTreeMap<String, Report>,
    live: &BTreeMap<String, Vec<String>>,
) -> Option<Concluded> {
    let mut files = Vec::new();
    let mut sources = BTreeMap::new();
    let mut go_imports = BTreeSet::new();
    let mut runtime = RuntimeUse::default();
    let mut shapes = TypeShapes::default();
    let mut deps = HashMap::new();
    let mut has_init = HashSet::new();
    let mut initialized = HashSet::new();
    for module in &whole.modules {
        let report = reports.remove(module)?;
        let has = |dict: &String| live.get(module).is_some_and(|live| live.contains(dict));
        let items = (report.initialized.into_iter())
            .filter(|item| !report.prunable.contains_key(item) || has(item));
        initialized.extend(items.map(|item| (module.clone(), item)));
        let package = whole.places.get(module)?;
        files.push((packages::path(package, &names::file(module)), None));
        for source in report.sources {
            // the code of both modules shares what the file declares
            if sources.contains_key(&source) {
                return None;
            }
            sources.insert(source, package);
        }
        go_imports.extend(report.go_imports);
        runtime.merge(report.runtime);
        shapes.merge(report.shapes);
        deps.insert(module.clone(), report.modules);
        if report.has_init {
            has_init.insert(module.clone());
        }
    }
    let a = &DocumentArena::new();
    let roots = [whole.entry.clone()];
    let inits = match &whole.order {
        None => module_inits(a, &roots, &deps, |m| has_init.contains(m)),
        Some(order) => (order.iter())
            .filter(|item| initialized.contains(*item))
            .map(|(module, item)| init_call(a, names::item_init(module, item)))
            .collect(),
    };
    let (function, nullary) = &whole.main;
    let run = run_call(a, inits, main_start(a, function, *nullary));
    let packages: Vec<&str> = whole.packages.iter().map(String::as_str).collect();
    let main = main_file::main_go(a, run, &packages, whole.zones);
    let main = packages::main_file(&main, &whole.places)?;
    let mut types = Vec::new();
    let records = whole.records.clone().into_iter().collect();
    let fields = whole.fields.clone().into_iter().collect();
    emit_type_files(&mut types, &mut shapes, &records, &fields);
    let types = packages::shared_files(types, &whole.places)?;
    let main = vec![("main.go".to_owned(), main)];
    runtime.merge(RuntimeUse::of_code(&main));
    runtime.merge(RuntimeUse::of_code(&types));
    let whole_files = |made: Vec<(String, String)>| made.into_iter().map(|(p, c)| (p, Some(c)));
    files.extend(whole_files(main));
    files.extend((sources.into_iter()).map(|(name, at)| (packages::path(at, &name), None)));
    files.extend(whole_files(types));
    (reports.is_empty()).then(|| Concluded {
        files,
        packages: whole.packages.clone(),
        go_imports,
        runtime,
    })
}
