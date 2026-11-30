//! Go for a whole program: one `package main` with a file per Flick module
//! and the runtime package `flickrt` beside it. Expressions become Go
//! expressions of static type `flickrt.Value`; what needs statements goes
//! into the current statement list first, as on the JS target. A top-level
//! function is a Go function taking all its arguments at once; a curried
//! value of it is made where one is needed. Top-level values are assigned
//! by an init function per module, run in dependency order, so values that
//! refer to themselves through functions are no Go initialization cycle.
//!
//! Only what `main` reaches is compiled; a construct the target cannot run
//! yet is a diagnostic, never a runtime stub.

mod adt;
mod adt_derive;
mod adt_emit;
mod adt_gen;
mod adt_ops_emit;
mod arith;
mod call;
mod closures;
mod decide;
mod direct;
mod effects;
mod expr;
mod foreign;
mod foreign_global;
mod foreign_inline;
mod foreign_pkg;
mod foreign_pkg_abi;
mod foreign_pkg_conv;
mod foreign_pkg_spec;
mod generate;
mod go_type;
#[cfg(test)]
mod go_type_tests;
mod handle;
mod input;
mod inspect;
mod items;
mod layout;
mod loops;
mod main_file;
pub(crate) mod names;
mod once;
mod opt_repr;
mod order;
mod own;
mod pattern;
mod predict;
mod record;
mod record_emit;
mod record_expr;
#[cfg(test)]
mod record_overlay_tests;
mod runtime;
pub mod session;
mod session_main;
mod shape;
mod stmt;
mod typed;

pub use foreign::{Bindings, is_relative};
pub use input::Input;
pub use inspect::go_module;
pub use main_file::OPTIONAL;
pub use runtime::{
    GO_BINDING_TABLES, GO_MOD, GO_SUM, PACKAGES, Package, RUNTIME, go_mod, go_mod_with_deps,
    merge_go_sum,
};
pub use shape::Types;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::{mem, slice};

use crate::inline::imported_packages;
use flick_pretty::{Document, DocumentArena, Documentable, docvec};

use flick_backend_support::reach;
use flick_backend_support::suites::suite_name;
use flick_ir::{Module, Span};
use layout::{Code, block, call, directive, list, statement};
use main_file::{dedup, initialization_order, item_order, module_inits};
use order::{collect_shapes, has_initializer};
use reach::Key;
use shape::{Shape, shape};

/// The Go import path of the runtime package.
pub const RUNTIME_PACKAGE: &str = "flick.app/flickrt";

/// What the go target cannot compile yet, at its span in an own module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unsupported {
    pub message: String,
    pub span: Option<Span>,
}

impl Unsupported {
    fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            span: None,
        }
    }
}

/// The Go files of a program, by path in its Go module, and what could not
/// be compiled.
pub struct Output {
    pub files: Vec<(String, String)>,
    pub diagnostics: Vec<Unsupported>,
    /// The optional packages the program reaches (`main_file::OPTIONAL`), whose
    /// modules its Go module then requires.
    pub packages: Vec<&'static str>,
    /// Extra Go package import paths emitted across all compiled modules.
    pub go_imports: BTreeSet<String>,
}

/// Compiles the program that runs `main` of `input.entry`, or the tests
/// of `input.suites`.
pub fn go(input: &Input) -> Output {
    let modules: Vec<&Module> = input.own.iter().chain(input.builtins).copied().collect();
    let modules = &modules[..];
    let decls = go_type::type_decls(input.own, input.builtins);
    let index = reach::index(modules);
    // main.go's documents
    let a = &DocumentArena::new();
    if input.test || !input.suites.is_empty() {
        let start = tests_start(a, input.suites);
        return compile(input, modules, &decls, &index, a, start, input.suites);
    }
    let main: Key = (input.entry.to_owned(), "main".to_owned());
    let mut diagnostics = Vec::new();
    let main_shape = index
        .get(&main)
        .map(|&(m, i)| shape(input, &decls, &modules[m].name, &modules[m].items[i].kind));
    let Some(Shape::Func {
        dicts: 0,
        params: 1,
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
        };
    };
    let fb = a.text("fb");
    let unit = a.text("flickrt.Unit");
    let start = call(a, names::func(&main.0, &main.1), [fb, unit]);
    let entry = input.entry.to_owned();
    compile(
        input,
        modules,
        &decls,
        &index,
        a,
        start,
        slice::from_ref(&entry),
    )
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
    start: Document<'a>,
    roots: &[String],
) -> Output {
    let mut diagnostics = Vec::new();
    let (reached, missing) = reach::reachable(modules, index, &root_keys(input, roots));
    for module in missing {
        diagnostics.push(Unsupported::new(format!(
            "the module `{module}` of a package is not available on the go target yet"
        )));
    }
    let shapes = collect_shapes(input, modules, decls, &reached);
    let reached_items = reached
        .iter()
        .map(|&(m, i)| (&*modules[m].name, &modules[m].items[i]));
    let settled = shape::settled(reached_items, &shapes);
    let derived = adt_derive::derived_instances(modules, input.lang);
    let item_initializers = modules.iter().any(|m| !m.initialization.is_empty());
    let mut files = Vec::new();
    let mut sources = BTreeMap::new();
    let mut go_imports = BTreeSet::new();
    // the modules each module's initialization reads
    let mut deps: HashMap<String, BTreeSet<String>> = HashMap::new();
    let mut seen = HashSet::new();
    let (mut owned, mut record_shapes, mut adt_shapes, records, fields) = (
        own::Owned::new(),
        BTreeSet::new(),
        BTreeMap::<adt::AdtShape, adt::AdtOps>::new(),
        own::records(modules, input.lang, decls),
        own::fields(input.own, input.lang),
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
        g.settled = Some(&settled);
        g.records = Some(&records);
        g.fields = Some(&fields);
        g.decls = Some(decls);
        g.derived = Some(&derived);
        g.item_initializers = item_initializers;
        let order = item_order(module, &items, index);
        let code = g.module(module, &order);
        // the spans of a built-in module are in no source of the build
        diagnostics.extend((g.errors.into_iter()).map(|(message, span)| Unsupported {
            message,
            span: span.filter(|_| m < input.own.len()),
        }));
        deps.insert(module.name.clone(), g.modules);
        owned.extend(g.owned);
        record_shapes.extend(g.record_shapes);
        for (shape, ops) in g.adt_shapes {
            adt_shapes.entry(shape).or_default().merge(ops);
        }
        sources.extend(g.sources);
        go_imports.extend(g.go_imports.into_keys());
        files.push((names::file(&module.name), code));
    }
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
        start,
    );
    finish_output(
        a,
        modules,
        &reached,
        run,
        files,
        sources,
        owned,
        record_shapes,
        adt_shapes,
        &records,
        &fields,
        diagnostics,
        go_imports,
    )
}

#[allow(clippy::too_many_arguments)]
fn finish_output<'a>(
    a: &'a DocumentArena<'a>,
    modules: &[&Module],
    reached: &HashSet<(usize, usize)>,
    run: Document<'a>,
    mut files: Vec<(String, String)>,
    sources: BTreeMap<String, String>,
    mut owned: own::Owned,
    mut record_shapes: BTreeSet<record::RecordShape>,
    mut adt_shapes: BTreeMap<adt::AdtShape, adt::AdtOps>,
    records: &own::Records,
    fields: &own::CtorFields,
    mut diagnostics: Vec<Unsupported>,
    mut go_imports: BTreeSet<String>,
) -> Output {
    let packages = main_file::packages(modules, reached);
    let zones = main_file::zones(modules, reached);
    files.push((
        "main.go".to_owned(),
        main_file::main_go(a, run, &packages, zones),
    ));
    for text in sources.values() {
        go_imports.extend(imported_packages(text));
    }
    files.extend(sources);
    emit_type_files(
        &mut files,
        &mut owned,
        &mut record_shapes,
        &mut adt_shapes,
        records,
        fields,
    );
    dedup(&mut diagnostics);
    Output {
        files,
        diagnostics,
        packages,
        go_imports,
    }
}

#[allow(clippy::too_many_arguments)]
fn main_run_call<'a>(
    a: &'a DocumentArena<'a>,
    input: &Input,
    modules: &[&Module],
    decls: &go_type::TypeDecls<'_>,
    index: &HashMap<Key, (usize, usize)>,
    reached: &HashSet<(usize, usize)>,
    item_initializers: bool,
    roots: &[String],
    deps: &HashMap<String, BTreeSet<String>>,
    start: Document<'a>,
) -> Document<'a> {
    let inits: Vec<_> = if item_initializers {
        initialization_order(modules, index, reached)
            .into_iter()
            .filter(|&(m, i)| has_initializer(input, decls, &modules[m].items[i].kind))
            .map(|(m, i)| statement(a, docvec![a, names::item_init(&modules[m].name, i), "()"]))
            .collect()
    } else {
        module_inits(a, roots, deps)
    };
    let run = block(a, inits.into_iter().chain([statement(a, start)]));
    call(
        a,
        "flickrt.Main",
        [docvec![a, "func(fb *flickrt.Fiber) ", run]],
    )
}

fn root_keys(input: &Input, roots: &[String]) -> Vec<Key> {
    if !input.test && input.suites.is_empty() {
        vec![(input.entry.to_owned(), "main".to_owned())]
    } else {
        roots
            .iter()
            .map(|m| (m.clone(), "tests".to_owned()))
            .collect()
    }
}

fn emit_type_files(
    files: &mut Vec<(String, String)>,
    owned: &mut own::Owned,
    record_shapes: &mut BTreeSet<record::RecordShape>,
    adt_shapes: &mut BTreeMap<adt::AdtShape, adt::AdtOps>,
    records: &own::Records,
    fields: &own::CtorFields,
) {
    order::close_shapes(adt_shapes, record_shapes, owned, records, fields);
    if !owned.is_empty() {
        files.push(("own_types.go".to_owned(), own::file(owned)));
    }
    if !record_shapes.is_empty() {
        files.push((
            "record_types.go".to_owned(),
            record_emit::file(record_shapes),
        ));
    }
    if !adt_shapes.is_empty() {
        files.push((
            "adt_types.go".to_owned(),
            adt_emit::file(adt_shapes, records, fields),
        ));
    }
}
/// The code generator of one module, building documents in `a`.
struct Gen<'a> {
    a: &'a DocumentArena<'a>,
    module: &'a str,
    item_initializers: bool,
    shapes: &'a HashMap<Key, Shape>,
    /// The program: its modules, the data of the build and its lang items.
    input: &'a Input<'a>,
    /// Statements of the block being emitted, each with its newline.
    buf: Vec<Document<'a>>,
    temps: u32,
    /// How many `//line` directives the module has so far.
    lines: usize,
    /// Dictionaries in scope: as `Dict::Given` names them, and the variable.
    givens: Vec<(String, &'a str)>,
    /// Where the elements of the `for` being emitted go.
    collector: Option<generate::Collector<'a>>,
    /// Inside the function of a lazy `for`, which returns nothing.
    generator: bool,
    /// The modules whose top-level values the code reads.
    modules: BTreeSet<String>,
    /// What the target cannot compile, and where.
    errors: Vec<(String, Option<Span>)>,
    /// The fiber in scope, in a body whose effects run.
    fiber: Option<&'static str>,
    /// The caller's execution context, including in language-pure code.
    context: Option<&'static str>,
    /// The loop a tail call in the code being emitted jumps in.
    tail: Option<loops::Tail<'a>>,
    /// The groups of mutually tail-recursive functions of the module.
    groups: Vec<loops::Group>,
    /// The group and member of each grouped function, by name.
    grouped: HashMap<String, (usize, usize)>,
    /// The Go files the module's foreign bindings call, by name.
    sources: BTreeMap<String, String>,
    /// The locals of the definition being emitted whose Go type is not
    /// `flickrt.Value` (native scalars or typed `Option` layouts).
    go_types: HashMap<String, go_type::GoType>,
    /// What the module makes once, each a package variable (`once.rs`).
    once: Vec<String>,
    /// The instances whose dictionary is the same whoever builds it.
    settled: Option<&'a HashSet<Key>>,
    /// The Go type the function being emitted returns, when not a value.
    returns: Option<go_type::GoType>,
    /// The Go types of constructors the module's code names.
    owned: own::Owned,
    /// The constructors of the program declared over a record.
    records: Option<&'a own::Records>,
    /// Declaration-site scalar field eligibility for program constructors.
    fields: Option<&'a own::CtorFields>,
    /// Type declarations across all modules, for typed `Option`, record, and ADT layout selection.
    decls: Option<&'a go_type::TypeDecls<'a>>,
    /// Derived `Eq`/`Ord`/`Hash`/`Show` instances across all modules.
    derived: Option<&'a adt_derive::DerivedInstances>,
    /// Closed record shapes referenced by the module's generated Go code.
    record_shapes: BTreeSet<record::RecordShape>,
    /// Closed ADT shapes referenced by the module's generated Go code and requested helpers.
    adt_shapes: BTreeMap<adt::AdtShape, adt::AdtOps>,
    /// Extra Go package imports collected while emitting qualified global bindings:
    /// `import_path -> local package identifier`.
    go_imports: BTreeMap<String, String>,
    /// Package identifiers already claimed by imports in this Go file.
    go_import_idents: HashSet<String>,
    /// Ordered `(optional_alias, import_path)` declarations added during emission.
    go_extra_imports: Vec<(Option<String>, String)>,
}

impl<'a> Gen<'a> {
    fn new(
        module: &'a str,
        shapes: &'a HashMap<Key, Shape>,
        input: &'a Input<'a>,
        a: &'a DocumentArena<'a>,
    ) -> Self {
        Gen {
            a,
            module,
            item_initializers: false,
            shapes,
            input,
            buf: Vec::new(),
            temps: 0,
            lines: 0,
            givens: Vec::new(),
            collector: None,
            generator: false,
            modules: BTreeSet::new(),
            errors: Vec::new(),
            fiber: None,
            context: None,
            tail: None,
            groups: Vec::new(),
            grouped: HashMap::new(),
            sources: BTreeMap::new(),
            go_types: HashMap::new(),
            once: Vec::new(),
            settled: None,
            returns: None,
            owned: own::Owned::new(),
            records: None,
            fields: None,
            decls: None,
            derived: None,
            record_shapes: BTreeSet::new(),
            adt_shapes: BTreeMap::new(),
            go_imports: BTreeMap::new(),
            go_import_idents: HashSet::new(),
            go_extra_imports: Vec::new(),
        }
    }

    fn temp(&mut self) -> &'a str {
        self.temps += 1;
        self.a.alloc_str(&format!("t{}", self.temps))
    }

    /// The code of a name or a literal.
    fn code(&self, text: &str) -> Code<'a> {
        Code::leaf(self.a, text)
    }

    fn unit(&self) -> Code<'a> {
        self.code("flickrt.Unit")
    }

    /// The hidden execution context, absent only in module initialization.
    fn context(&self) -> Document<'a> {
        self.a.text(self.context.unwrap_or("nil"))
    }

    /// A Go string literal of `text`.
    fn string(&self, text: &str) -> Document<'a> {
        names::string(text).to_doc(self.a)
    }

    /// Adds a statement to the current statement list.
    fn emit(&mut self, stmt: impl Documentable<'a>) {
        let stmt = statement(self.a, stmt);
        self.buf.push(stmt);
    }

    /// Records a construct the target cannot compile; the placeholder
    /// keeps the generated code well formed.
    fn unsupported(&mut self, span: Span, what: &str) -> Code<'a> {
        self.errors.push((
            format!("{what} is not available on the go target yet"),
            Some(span),
        ));
        self.unit()
    }

    fn shape_of(&self, module: &str, name: &str) -> Shape {
        self.shapes
            .get(&(module.to_owned(), name.to_owned()))
            .cloned()
            .unwrap_or(Shape::Var)
    }

    /// A `//line` directive before the next statement, which Go's stack
    /// traces then name by the Flick source of `span`.
    fn line(&mut self, span: Span) {
        if let Some(path) = self.input.paths.get(self.module) {
            let starts = self.input.lines[span.file.index() as usize];
            let line = starts.partition_point(|&start| start <= span.start);
            let line = u32::try_from(line).expect("fewer than 2^32 lines");
            self.buf.push(directive(self.a, path, line));
            self.lines += 1;
        }
    }

    /// Notes that the code reads a top-level value of `module`.
    fn reads(&mut self, module: &str) {
        if module != self.module {
            self.modules.insert(module.to_owned());
        }
    }

    /// Binds the dictionaries `shown` to fresh variables; the variables.
    fn bind_givens(&mut self, shown: &[String]) -> Vec<&'a str> {
        shown
            .iter()
            .map(|g| {
                let p = self.a.alloc_str(&format!("d{}", self.givens.len()));
                self.givens.push((g.clone(), p));
                p
            })
            .collect()
    }

    /// Runs `f` with an empty statement list; its statements and result.
    fn block<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> (Vec<Document<'a>>, T) {
        let saved = mem::take(&mut self.buf);
        let result = f(self);
        (mem::replace(&mut self.buf, saved), result)
    }
}
