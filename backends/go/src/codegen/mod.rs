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
mod bigint;
mod call;
mod closures;
mod cost;
mod decide;
mod decide_place;
mod derive_ops;
mod direct;
mod effects;
mod expr;
mod file_emit;
mod foreign;
mod foreign_global;
mod foreign_inline;
mod foreign_pkg;
mod foreign_pkg_abi;
mod foreign_pkg_conv;
mod foreign_pkg_spec;
mod foreign_sig;
mod generate;
mod go_type;
#[cfg(test)]
mod go_type_tests;
mod handle;
mod hash_spec;
mod input;
mod inspect;
mod items;
mod layout;
mod list_cb_emit;
mod list_conv;
mod list_fold;
mod list_loops;
mod list_ops;
mod list_ops_cb;
mod list_ops_more;
mod list_ops_search;
mod list_spec;
mod list_typed;
mod list_typed_loops;
mod loops;
mod main_file;
pub(crate) mod names;
mod once;
mod opt_builtin;
mod opt_repr;
mod order;
mod own;
mod pattern;
mod pattern_or;
mod predict;
mod record;
mod record_emit;
mod record_expr;
#[cfg(test)]
mod record_overlay_tests;
mod runtime;
mod scalar_ops;
pub mod session;
mod session_main;
mod shape;
mod slot_ops;
mod slot_opt_ops;
mod stmt;
mod storage;
mod tuple;
mod tuple_emit;
mod typed;

pub(crate) use adt_derive::{DerivedInstances, derived_instances};
pub use cost::{GO_MODULE_GROWTH_BUDGET_BYTES, GoInlineCost, ModuleSizeEntry, ModuleSizeReport};
pub(crate) use derive_ops::is_native_derived_eq_ord_hash;
pub use foreign::{Bindings, is_relative};
pub(crate) use go_type::{TypeDecls, type_decls};
pub use input::Input;
pub use inspect::{go_module, go_module_release};
pub use list_conv::{ListConvDirection, ListConversionSite};
pub use main_file::OPTIONAL;
pub use runtime::{
    GO_BINDING_TABLES, GO_MOD, GO_SUM, PACKAGES, Package, RUNTIME, go_mod, go_mod_with_deps,
    merge_go_sum, reachable_runtime,
};
pub(crate) use scalar_ops::is_scalar_method_head;
pub use shape::Types;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::{mem, slice};

use file_emit::{InitMode, emit_type_files, finish_output, main_run_call, root_keys};
use flick_pretty::{Document, DocumentArena, Documentable};

use flick_backend_support::reach;
use flick_backend_support::suites::suite_name;
use flick_ir::{Module, Span};
use layout::{Code, StmtItem, call, directive, list, statement};
use main_file::{dedup, item_order};
use order::collect_shapes;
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
    /// Recorded `[]T <-> []flickrt.Value` list boundary conversions across reached modules.
    pub list_conversions: Vec<ListConversionSite>,
}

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
    let modules: Vec<&Module> = input.own.iter().chain(input.builtins).copied().collect();
    let modules = &modules[..];
    let decls = go_type::type_decls(input.own, input.builtins);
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
    let unit = a.text("flickrt.Unit");
    let start = call(a, names::func(&main.0, &main.1), [fb, unit]);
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
    let settled = shape::settled(reached_items, &shapes);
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
        order::TypeShapes::default(),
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

/// The code generator of one module, building documents in `a`.
struct Gen<'a> {
    a: &'a DocumentArena<'a>,
    module: &'a str,
    specialized: bool,
    init_mode: InitMode,
    has_init: bool,
    shapes: &'a HashMap<Key, Shape>,
    /// The program: its modules, the data of the build and its lang items.
    input: &'a Input<'a>,
    /// Statements and deferred unused-variable guards of the block being emitted.
    buf: Vec<StmtItem<'a>>,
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
    /// Erased `flickrt.Value` loop element temporaries from which immutable
    /// locals were unboxed, reused directly in `Want::Value` position.
    raw_origins: HashMap<String, &'a str>,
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
    record_shapes: BTreeMap<record::RecordShape, adt::AdtOps>,
    /// Closed ADT shapes referenced by the module's generated Go code and requested helpers.
    adt_shapes: BTreeMap<adt::AdtShape, adt::AdtOps>,
    /// Concrete tuple shapes referenced by the module's generated Go code and requested helpers.
    tuple_shapes: BTreeMap<tuple::TupleShape, adt::AdtOps>,
    /// Extra Go package imports collected while emitting qualified global bindings:
    /// `import_path -> local package identifier`.
    go_imports: BTreeMap<String, String>,
    /// Package identifiers already claimed by imports in this Go file.
    go_import_idents: HashSet<String>,
    /// Ordered `(optional_alias, import_path)` declarations added during emission.
    go_extra_imports: Vec<(Option<String>, String)>,
    conv: list_conv::ConvTracker,
    list_conversions: Vec<ListConversionSite>,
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
            specialized: false,
            init_mode: InitMode::ModuleWhenNonEmpty,
            has_init: false,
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
            raw_origins: HashMap::new(),
            once: Vec::new(),
            settled: None,
            returns: None,
            owned: own::Owned::new(),
            records: None,
            fields: None,
            decls: None,
            derived: None,
            record_shapes: BTreeMap::new(),
            adt_shapes: BTreeMap::new(),
            tuple_shapes: BTreeMap::new(),
            go_imports: BTreeMap::new(),
            go_import_idents: HashSet::new(),
            go_extra_imports: Vec::new(),
            conv: list_conv::ConvTracker::default(),
            list_conversions: Vec::new(),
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
        self.buf.push(StmtItem::Doc(stmt));
    }

    /// Defers a `_ = ident` guard, emitted only if `ident` has zero reads in
    /// the enclosing lexical Go block.
    fn emit_guard(&mut self, ident: &'a str) {
        self.buf.push(StmtItem::Guard(ident));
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
            .unwrap_or(Shape::Var(None))
    }

    /// A `//line` directive before the next statement, which Go's stack
    /// traces then name by the Flick source of `span`.
    fn line(&mut self, span: Span) {
        self.conv.span = Some(span);
        if let Some(path) = self.input.paths.get(self.module) {
            let starts = self.input.lines[span.file.index() as usize];
            let line = starts.partition_point(|&start| start <= span.start);
            let line = u32::try_from(line).expect("fewer than 2^32 lines");
            self.buf.push(StmtItem::Doc(directive(self.a, path, line)));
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
    fn block<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> (Vec<StmtItem<'a>>, T) {
        let saved = mem::take(&mut self.buf);
        let result = f(self);
        (mem::replace(&mut self.buf, saved), result)
    }
}
