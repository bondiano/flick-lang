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
mod adt_derive_match;
mod adt_emit;
mod adt_gen;
mod adt_ops_emit;
mod adt_ptr;
#[cfg(test)]
mod adt_ptr_tests;
mod adt_slot;
mod apply;
mod arith;
pub(crate) mod around;
mod bigint;
mod bindings;
mod call;
mod chains;
mod closures;
mod compile;
mod const_inline;
mod cost;
mod decide;
mod decide_place;
mod decide_switch;
mod decide_tree;
mod derive_ops;
mod direct;
mod effects;
mod expr;
mod expr_tail;
mod file_emit;
mod foreign;
mod foreign_global;
mod foreign_inline;
mod foreign_pkg;
mod foreign_pkg_abi;
mod foreign_pkg_conv;
mod foreign_pkg_loan;
mod foreign_pkg_spec;
mod foreign_sig;
mod fun_call;
mod fun_lambda;
mod fun_repr;
#[cfg(test)]
mod fun_repr_tests;
mod generate;
mod global;
mod go_type;
#[cfg(test)]
mod go_type_tests;
mod handle;
mod hash_ops;
mod hash_ops_bulk;
mod hash_ops_mut;
mod hash_spec;
mod hashring_ops;
mod input;
mod inspect;
mod items;
mod layout;
mod list_cb_emit;
mod list_conv;
mod list_fold;
mod list_get_match;
mod list_lit_cmp;
mod list_loops;
mod list_ops;
mod list_ops_cb;
mod list_ops_get;
mod list_ops_more;
mod list_ops_search;
mod list_spec;
mod list_tail;
mod list_typed;
mod list_typed_loops;
mod list_typed_range;
mod list_use;
mod list_use_app;
mod local_array;
mod local_array_typed;
mod local_fun;
mod local_fun_plan;
#[cfg(test)]
mod local_fun_tests;
mod loops;
mod main_file;
mod module_emit;
pub(crate) mod names;
mod once;
mod operands;
mod opt_builtin;
mod opt_repr;
mod order;
pub mod outline;
mod own;
pub mod packages;
mod pattern;
mod pattern_or;
mod predict;
mod record;
mod record_emit;
mod record_expr;
#[cfg(test)]
mod record_overlay_tests;
mod ref_local;
mod runtime;
mod runtime_fast;
mod scalar_ops;
mod schema_json_call;
mod schema_json_emit;
mod schema_json_match;
mod schema_json_match_emit;
mod schema_json_parse_emit;
mod schema_json_val_emit;
mod schema_plan;
mod schema_resolve;
pub mod session;
mod session_main;
mod shape;
mod show_arg;
mod single_fiber;
mod slot_ops;
mod slot_opt_derive;
mod slot_opt_ops;
mod slot_typed;
mod sources;
mod stmt;
mod storage;
mod stream_fuse;
mod stream_fuse_cb;
mod stream_fuse_emit;
mod string_chars;
mod transient;
mod transient_emit;
mod transient_ops;
mod trie_ops;
mod trie_ops_cb;
mod tuple;
mod tuple_emit;
mod tuple_subst;
mod typed;
pub mod units;

pub(crate) use adt_derive::DerivedInstances;
pub use bindings::Bindings;
pub use compile::{go, go_release};
#[cfg(feature = "component")]
pub(crate) use const_inline::inline_value_hoisted_constants;
pub use cost::{GO_MODULE_GROWTH_BUDGET_BYTES, GoInlineCost, ModuleSizeEntry, ModuleSizeReport};
pub(crate) use derive_ops::is_native_derived_eq_ord_hash;
pub use foreign::is_relative;
#[cfg(feature = "component")]
pub(crate) use go_type::TypeDeclInfo;
pub(crate) use go_type::TypeDecls;
pub use input::Input;
pub use inspect::{go_module, go_module_release};
pub use list_conv::{ListConvDirection, ListConversionSite};
pub use main_file::OPTIONAL;
pub use runtime::{
    GO_MOD, GO_SUM, PACKAGES, Package, RUNTIME, RuntimeUse, go_mod, go_mod_with_deps, merge_go_sum,
    reachable_runtime,
};
pub(crate) use scalar_ops::is_scalar_method_head;
pub use shape::Types;
#[cfg(feature = "component")]
pub(crate) use single_fiber::may_spawn;
pub use sources::{go_sources, go_sources_release};

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::mem;

use file_emit::{InitMode, emit_type_files};
use flick_pretty::{Document, DocumentArena, Documentable};

use crate::specialize::home;
use flick_backend_support::opt::TransientPlan;
use flick_backend_support::ownership::ModuleOwnershipPlan;
use flick_backend_support::reach::Key;
use flick_ir::Span;
use layout::{Code, StmtItem, directive, statement};
use main_file::dedup;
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

/// Synchronization mode chosen for `Ref` cells in the compiled Go program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum RefSync {
    /// Concurrent lock-free atomics (`atomic.Uint64` / `atomic.Pointer[Value]`).
    Concurrent,
    /// Whole release program provably executes on a single fiber: plain slots.
    SingleFiber,
}

/// The code generator of one module, building documents in `a`.
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent module and loop codegen mode flags"
)]
struct Gen<'a> {
    a: &'a DocumentArena<'a>,
    module: &'a str,
    specialized: bool,
    /// The current definition's goal, independent of the module's calling convention.
    optimize: Option<flick_ir::OptimizeMode>,
    ref_sync: RefSync,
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
    /// Whether the current function body read `self.context`, used to omit
    /// `*flickrt.Fiber` on pure local functions whose body never uses it.
    uses_context: Cell<bool>,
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
    /// In-scope local `Stmt::Fun` bindings emitted as typed Go function variables.
    local_funcs: HashMap<String, local_fun::LocalFunc<'a>>,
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
    derived: Option<&'a adt_derive::DerivedInstances<'a>>,
    /// Closed record shapes referenced by the module's generated Go code.
    record_shapes: BTreeMap<record::RecordShape, adt::AdtOps>,
    /// Closed ADT shapes referenced by the module's generated Go code and requested helpers.
    adt_shapes: BTreeMap<adt::AdtShape, adt::AdtOps>,
    /// Concrete tuple shapes referenced by the module's generated Go code and requested helpers.
    tuple_shapes: BTreeMap<tuple::TupleShape, adt::AdtOps>,
    /// Compiled typed Schema JSON codec plans referenced by the module's generated Go code.
    schema_json_plans: BTreeMap<schema_plan::SchemaPlan, schema_plan::SchemaJsonOps>,
    /// Function-local `Schema` bindings resolved to static `SchemaPlan`s.
    local_schemas: HashMap<String, schema_plan::SchemaPlan>,
    /// Function-local JSON `Codec` bindings resolved to static `SchemaPlan`s.
    local_codecs: HashMap<String, schema_plan::SchemaPlan>,
    /// Locals bound to pre-stringified JSON text inside fused `encode_result` + `Json.stringify` arms.
    json_stringified_locals: HashMap<String, &'a str>,
    /// Extra Go package imports collected while emitting qualified global bindings:
    /// `import_path -> local package identifier`.
    go_imports: BTreeMap<String, String>,
    /// Package identifiers already claimed by imports in this Go file.
    go_import_idents: HashSet<String>,
    /// Ordered `(optional_alias, import_path)` declarations added during emission.
    go_extra_imports: Vec<(Option<String>, String)>,
    conv: list_conv::ConvTracker,
    list_conversions: Vec<ListConversionSite>,
    /// Zero-context instance names in `self.module` whose dictionary variable
    /// and initializer are omitted because no live Go code references them.
    skip_instance_dicts: Option<&'a BTreeMap<String, Vec<Key>>>,
    /// Zero-context instance dictionaries `(module, name)` referenced by
    /// emitted Go code in `self.module`.
    used_instance_dicts: HashSet<Key>,
    /// Approved automatic transient-session plan for the current module (`#1055`).
    transient_plan: TransientPlan,
    /// Validated ownership, loan, and exclusivity plan for the current module (`#1678`).
    ownership_plan: ModuleOwnershipPlan,
    /// Currently open `let mut` / alias transient sessions in lexical scope.
    active_sessions: HashMap<String, transient_emit::ActiveSession<'a>>,
    /// Function-local non-escaping scalar `Ref` bindings lowered to plain Go vars.
    scalar_refs: HashMap<String, arith::Native>,
    /// Whether emission is currently inside a Go `for` loop body.
    in_go_loop: bool,
    /// Active single-level `ControlLoop` frames emitting direct Go `break`/`continue`.
    direct_loops: Vec<stmt::DirectLoopFrame<'a>>,
    /// Nesting depth of Go `for` / `switch` statements that intercept unlabeled
    /// `break` or `continue` (match `for` loops, Go `switch`, direct loops).
    break_barrier_depth: usize,
    /// Inline expression nesting depth in the current statement, used to spill
    /// deep call/operator arguments to temporaries so Go output stays linear (#2382).
    expr_depth: u16,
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
            optimize: None,
            specialized: false,
            ref_sync: RefSync::Concurrent,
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
            uses_context: Cell::new(false),
            tail: None,
            groups: Vec::new(),
            grouped: HashMap::new(),
            sources: BTreeMap::new(),
            go_types: HashMap::new(),
            local_funcs: HashMap::new(),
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
            schema_json_plans: BTreeMap::new(),
            local_schemas: HashMap::new(),
            local_codecs: HashMap::new(),
            json_stringified_locals: HashMap::new(),
            go_imports: BTreeMap::new(),
            go_import_idents: HashSet::new(),
            go_extra_imports: Vec::new(),
            conv: list_conv::ConvTracker::default(),
            list_conversions: Vec::new(),
            skip_instance_dicts: None,
            used_instance_dicts: HashSet::new(),
            transient_plan: TransientPlan::empty(),
            ownership_plan: ModuleOwnershipPlan::empty(),
            active_sessions: HashMap::new(),
            scalar_refs: HashMap::new(),
            in_go_loop: false,
            direct_loops: Vec::new(),
            break_barrier_depth: 0,
            expr_depth: 0,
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
        self.uses_context.set(true);
        self.a.text(self.context.unwrap_or("nil"))
    }

    /// The hidden execution context identifier as a `&'static str`.
    fn context_name(&self) -> &'static str {
        self.uses_context.set(true);
        self.context.unwrap_or("nil")
    }

    /// The fiber in scope, or a fresh local fiber derived from the hidden
    /// execution context when a pure function runs a pure-residual runtime op
    /// (such as `Effect.exit`, `Layer.run`, `Scope.run`, or a closed `try`).
    fn fiber_doc(&self) -> Document<'a> {
        match self.fiber {
            Some(fb) => self.a.text(fb),
            None => layout::call(self.a, "flickrt.LocalStateContext", [self.context()]),
        }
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
        if let Some(d) = self.line_directive(span) {
            self.buf.push(StmtItem::Doc(d));
        }
    }

    /// A `//line` directive naming the Flick line of `span`, in a module
    /// with a source path.
    fn line_directive(&mut self, span: Span) -> Option<Document<'a>> {
        // the code of an instance is that of the module of its function
        let path = self.input.paths.get(home(self.module, &self.conv.item))?;
        let line = line_in(self.input.lines[span.file.index() as usize], span);
        let line = u32::try_from(line).expect("fewer than 2^32 lines");
        self.lines += 1;
        Some(directive(self.a, path, line))
    }

    fn same_line(&self, a: Span, b: Span) -> bool {
        let starts = self.input.lines.get(a.file.index() as usize);
        a == b
            || a.file == b.file
                && starts.is_some_and(|starts| line_in(starts, a) == line_in(starts, b))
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
        let saved_depth = mem::replace(&mut self.expr_depth, 0);
        let result = f(self);
        self.expr_depth = saved_depth;
        (mem::replace(&mut self.buf, saved), result)
    }
}

impl Gen<'_> {
    fn optimize_body(&self) -> bool {
        self.specialized && self.optimize != Some(flick_ir::OptimizeMode::None)
    }

    fn expand_loops(&self) -> bool {
        self.optimize_body() && self.optimize != Some(flick_ir::OptimizeMode::Size)
    }
}

/// The line of `span` in the file whose lines begin at `starts`.
fn line_in(starts: &[u32], span: Span) -> usize {
    starts.partition_point(|&start| start <= span.start)
}
