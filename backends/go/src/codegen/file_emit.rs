//! Module file assembly, conditional `flickrt` import emission, and final
//! Go program output packaging.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::mem;

use flick_backend_support::reach::{self, Key};
use flick_ir::{Binding, Item, ItemKind, Module};
use flick_pretty::{Document, DocumentArena, docvec};

use super::items::Decls;
use super::layout::{block, call, named_again, print, statement};
use super::main_file::{dedup, init_call, initialization_order, module_inits};
use super::order::{TypeShapes, has_initializer};
use super::shape::Shape;
use super::{
    Gen, Input, Output, RUNTIME_PACKAGE, Unsupported, adt_emit, loops, main_file, names, order,
    own, record_emit, schema_json_emit, tuple_emit,
};
use crate::inline::{imported_packages, uses_package_ident};

/// How top-level module initialization functions are emitted.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum InitMode {
    /// Emit per-item `Init_M_<i>()` functions for non-empty item initializers.
    PerItem,
    /// Emit `Init_M()` only when the module has at least one init statement.
    ModuleWhenNonEmpty,
    /// Always emit `Init_M()`, even when empty (used by REPL session modules).
    ModuleAlways,
}

impl<'a> Gen<'a> {
    /// The Go file of `module` with the items at `order`.
    pub(super) fn module(&mut self, module: &Module, order: &[usize]) -> String {
        let a = self.a;
        let has_inline = order.iter().any(|&i| {
            matches!(
                module.items[i].kind,
                ItemKind::Foreign(ref f) if matches!(f.binding, Binding::Inline(_))
            )
        });
        let (extra_imports, mut decls) = if has_inline {
            self.preambles(&module.preambles)
        } else {
            (Vec::new(), Vec::new())
        };
        let mut init = Vec::new();
        (self.groups, self.grouped) = loops::groups(self.module, &module.items);
        // every member of a group reaches the others: all are reached or none
        for g in 0..self.groups.len() {
            if order.contains(&self.groups[g].first()) {
                let lines = self.lines;
                let decl = self.group(g, &module.items);
                decls.push((decl, self.lines > lines));
            }
        }
        for &i in order {
            if self.init_mode == InitMode::PerItem {
                let mut statements = Vec::new();
                self.item(&module.items[i], &mut decls, &mut statements);
                if !statements.is_empty() {
                    let initializer = docvec![
                        a,
                        "func ",
                        names::item_init(self.module, &named(&module.items[i])),
                        "() ",
                        block(a, statements)
                    ];
                    decls.push((initializer, false));
                }
            } else {
                self.item(&module.items[i], &mut decls, &mut init);
            }
        }
        decls.extend(self.once_decls().into_iter().map(|decl| (decl, false)));
        let emit_init = match self.init_mode {
            InitMode::PerItem => false,
            InitMode::ModuleWhenNonEmpty => !init.is_empty(),
            InitMode::ModuleAlways => true,
        };
        self.has_init = emit_init;
        let init_doc =
            emit_init.then(|| docvec![a, "func ", names::init(self.module), "() ", block(a, init)]);
        self.render_go_file(extra_imports, decls, init_doc)
    }

    /// Formats only the dictionary variables, per-item initializers, and any
    /// newly created `once` helpers for live zero-context instances in `indices`.
    pub(super) fn live_instance_dict_decls(
        &mut self,
        module: &Module,
        indices: &[usize],
    ) -> String {
        let a = self.a;
        let prev_once = self.once.len();
        let mut decls = Vec::new();
        for &i in indices {
            let item = &module.items[i];
            let ItemKind::Instance { info, methods } = &item.kind else {
                continue;
            };
            let mut statements = Vec::new();
            self.instance_dict_only(info, methods, item.span, &mut decls, &mut statements);
            if !statements.is_empty() {
                let initializer = docvec![
                    a,
                    "func ",
                    names::item_init(self.module, &named(&module.items[i])),
                    "() ",
                    block(a, statements)
                ];
                decls.push((initializer, false));
            }
        }
        let sections: Vec<Document<'a>> = decls
            .into_iter()
            .map(|(decl, _)| decl)
            .chain(self.once_decls_from(prev_once))
            .collect();
        if sections.is_empty() {
            return String::new();
        }
        print(docvec![a, a.join(sections, a.lines(2)), a.line()])
    }

    /// Formats a Go module file, emitting `import "flick.app/flickrt"` only
    /// when `flickrt.` is actually referenced outside imports and preserving
    /// exact line numbers for `//line` restoration directives.
    pub(super) fn render_go_file(
        &mut self,
        mut extra_imports: Vec<Document<'a>>,
        decls: Decls<'a>,
        init_doc: Option<Document<'a>>,
    ) -> String {
        let a = self.a;
        for (alias, path) in mem::take(&mut self.go_extra_imports) {
            let path_lit = names::string(&path);
            let doc = match alias {
                Some(alias) => docvec![
                    a,
                    "import ",
                    a.alloc_str(&alias),
                    " ",
                    a.alloc_str(&path_lit)
                ],
                None => docvec![a, "import ", a.alloc_str(&path_lit)],
            };
            extra_imports.push(doc);
        }
        let decl_docs: Vec<Document<'a>> = decls
            .into_iter()
            .map(|(decl, located)| {
                // the lines after a `//line` count from it: name the Go file again
                let again = if located {
                    named_again(a, names::file(self.module))
                } else {
                    a.empty()
                };
                docvec![a, decl, again]
            })
            .collect();
        let build = |include_runtime: bool, include_big: bool| {
            let mut sections = Vec::with_capacity(3 + extra_imports.len() + decl_docs.len() + 1);
            sections.push(a.text("package main"));
            if include_big {
                sections.push(a.text("import \"math/big\""));
            }
            if include_runtime {
                sections.push(docvec![a, "import \"", RUNTIME_PACKAGE, "\""]);
            }
            sections.extend(extra_imports.iter().copied());
            sections.extend(decl_docs.iter().copied());
            if let Some(init_doc) = init_doc {
                sections.push(init_doc);
            }
            docvec![a, a.join(sections, a.lines(2)), a.line()]
        };
        let try_runtime = !self.go_import_idents.contains("flickrt");
        let first = print(build(try_runtime, false));
        let need_runtime = try_runtime && uses_package_ident(&first, "flickrt");
        let need_big = !self.go_import_idents.contains("big") && uses_package_ident(&first, "big");
        if need_runtime == try_runtime && !need_big {
            first
        } else {
            print(build(need_runtime, need_big))
        }
    }
}

/// Entry file emitted for the compiled Go module.
pub(super) enum EntryFile<'a> {
    /// Executable program entry (`main.go`) calling `flickrt.Main`.
    Main(Document<'a>),
    /// Source-only library entry (`init.go`) calling module initializers via `flickInit`.
    Init(Vec<Document<'a>>),
}

#[allow(clippy::too_many_arguments)]
pub(super) fn finish_output<'a>(
    a: &'a DocumentArena<'a>,
    modules: &[&Module],
    reached: &HashSet<(usize, usize)>,
    entry_file: EntryFile<'a>,
    mut files: Vec<(String, String)>,
    sources: BTreeMap<String, String>,
    mut type_shapes: TypeShapes,
    records: &own::Records,
    fields: &own::CtorFields,
    mut diagnostics: Vec<Unsupported>,
    mut go_imports: BTreeSet<String>,
    list_conversions: Vec<super::ListConversionSite>,
) -> Output {
    let packages = main_file::packages(modules, reached);
    let zones = main_file::zones(modules, reached);
    match entry_file {
        EntryFile::Main(run) => files.push((
            "main.go".to_owned(),
            main_file::main_go(a, run, &packages, zones),
        )),
        EntryFile::Init(inits) => files.push((
            "init.go".to_owned(),
            main_file::init_go(a, inits, &packages, zones),
        )),
    }
    for text in sources.values() {
        go_imports.extend(imported_packages(text));
    }
    files.extend(sources);
    emit_type_files(&mut files, &mut type_shapes, records, fields);
    dedup(&mut diagnostics);
    Output {
        files,
        diagnostics,
        packages,
        go_imports,
        list_conversions,
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn init_calls<'a>(
    a: &'a DocumentArena<'a>,
    modules: &[&Module],
    shapes: &HashMap<Key, Shape>,
    index: &HashMap<Key, (usize, usize)>,
    reached: &HashSet<(usize, usize)>,
    skipped_instance_dicts: &HashSet<(usize, usize)>,
    item_initializers: bool,
    roots: &[String],
    deps: &HashMap<String, BTreeSet<String>>,
    has_init: &HashSet<String>,
) -> Vec<Document<'a>> {
    if item_initializers {
        initialization_order(modules, index, reached)
            .into_iter()
            .filter(|&(m, i)| {
                !skipped_instance_dicts.contains(&(m, i))
                    && has_initializer(&modules[m].name, &modules[m].items[i].kind, shapes)
            })
            .map(|(m, i)| {
                let item = named(&modules[m].items[i]);
                init_call(a, names::item_init(&modules[m].name, &item))
            })
            .collect()
    } else {
        module_inits(a, roots, deps, |m| has_init.contains(m))
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn main_run_call<'a>(
    a: &'a DocumentArena<'a>,
    modules: &[&Module],
    shapes: &HashMap<Key, Shape>,
    index: &HashMap<Key, (usize, usize)>,
    reached: &HashSet<(usize, usize)>,
    skipped_instance_dicts: &HashSet<(usize, usize)>,
    item_initializers: bool,
    roots: &[String],
    deps: &HashMap<String, BTreeSet<String>>,
    has_init: &HashSet<String>,
    start: Document<'a>,
) -> Document<'a> {
    let inits = init_calls(
        a,
        modules,
        shapes,
        index,
        reached,
        skipped_instance_dicts,
        item_initializers,
        roots,
        deps,
        has_init,
    );
    run_call(a, inits, start)
}

/// The first name `item` defines, which its initializer has.
fn named(item: &Item) -> String {
    reach::defined(item).into_iter().next().unwrap_or_default()
}

/// The run of a program: its initializers, then `start`.
pub(super) fn run_call<'a>(
    a: &'a DocumentArena<'a>,
    inits: Vec<Document<'a>>,
    start: Document<'a>,
) -> Document<'a> {
    let run = block(a, inits.into_iter().chain([statement(a, start)]));
    call(
        a,
        "flickrt.Main",
        [docvec![a, "func(fb *flickrt.Fiber) ", run]],
    )
}

pub(super) fn root_keys(input: &Input, roots: &[String]) -> Vec<Key> {
    if !input.test && input.suites.is_empty() {
        vec![(input.entry.to_owned(), "main".to_owned())]
    } else {
        roots
            .iter()
            .map(|m| (m.clone(), "tests".to_owned()))
            .collect()
    }
}

pub(super) fn emit_type_files(
    files: &mut Vec<(String, String)>,
    ts: &mut TypeShapes,
    records: &own::Records,
    fields: &own::CtorFields,
) {
    order::close_shapes(ts, records, fields);
    if !ts.owned.is_empty() {
        files.push(("own_types.go".to_owned(), own::file(&ts.owned)));
    }
    if !ts.record_shapes.is_empty() {
        files.push((
            "record_types.go".to_owned(),
            record_emit::file(&ts.record_shapes),
        ));
    }
    if !ts.tuple_shapes.is_empty() {
        files.push((
            "tuple_types.go".to_owned(),
            tuple_emit::file(&ts.tuple_shapes),
        ));
    }
    if !ts.adt_shapes.is_empty() {
        files.push((
            "adt_types.go".to_owned(),
            adt_emit::file(&ts.adt_shapes, records, fields),
        ));
    }
    if !ts.schema_json_plans.is_empty() {
        files.push((
            "schema_json.go".to_owned(),
            schema_json_emit::file(&ts.schema_json_plans),
        ));
    }
}
