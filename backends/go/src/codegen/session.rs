//! Replay REPL session compilation on the Go backend (`#1015`).
//!
//! Emits all session phrases `Repl.P1..Repl.Pn` and their reached stdlib
//! modules into one `package main` program, embedding cached serializable
//! `let!` values as Go literals, re-running non-data `let!` bindings and
//! `:handle`/`:provide` wrappers in chronological phrase order, and skipping
//! regeneration of unchanged cached prefix phrase modules.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::mem;

use flick_backend_support::reach::{self, Key};
use flick_ir::{Expr, ExprKind, FileId, ItemKind, Module, Span};
use flick_pretty::{DocumentArena, docvec};

use super::layout::{block, named_again, print, statement};
use super::main_file::{dedup, item_order};
use super::order::collect_shapes;
use super::session_main::emit_session_main;
use super::{
    Gen, Input, RUNTIME_PACKAGE, Unsupported, adt, adt_derive, emit_type_files, go_type, main_file,
    names, own, shape,
};
use crate::inline::imported_packages;

const LET_BANG_UNWRAP: &str = "__repl_let_bang_unwrap";
const LET_BANG_RHS: &str = "__repl_let_bang_rhs";
const LET_BANG_VAL: &str = "__repl_let_bang_val";

/// How a `let!` phrase module is lowered in a replay session program.
#[derive(Debug, Clone)]
pub enum LetBangMode {
    /// Cached serializable plain-data Go literal for `__repl_let_bang_val`.
    Literal(String),
    /// Live evaluation (active `let!` phrase or prior non-data `let!` re-run).
    Live { is_task: bool },
}

/// Chronological action for one phrase module `Repl.P<k>` in `main.go`.
#[derive(Debug, Clone)]
pub enum StepAction {
    /// Declarations or earlier expression (only runs `init_Repl_Pk()`).
    InitOnly,
    /// Prior `:provide` layer wrapping all subsequent phrases.
    Provide { entry: String },
    /// Prior `:handle` handler wrapping all subsequent phrases.
    Handle { entry: String, style: String },
    /// Prior non-data `let!` re-executed in chronological order.
    RerunLetBang,
    /// Active phrase: declaration (including active `:handle` / `:provide`).
    ActiveDecl,
    /// Active phrase: `let!` binding.
    ActiveLetBang,
    /// Active phrase: expression (`it`), optionally task-awaited and/or shown.
    ActiveExpr {
        entry: String,
        is_task: bool,
        show_entry: Option<String>,
    },
}

/// One chronological step in the session program.
#[derive(Debug, Clone)]
pub struct SessionStep {
    pub module: String,
    pub action: StepAction,
}

/// Cached per-phrase metadata from an earlier committed phrase.
#[derive(Debug, Clone)]
pub struct CachedPhraseInput {
    pub file_name: String,
    pub deps: BTreeSet<String>,
    pub go_imports: BTreeSet<String>,
    pub skip_codegen: bool,
}

/// Whole-session replay compilation plan.
pub struct SessionCompilePlan {
    pub steps: Vec<SessionStep>,
    pub let_bangs: BTreeMap<String, LetBangMode>,
    pub cached_phrases: BTreeMap<String, CachedPhraseInput>,
}

/// Per-module metadata recorded for the plugin's per-phrase generation cache.
#[derive(Debug, Clone)]
pub struct ModuleGenMeta {
    pub file_name: String,
    pub deps: BTreeSet<String>,
    pub go_imports: BTreeSet<String>,
    pub has_type_shapes: bool,
    pub skipped: bool,
}

/// Compiled Go replay session output.
pub struct SessionOutput {
    pub files: Vec<(String, String)>,
    pub active_files: Vec<String>,
    pub phrase_meta: BTreeMap<String, ModuleGenMeta>,
    pub diagnostics: Vec<Unsupported>,
    pub packages: Vec<&'static str>,
    pub go_imports: BTreeSet<String>,
}

/// Compiles a whole-session replay Go program for `plan`.
#[allow(clippy::too_many_lines)]
pub fn go_session(input: &Input, plan: &SessionCompilePlan) -> SessionOutput {
    let modules: Vec<&Module> = input.own.iter().chain(input.builtins).copied().collect();
    let modules = &modules[..];
    let decls = go_type::type_decls(input.own, input.builtins);
    let index = reach::index(modules);
    let roots = session_root_keys(input.own, plan);
    let mut diagnostics = Vec::new();
    let (mut reached, missing) = reach::reachable(modules, &index, &roots);
    // Drop skipped internal `let!` items so unreachable helpers (like the
    // infinite-loop `__repl_let_bang_unwrap` or cached RHS) are never emitted.
    reached.retain(|&(m, i)| {
        let module = modules[m];
        !skip_let_bang_item(&module.name, &module.items[i].kind, &plan.let_bangs)
    });
    for module in missing {
        diagnostics.push(Unsupported::new(format!(
            "the module `{module}` of a package is not available on the go target yet"
        )));
    }

    let shapes = collect_shapes(input, modules, &decls, &reached);
    let reached_items = reached
        .iter()
        .map(|&(m, i)| (&*modules[m].name, &modules[m].items[i]));
    let settled = shape::settled(reached_items, &shapes);
    let derived = adt_derive::derived_instances(modules, input.lang);

    let mut files = Vec::new();
    let mut active_files = Vec::new();
    let mut phrase_meta = BTreeMap::new();
    let mut sources = BTreeMap::new();
    let mut go_imports = BTreeSet::new();
    let mut deps: HashMap<String, BTreeSet<String>> = HashMap::new();
    let mut emitted_modules: BTreeSet<String> = BTreeSet::new();
    let mut seen = HashSet::new();
    let (mut owned, mut record_shapes, mut adt_shapes, records, fields) = (
        own::Owned::new(),
        BTreeSet::new(),
        BTreeMap::<adt::AdtShape, adt::AdtOps>::new(),
        own::records(modules, input.lang, &decls),
        own::fields(input.own, input.lang),
    );

    for (m, module) in modules.iter().enumerate() {
        let items: Vec<usize> = (0..module.items.len())
            .filter(|&i| reached.contains(&(m, i)))
            .collect();
        if items.is_empty() || !seen.insert(module.name.clone()) {
            continue;
        }
        emitted_modules.insert(module.name.clone());
        if let Some(cached) = plan.cached_phrases.get(&module.name)
            && cached.skip_codegen
        {
            deps.insert(module.name.clone(), cached.deps.clone());
            go_imports.extend(cached.go_imports.iter().cloned());
            active_files.push(cached.file_name.clone());
            phrase_meta.insert(
                module.name.clone(),
                ModuleGenMeta {
                    file_name: cached.file_name.clone(),
                    deps: cached.deps.clone(),
                    go_imports: cached.go_imports.clone(),
                    has_type_shapes: false,
                    skipped: true,
                },
            );
            continue;
        }
        let arena = DocumentArena::new();
        let mut g = Gen::new(&module.name, &shapes, input, &arena);
        g.settled = Some(&settled);
        g.records = Some(&records);
        g.fields = Some(&fields);
        g.decls = Some(&decls);
        g.derived = Some(&derived);
        let order = item_order(module, &items, &index);
        let code = match plan.let_bangs.get(&module.name) {
            Some(mode) => g.let_bang_module(module, &order, mode),
            None => g.module(module, &order),
        };
        diagnostics.extend((g.errors.into_iter()).map(|(message, span)| Unsupported {
            message,
            span: span.filter(|_| m < input.own.len()),
        }));
        let mod_deps = g.modules;
        let mod_imports: BTreeSet<String> = g.go_imports.into_keys().collect();
        let has_type_shapes = !g.owned.is_empty()
            || !g.record_shapes.is_empty()
            || !g.adt_shapes.is_empty()
            || !g.sources.is_empty();
        deps.insert(module.name.clone(), mod_deps.clone());
        owned.extend(g.owned);
        record_shapes.extend(g.record_shapes);
        for (shape, ops) in g.adt_shapes {
            adt_shapes.entry(shape).or_default().merge(ops);
        }
        sources.extend(g.sources);
        go_imports.extend(mod_imports.iter().cloned());
        let file_name = names::file(&module.name);
        active_files.push(file_name.clone());
        if module.name.starts_with("Repl.") {
            phrase_meta.insert(
                module.name.clone(),
                ModuleGenMeta {
                    file_name: file_name.clone(),
                    deps: mod_deps,
                    go_imports: mod_imports,
                    has_type_shapes,
                    skipped: false,
                },
            );
        }
        files.push((file_name, code));
    }

    let packages = main_file::packages(modules, &reached);
    let zones = main_file::zones(modules, &reached);
    let main_src = emit_session_main(
        input,
        &shapes,
        plan,
        &deps,
        &emitted_modules,
        &packages,
        zones,
    );
    files.push(("main.go".to_owned(), main_src));
    active_files.push("main.go".to_owned());

    for text in sources.values() {
        go_imports.extend(imported_packages(text));
    }
    for name in sources.keys() {
        active_files.push(name.clone());
    }
    files.extend(sources);

    let before_types = files.len();
    emit_type_files(
        &mut files,
        &mut owned,
        &mut record_shapes,
        &mut adt_shapes,
        &records,
        &fields,
    );
    for (path, _) in &files[before_types..] {
        active_files.push(path.clone());
    }
    dedup(&mut diagnostics);
    SessionOutput {
        files,
        active_files,
        phrase_meta,
        diagnostics,
        packages,
        go_imports,
    }
}

/// Name of the generated runtime runner function for a live `let!` phrase module.
pub fn let_bang_runner_name(module: &str) -> String {
    format!("replLetBang_{}", module.replace('.', "_"))
}

fn session_root_keys(own: &[&Module], plan: &SessionCompilePlan) -> Vec<Key> {
    let mut keys = Vec::new();
    for module in own {
        for item in &module.items {
            if skip_let_bang_item(&module.name, &item.kind, &plan.let_bangs) {
                continue;
            }
            match &item.kind {
                ItemKind::Value { name, .. } => {
                    keys.push((module.name.clone(), name.clone()));
                }
                ItemKind::Destructure { pattern, .. } => {
                    let mut binders = Vec::new();
                    pattern.binders(&mut binders);
                    for b in binders {
                        keys.push((module.name.clone(), b.to_owned()));
                    }
                }
                ItemKind::Instance { info, .. } => {
                    keys.push((module.name.clone(), info.name.clone()));
                }
                ItemKind::Foreign(f) => {
                    keys.push((module.name.clone(), f.name.clone()));
                }
                ItemKind::Constructor(_) | ItemKind::Service { .. } => {}
            }
        }
    }
    keys
}

fn skip_let_bang_item(
    module: &str,
    kind: &ItemKind,
    let_bangs: &BTreeMap<String, LetBangMode>,
) -> bool {
    let Some(mode) = let_bangs.get(module) else {
        return false;
    };
    let ItemKind::Value { name, .. } = kind else {
        return false;
    };
    if name == LET_BANG_UNWRAP {
        return true;
    }
    matches!(mode, LetBangMode::Literal(_)) && name == LET_BANG_RHS
}

impl Gen<'_> {
    #[allow(clippy::too_many_lines)]
    fn let_bang_module(&mut self, module: &Module, order: &[usize], mode: &LetBangMode) -> String {
        let a = self.a;
        let (mut extra_imports, mut decls) = (Vec::new(), Vec::new());
        let mut init = Vec::new();
        let mut live_binders = Vec::new();
        (self.groups, self.grouped) = super::loops::groups(self.module, &module.items);

        for &i in order {
            let item = &module.items[i];
            match mode {
                LetBangMode::Literal(lit_expr) => {
                    if let ItemKind::Value { name, .. } = &item.kind
                        && name == LET_BANG_VAL
                    {
                        let var = a.alloc_str(&names::var(self.module, LET_BANG_VAL));
                        decls.push((docvec![a, "var ", var, " flickrt.Value"], false));
                        let lit = a.alloc_str(lit_expr);
                        init.push(statement(a, docvec![a, var, " = ", lit]));
                        continue;
                    }
                    self.item(item, &mut decls, &mut init);
                }
                LetBangMode::Live { .. } => {
                    if let ItemKind::Value { name, .. } = &item.kind {
                        if name == LET_BANG_RHS {
                            self.item(item, &mut decls, &mut init);
                            continue;
                        }
                        if name == LET_BANG_VAL {
                            let var = a.alloc_str(&names::var(self.module, LET_BANG_VAL));
                            decls.push((docvec![a, "var ", var, " flickrt.Value"], false));
                            continue;
                        }
                    }
                    self.item(item, &mut decls, &mut live_binders);
                }
            }
        }

        if let LetBangMode::Live { is_task } = mode {
            let rhs_expr = Expr {
                kind: ExprKind::Global {
                    module: self.module.to_owned(),
                    name: LET_BANG_RHS.to_owned(),
                    type_args: Vec::new(),
                },
                ty: None,
                span: Span::new(FileId::new(0), 0, 0),
            };
            let (mut rhs_stmts, rhs_code) = self.block(|g| g.expr(&rhs_expr));
            let val_var = a.alloc_str(&names::var(self.module, LET_BANG_VAL));
            let init_fn = a.alloc_str(&names::init(self.module));
            let mut body_stmts = vec![statement(a, docvec![a, init_fn, "()"])];
            body_stmts.append(&mut rhs_stmts);
            if *is_task {
                body_stmts.push(statement(
                    a,
                    docvec![a, "v := flickrt.Run(fb, ", rhs_code, ")"],
                ));
            } else {
                body_stmts.push(statement(a, docvec![a, "v := ", rhs_code]));
            }
            body_stmts.push(statement(a, docvec![a, val_var, " = v"]));
            body_stmts.append(&mut live_binders);
            body_stmts.push(statement(a, "return v"));
            let runner = a.alloc_str(&let_bang_runner_name(self.module));
            decls.push((
                docvec![
                    a,
                    "func ",
                    runner,
                    "(fb *flickrt.Fiber) flickrt.Value ",
                    block(a, body_stmts)
                ],
                false,
            ));
        }

        decls.extend(self.once_decls().into_iter().map(|decl| (decl, false)));
        let decls = decls.into_iter().map(|(decl, located)| {
            let again = if located {
                named_again(a, names::file(self.module))
            } else {
                a.empty()
            };
            docvec![a, decl, again, a.lines(2)]
        });
        let init_doc = docvec![a, "func ", names::init(self.module), "() ", block(a, init)];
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
        let extra_imports = a.concat(
            extra_imports
                .into_iter()
                .map(|imp| docvec![a, imp, a.lines(2)]),
        );
        print(docvec![
            a,
            "package main",
            a.lines(2),
            "import \"",
            RUNTIME_PACKAGE,
            "\"",
            a.lines(2),
            extra_imports,
            "var _ = flickrt.Unit",
            a.lines(2),
            a.concat(decls),
            init_doc,
            a.line()
        ])
    }
}
