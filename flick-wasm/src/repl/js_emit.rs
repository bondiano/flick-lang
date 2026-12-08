//! Per-phrase `rt` JavaScript chunk emission for [`super::ReplSession`].
//!
//! Mirrors `backends/js/src/component/session.rs` directly over
//! `flick_backend_js::codegen::js` so the browser JS worker engine receives
//! identical ESM chunks (`export let it; export const __repl_eval_it = ...`,
//! `export const __repl_let_bang_commit = ...`) plus reachable built-in modules.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::mem;

use flick_backend_js::codegen::{self, EffectBridge, Known, Labels, Options, ident};
use flick_core::build;
use flick_core::ir::{self, Expr, ExprKind, Item, ItemKind, Lit, Module, Param, Pat, Stage, Stmt};
use flick_core::project::Compilation;
use flick_core::types::NativeOverrideEnv;

const LET_BANG_UNWRAP: &str = "__repl_let_bang_unwrap";
const LET_BANG_VAL: &str = "__repl_let_bang_val";
const LET_BANG_EXTRACT: &str = "__repl_let_bang_extract";
const EVAL_HELPER: &str = "__repl_eval";
const EVAL_IT_ENTRY: &str = "__repl_eval_it";

/// Kind of REPL phrase being emitted to JavaScript.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum PhraseEmitKind {
    Expression,
    Declaration,
    LetBang,
    SessionCommand,
}

/// Emitted `rt` JavaScript payload for one committed REPL phrase.
pub(super) struct EmittedJsChunk {
    pub(super) module: String,
    pub(super) path: String,
    pub(super) code: String,
    pub(super) imports: Vec<String>,
    pub(super) entry_symbol: Option<String>,
    pub(super) builtins: BTreeMap<String, String>,
    pub(super) emitted_builtin_names: Vec<String>,
}

/// Emits the `rt` JS chunk for `phrase_module` and any newly reachable built-in
/// modules not yet listed in `emitted_builtins`.
#[expect(clippy::too_many_arguments, reason = "REPL JS phrase emit context")]
pub(super) fn emit_js_phrase(
    compilation: &Compilation,
    phrase_module: &str,
    kind: PhraseEmitKind,
    is_task: bool,
    entry: Option<&str>,
    let_bang_binders: &[String],
    prior_phrase_paths: &[(String, String)],
    chunk_seq: u64,
    emitted_builtins: &BTreeSet<String>,
) -> Result<EmittedJsChunk, String> {
    let mut modules = build_js_module_closure(compilation, emitted_builtins);
    let Some(phrase_pos) = modules.iter().position(|m| m.name == phrase_module) else {
        return Err(format!(
            "phrase IR does not contain module `{phrase_module}`"
        ));
    };

    let mut extra_tail = String::new();
    let mut entry_symbol = entry.map(str::to_owned);

    if kind == PhraseEmitKind::LetBang {
        let binders = rewrite_let_bang(&mut modules[phrase_pos], let_bang_binders);
        append_let_bang_commit(&mut extra_tail, &binders);
    } else if kind == PhraseEmitKind::Expression
        && !is_task
        && entry == Some("it")
        && rewrite_pure_expression(&mut modules[phrase_pos])
    {
        extra_tail.push_str("\nexport let it;\nexport const ");
        extra_tail.push_str(EVAL_IT_ENTRY);
        extra_tail.push_str(" = () => {\n  it = ");
        extra_tail.push_str(EVAL_HELPER);
        extra_tail.push_str("(undefined);\n  return it;\n};\n");
        entry_symbol = Some(EVAL_IT_ENTRY.to_owned());
    }

    let phrase_path = format!("{}_c{chunk_seq}.js", phrase_module.replace('.', "/"));
    let lang_items = ir::lang_items();
    let lang = Known::of(&lang_items);
    let builtin_names: Vec<&str> = modules
        .iter()
        .filter(|m| m.name != phrase_module)
        .map(|m| m.name.as_str())
        .collect();
    let paths = build_session_paths(&modules, phrase_module, &phrase_path, prior_phrase_paths);
    let packages = BTreeMap::new();
    let workers = HashMap::new();
    let direct = HashSet::new();
    let adapter_stubs = codegen::collect_adapter_stubs(&modules, &[], true, EffectBridge::Absent);

    let options = Options {
        builtins: &builtin_names,
        paths: Some(&paths),
        packages: &packages,
        resolved: &[],
        typescript: None,
        release: false,
        workers: &workers,
        direct: &direct,
        labels: Labels::None,
        rt: true,
        effect_bridge: EffectBridge::Absent,
        lang: &lang,
        adapter_stubs: Some(&adapter_stubs),
        types: None,
        sync_foreigns: None,
    };

    let phrase_out = codegen::js(&modules[phrase_pos], &options);
    let mut code = phrase_out.code;
    if !extra_tail.is_empty() {
        code.push_str(&extra_tail);
    }
    let imports = phrase_out.imports;

    let (builtins, emitted_builtin_names) = emit_reachable_builtins(
        &modules,
        phrase_module,
        &imports,
        emitted_builtins,
        &options,
    );

    Ok(EmittedJsChunk {
        module: phrase_module.to_owned(),
        path: phrase_path,
        code,
        imports,
        entry_symbol,
        builtins,
        emitted_builtin_names,
    })
}

fn browser_js_env() -> NativeOverrideEnv {
    let mut env = NativeOverrideEnv::official_js();
    let mut tags = BTreeSet::new();
    tags.insert("js".to_owned());
    tags.insert("rt".to_owned());
    tags.insert("browser".to_owned());
    env.active_tags = Some(tags);
    env
}

fn build_js_module_closure(
    compilation: &Compilation,
    emitted_builtins: &BTreeSet<String>,
) -> Vec<Module> {
    let builtins = build::builtin_bundle_of(false);
    let builtin_index: BTreeMap<&str, usize> = builtins
        .modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.name.as_str(), i))
        .collect();
    let js_env = browser_js_env();

    let mut own_modules: Vec<Module> = compilation
        .modules
        .iter()
        .map(|m| (*m.ir).clone())
        .collect();
    let own_names: BTreeSet<String> = own_modules.iter().map(|m| m.name.clone()).collect();

    let mut needed: BTreeSet<String> = BTreeSet::new();
    let mut queue: Vec<String> = Vec::new();
    for module in &own_modules {
        for dep in referenced_modules(module) {
            if !own_names.contains(&dep)
                && !emitted_builtins.contains(&dep)
                && builtin_index.contains_key(dep.as_str())
                && needed.insert(dep.clone())
            {
                queue.push(dep);
            }
        }
    }

    let mut builtin_modules = Vec::new();
    while let Some(name) = queue.pop() {
        let Some(&idx) = builtin_index.get(name.as_str()) else {
            continue;
        };
        let module = builtins.module_for(idx, Some(&js_env));
        for dep in referenced_modules(&module) {
            if !own_names.contains(&dep)
                && !emitted_builtins.contains(&dep)
                && builtin_index.contains_key(dep.as_str())
                && needed.insert(dep.clone())
            {
                queue.push(dep);
            }
        }
        builtin_modules.push(module);
    }
    builtin_modules.sort_by(|a, b| a.name.cmp(&b.name));
    own_modules.extend(builtin_modules);
    own_modules
}

fn emit_reachable_builtins(
    modules: &[Module],
    phrase_module: &str,
    initial_imports: &[String],
    already_emitted: &BTreeSet<String>,
    options: &Options<'_>,
) -> (BTreeMap<String, String>, Vec<String>) {
    let builtin_map: BTreeMap<&str, &Module> = modules
        .iter()
        .filter(|m| m.name != phrase_module && !is_phrase(&m.name))
        .map(|m| (m.name.as_str(), m))
        .collect();
    let mut written: BTreeSet<String> = already_emitted.clone();
    let mut pending: BTreeSet<String> = initial_imports.iter().cloned().collect();
    let mut files = BTreeMap::new();
    let mut emitted_names = Vec::new();

    while let Some(name) = pending.pop_first() {
        let Some(&module) = builtin_map.get(name.as_str()) else {
            continue;
        };
        if !written.insert(name.clone()) {
            continue;
        }
        let out = codegen::js(module, options);
        for dep in out.imports {
            if !written.contains(&dep) {
                pending.insert(dep);
            }
        }
        files.insert(flat_module_path(&module.name), out.code);
        emitted_names.push(module.name.clone());
    }
    (files, emitted_names)
}

/// A phrase's own module, `Repl.P<n>`, which the engine already holds; the
/// modules a phrase declares, such as a functor application, ship on first use.
fn is_phrase(module: &str) -> bool {
    (module.strip_prefix("Repl.P")).is_some_and(|n| n.bytes().all(|b| b.is_ascii_digit()))
}

fn flat_module_path(module: &str) -> String {
    format!("{}.js", module.replace('.', "/"))
}

fn build_session_paths(
    modules: &[Module],
    phrase_module: &str,
    phrase_path: &str,
    prior_phrase_paths: &[(String, String)],
) -> BTreeMap<String, String> {
    let mut paths: BTreeMap<String, String> = modules
        .iter()
        .map(|m| {
            let p = if m.name == phrase_module {
                phrase_path.to_owned()
            } else {
                flat_module_path(&m.name)
            };
            (m.name.clone(), p)
        })
        .collect();
    for (module, path) in prior_phrase_paths {
        paths.insert(module.clone(), path.clone());
    }
    paths
}

struct LetBangBinders {
    names: Vec<String>,
    use_extractor: bool,
}

fn rewrite_let_bang(module: &mut Module, hint_binders: &[String]) -> LetBangBinders {
    let hint_set: BTreeSet<&str> = hint_binders.iter().map(String::as_str).collect();
    let mut kept = Vec::with_capacity(module.items.len());
    let mut found_binders = Vec::new();
    let mut use_extractor = false;

    for item in module.items.drain(..) {
        let span = item.span;
        match item.kind {
            ItemKind::Value { ref name, .. } if name == LET_BANG_UNWRAP || name == LET_BANG_VAL => {
            }
            ItemKind::Value { ref name, .. } if hint_set.contains(name.as_str()) => {
                found_binders.push(name.clone());
            }
            ItemKind::Destructure {
                pattern,
                binder_types,
                ..
            } => {
                let mut names = Vec::new();
                pattern.binders(&mut names);
                let owned: Vec<String> = names.into_iter().map(str::to_owned).collect();
                let result_expr = match owned.as_slice() {
                    [] => Expr::new(ExprKind::Lit(Lit::Unit), span),
                    [only] => Expr::new(ExprKind::Local(only.clone()), span),
                    many => Expr::new(
                        ExprKind::Tuple(
                            many.iter()
                                .map(|n| Expr::new(ExprKind::Local(n.clone()), span))
                                .collect(),
                        ),
                        span,
                    ),
                };
                let extract_body = Expr::new(
                    ExprKind::Lambda {
                        params: vec![Param {
                            pat: Pat::Bind("__repl_v".to_owned()),
                            ty: None,
                            stage: Stage::Pure,
                            binder_types: Vec::new(),
                        }],
                        body: Box::new(Expr::new(
                            ExprKind::Block(
                                vec![Stmt::Let {
                                    pat: pattern,
                                    binder_types,
                                    value: Expr::new(ExprKind::Local("__repl_v".to_owned()), span),
                                }],
                                Box::new(result_expr),
                            ),
                            span,
                        )),
                    },
                    span,
                );
                kept.push(Item {
                    kind: ItemKind::Value {
                        name: LET_BANG_EXTRACT.to_owned(),
                        type_params: Vec::new(),
                        dicts: Vec::new(),
                        dict_constraints: Vec::new(),
                        ty: None,
                        body: extract_body,
                    },
                    span,
                });
                found_binders.extend(owned);
                use_extractor = true;
            }
            other => kept.push(Item { kind: other, span }),
        }
    }
    module.items = kept;
    let names = if found_binders.is_empty() {
        hint_binders.to_vec()
    } else {
        found_binders
    };
    LetBangBinders {
        names,
        use_extractor,
    }
}

fn append_let_bang_commit(out: &mut String, binders: &LetBangBinders) {
    let js_names: Vec<String> = binders.names.iter().map(|n| ident(n)).collect();
    if !js_names.is_empty() {
        let _ = write!(out, "\nexport let {};", js_names.join(", "));
    }
    out.push_str("\nexport const __repl_let_bang_commit = (__v) => {\n");
    if binders.use_extractor {
        match js_names.as_slice() {
            [] => {
                let _ = writeln!(out, "  {LET_BANG_EXTRACT}(__v);");
            }
            [only] => {
                let _ = writeln!(out, "  {only} = {LET_BANG_EXTRACT}(__v);");
            }
            many => {
                let _ = writeln!(out, "  const __r = {LET_BANG_EXTRACT}(__v);");
                for (i, name) in many.iter().enumerate() {
                    let _ = writeln!(out, "  {name} = __r[{i}];");
                }
            }
        }
    } else if let [only] = js_names.as_slice() {
        let _ = writeln!(out, "  {only} = __v;");
    }
    out.push_str("};\n");
}

fn rewrite_pure_expression(module: &mut Module) -> bool {
    for item in &mut module.items {
        if let ItemKind::Value {
            name, dicts, body, ..
        } = &mut item.kind
            && name == "it"
            && dicts.is_empty()
        {
            let span = item.span;
            let inner = mem::replace(body, Expr::new(ExprKind::Lit(Lit::Unit), span));
            EVAL_HELPER.clone_into(name);
            *body = Expr::new(
                ExprKind::Lambda {
                    params: vec![Param {
                        pat: Pat::Bind("__repl_unit".to_owned()),
                        ty: None,
                        stage: Stage::Pure,
                        binder_types: Vec::new(),
                    }],
                    body: Box::new(inner),
                },
                span,
            );
            return true;
        }
    }
    false
}

fn referenced_modules(module: &Module) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for reexport in &module.exports.reexports {
        out.insert(reexport.module.clone());
    }
    for item in &module.items {
        item.each_body(&mut |expr| collect_expr_modules(expr, &mut out));
        match &item.kind {
            ItemKind::Destructure { pattern, .. } => collect_pat_modules(pattern, &mut out),
            ItemKind::Constructor(con) => {
                out.insert(con.module.clone());
            }
            ItemKind::Instance { info, .. } => {
                out.insert(info.class.0.clone());
            }
            ItemKind::Value { .. } | ItemKind::Foreign(_) | ItemKind::Service { .. } => {}
        }
    }
    out.remove(&module.name);
    out
}

fn collect_expr_modules(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Global { module, .. } => {
            out.insert(module.clone());
        }
        ExprKind::Con(con) => {
            out.insert(con.module.clone());
        }
        ExprKind::Method { dict, .. } => {
            dict.each_global(&mut |_, module, _| {
                out.insert(module.to_owned());
            });
        }
        ExprKind::Dicts(_, dicts) => {
            for dict in dicts {
                dict.each_global(&mut |_, module, _| {
                    out.insert(module.to_owned());
                });
            }
        }
        ExprKind::Match(_, arms) => {
            for arm in arms {
                collect_pat_modules(&arm.pat, out);
            }
        }
        ExprKind::Block(stmts, _) => {
            for stmt in stmts {
                if let Stmt::Let { pat, .. } = stmt {
                    collect_pat_modules(pat, out);
                }
            }
        }
        ExprKind::Each { pat, .. } => collect_pat_modules(pat, out),
        ExprKind::Perform { effect, .. } => {
            if let Some((module, _)) = effect.rsplit_once('.') {
                out.insert(module.to_owned());
            }
        }
        ExprKind::ServiceTag(key) => {
            if let Some((module, _)) = key.rsplit_once('.') {
                out.insert(module.to_owned());
            }
        }
        ExprKind::Handle(handler) => {
            for handled in &handler.effects {
                if let Some((module, _)) = handled.effect.rsplit_once('.') {
                    out.insert(module.to_owned());
                }
            }
            for arm in &handler.errors {
                collect_pat_modules(&arm.pat, out);
            }
        }
        _ => {}
    }
    expr.each_child(&mut |child| collect_expr_modules(child, out));
}

fn collect_pat_modules(pat: &Pat, out: &mut BTreeSet<String>) {
    match pat {
        Pat::Con(con, args) => {
            out.insert(con.module.clone());
            for arg in args {
                collect_pat_modules(arg, out);
            }
        }
        Pat::Tuple(items) | Pat::Or(items) => {
            for item in items {
                collect_pat_modules(item, out);
            }
        }
        Pat::List(items, rest) => {
            for item in items.iter().chain(rest.as_deref()) {
                collect_pat_modules(item, out);
            }
        }
        Pat::Record(fields) => {
            for (_, p) in fields {
                collect_pat_modules(p, out);
            }
        }
        Pat::Wild | Pat::Bind(_) | Pat::Lit(_) => {}
    }
}
