//! Per-phrase `rt` JavaScript chunk preparation and emission for [`super::ReplSession`].
//!
//! Builds a demand-driven IR [`Program`] (without touching [`build::builtin_bundle_of`]).
//! On native targets, delegates directly in-process to `flick_backend_js::Javascript`.
//! On `wasm32`, returns a `js_request` JSON payload matching `flick:backend/session@0.1.0#phrase-request`
//! for isolated execution in `backend.worker.ts`.

#[cfg(not(target_arch = "wasm32"))]
use std::collections::BTreeMap;
use std::collections::{BTreeSet, HashMap, HashSet};

#[cfg(not(target_arch = "wasm32"))]
use flick_backend::OptionValue;
#[cfg(not(target_arch = "wasm32"))]
use flick_backend::session::{BackendSession, PhraseKind, PhraseRequest, PriorPhrase};
use flick_core::build;
use flick_core::ir::{self, Expr, ExprKind, ItemKind, Module, Pat, Stmt};
use flick_core::project::Compilation;
use flick_core::sort::sort_unstable_dyn;
use flick_core::types;
#[cfg(not(target_arch = "wasm32"))]
use flick_core::types::NativeOverrideEnv;
use flick_ir::Program;
#[cfg(target_arch = "wasm32")]
use serde_json::{Value, json};

#[cfg(target_arch = "wasm32")]
use crate::component::base64_encode;
use crate::component::js_backend_pin;

/// Kind of REPL phrase being emitted to JavaScript.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum PhraseEmitKind {
    Expression,
    Declaration,
    LetBang,
    SessionCommand,
}

/// Emitted `rt` JavaScript payload for one committed REPL phrase (native path).
#[cfg(not(target_arch = "wasm32"))]
pub(super) struct EmittedJsChunk {
    pub(super) module: String,
    pub(super) path: String,
    pub(super) code: String,
    pub(super) imports: Vec<String>,
    pub(super) entry_symbol: Option<String>,
    pub(super) builtins: BTreeMap<String, String>,
    pub(super) emitted_builtin_names: Vec<String>,
}

/// Result of preparing a JS phrase: either an emitted chunk (native) or a
/// delegated `flick:backend/session@0.1.0#phrase-request` payload (`wasm32`).
pub(super) enum PreparedJs {
    #[cfg(not(target_arch = "wasm32"))]
    Chunk(EmittedJsChunk),
    #[cfg(target_arch = "wasm32")]
    Request {
        module: String,
        path: String,
        request: Value,
    },
}

/// Prepares (and on native targets, emits) the `rt` JS payload for `phrase_module`
/// and any newly reachable built-in modules not yet listed in `emitted_builtins`.
#[expect(clippy::too_many_arguments, reason = "REPL JS phrase emit context")]
pub(super) fn prepare_js_phrase(
    compilation: &Compilation,
    phrase_id: u32,
    phrase_module: &str,
    kind: PhraseEmitKind,
    is_task: bool,
    entry: Option<&str>,
    show_entry: Option<&str>,
    let_bang_binders: &[String],
    prior_phrase_paths: &[(String, String)],
    chunk_seq: u64,
    emitted_builtins: &BTreeSet<String>,
) -> Result<PreparedJs, String> {
    let (program, emitted_builtin_names) =
        build_js_program(compilation, phrase_module, emitted_builtins)?;
    let program_bytes = program.to_cbor();

    #[cfg(not(target_arch = "wasm32"))]
    {
        let _ = emitted_builtin_names;
        emit_native_js_phrase(
            phrase_id,
            phrase_module,
            kind,
            is_task,
            entry,
            show_entry,
            let_bang_binders,
            prior_phrase_paths,
            chunk_seq,
            program_bytes,
        )
    }

    #[cfg(target_arch = "wasm32")]
    {
        let phrase_path = format!("{}_c{chunk_seq}.js", phrase_module.replace('.', "/"));
        Ok(build_wasm_js_request(
            phrase_id,
            phrase_module,
            kind,
            is_task,
            entry,
            show_entry,
            let_bang_binders,
            prior_phrase_paths,
            chunk_seq,
            &program_bytes,
            phrase_path,
            &emitted_builtin_names,
        ))
    }
}

#[cfg(not(target_arch = "wasm32"))]
#[expect(clippy::too_many_arguments, reason = "REPL JS phrase emit context")]
fn emit_native_js_phrase(
    phrase_id: u32,
    phrase_module: &str,
    kind: PhraseEmitKind,
    is_task: bool,
    entry: Option<&str>,
    show_entry: Option<&str>,
    let_bang_binders: &[String],
    prior_phrase_paths: &[(String, String)],
    chunk_seq: u64,
    program_bytes: Vec<u8>,
) -> Result<PreparedJs, String> {
    let mut options = vec![
        OptionValue {
            key: "session.chunk_seq".to_owned(),
            value: chunk_seq.to_string(),
        },
        OptionValue {
            key: "session.effect_bridge".to_owned(),
            value: "available".to_owned(),
        },
    ];
    if !let_bang_binders.is_empty() {
        options.push(OptionValue {
            key: "session.let_bang_binders".to_owned(),
            value: let_bang_binders.join(","),
        });
    }
    let prior_phrases = prior_phrase_paths
        .iter()
        .enumerate()
        .map(|(idx, (module, path))| PriorPhrase {
            id: u32::try_from(idx + 1).unwrap_or(u32::MAX),
            module: module.clone(),
            exports: Vec::new(),
            artifact_path: Some(path.clone()),
            interface: Vec::new(),
        })
        .collect();
    let request = PhraseRequest {
        backend: js_backend_pin(),
        phrase_id,
        module: phrase_module.to_owned(),
        kind: match kind {
            PhraseEmitKind::Expression => PhraseKind::Expression,
            PhraseEmitKind::Declaration | PhraseEmitKind::SessionCommand => PhraseKind::Declaration,
            PhraseEmitKind::LetBang => PhraseKind::LetBang,
        },
        entry: entry.map(str::to_owned),
        is_task,
        show_entry: show_entry.map(str::to_owned),
        exports: Vec::new(),
        program: program_bytes,
        prior_phrases,
        options,
    };
    let output = flick_backend_js::Javascript
        .session_emit_phrase(&request)
        .map_err(|diags| {
            diags
                .into_iter()
                .map(|d| format!("FLICK-{}: {}", d.code, d.message))
                .collect::<Vec<_>>()
                .join("; ")
        })?;
    let mut code = None;
    let mut builtins = BTreeMap::new();
    let mut actual_emitted_names = Vec::new();
    for artifact in output.artifacts {
        let text = String::from_utf8(artifact.bytes).map_err(|err| {
            format!(
                "emitted JS artifact `{}` is not UTF-8: {err}",
                artifact.path
            )
        })?;
        if artifact.path == output.entry_artifact {
            code = Some(text);
        } else if let Some(stem) = artifact.path.strip_suffix(".js") {
            actual_emitted_names.push(stem.replace('/', "."));
            builtins.insert(artifact.path, text);
        }
    }
    let Some(code) = code else {
        return Err(format!(
            "missing entry artifact `{}` from JS backend",
            output.entry_artifact
        ));
    };
    let imports = parse_js_imports(&code, &output.entry_artifact, prior_phrase_paths);
    Ok(PreparedJs::Chunk(EmittedJsChunk {
        module: phrase_module.to_owned(),
        path: output.entry_artifact,
        code,
        imports,
        entry_symbol: output.entry_symbol,
        builtins,
        emitted_builtin_names: actual_emitted_names,
    }))
}

#[cfg(target_arch = "wasm32")]
#[expect(clippy::too_many_arguments, reason = "REPL JS phrase request context")]
fn build_wasm_js_request(
    phrase_id: u32,
    phrase_module: &str,
    kind: PhraseEmitKind,
    is_task: bool,
    entry: Option<&str>,
    show_entry: Option<&str>,
    let_bang_binders: &[String],
    prior_phrase_paths: &[(String, String)],
    chunk_seq: u64,
    program_bytes: &[u8],
    phrase_path: String,
    emitted_builtin_names: &[String],
) -> PreparedJs {
    let mut options = vec![
        json!({
            "key": "session.chunk_seq",
            "value": chunk_seq.to_string(),
        }),
        json!({
            "key": "session.effect_bridge",
            "value": "available",
        }),
    ];
    if !let_bang_binders.is_empty() {
        options.push(json!({
            "key": "session.let_bang_binders",
            "value": let_bang_binders.join(","),
        }));
    }
    let prior_phrases: Vec<Value> = prior_phrase_paths
        .iter()
        .enumerate()
        .map(|(idx, (module, path))| {
            json!({
                "id": u32::try_from(idx + 1).unwrap_or(u32::MAX),
                "module": module,
                "exports": Vec::<String>::new(),
                "artifact_path": path,
            })
        })
        .collect();
    let kind_str = match kind {
        PhraseEmitKind::Expression => "Expression",
        PhraseEmitKind::Declaration | PhraseEmitKind::SessionCommand => "Declaration",
        PhraseEmitKind::LetBang => "LetBang",
    };
    let request = json!({
        "backend": js_backend_pin(),
        "phrase_id": phrase_id,
        "module": phrase_module,
        "kind": kind_str,
        "entry": entry,
        "is_task": is_task,
        "show_entry": show_entry,
        "exports": Vec::<String>::new(),
        "program_b64": base64_encode(program_bytes),
        "prior_phrases": prior_phrases,
        "options": options,
        "path": phrase_path,
        "emitted_builtin_names": emitted_builtin_names,
    });
    PreparedJs::Request {
        module: phrase_module.to_owned(),
        path: phrase_path,
        request,
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn browser_js_env() -> NativeOverrideEnv {
    let mut env = NativeOverrideEnv::official_js();
    let mut tags = BTreeSet::new();
    tags.insert("js".to_owned());
    tags.insert("rt".to_owned());
    tags.insert("browser".to_owned());
    env.active_tags = Some(tags);
    env
}

fn build_js_program(
    compilation: &Compilation,
    phrase_module: &str,
    emitted_builtins: &BTreeSet<String>,
) -> Result<(Program, Vec<String>), String> {
    let Some(phrase_compiled) = compilation.modules.iter().find(|m| m.name == phrase_module) else {
        return Err(format!(
            "phrase IR does not contain module `{phrase_module}`"
        ));
    };
    let phrase_ir = (*phrase_compiled.ir).clone();

    let non_phrase_own: HashMap<&str, &Module> = compilation
        .modules
        .iter()
        .filter(|m| {
            m.name != phrase_module && !is_phrase(&m.name) && !emitted_builtins.contains(&m.name)
        })
        .map(|m| (m.name.as_str(), &*m.ir))
        .collect();

    let builtin_sources = types::builtin_sources();
    let builtin_index: HashMap<&str, usize> = builtin_sources
        .iter()
        .enumerate()
        .map(|(i, (name, _))| (*name, i))
        .collect();
    #[cfg(not(target_arch = "wasm32"))]
    let js_env = browser_js_env();

    let mut visited: HashSet<String> = HashSet::new();
    visited.insert(phrase_module.to_owned());
    let mut queue: Vec<String> = referenced_modules(&phrase_ir).into_iter().collect();
    let mut extra_own: Vec<Module> = Vec::new();
    let mut builtin_modules: Vec<Module> = Vec::new();

    while let Some(dep) = queue.pop() {
        if is_phrase(&dep) || emitted_builtins.contains(&dep) || !visited.insert(dep.clone()) {
            continue;
        }
        if let Some(&own_mod) = non_phrase_own.get(dep.as_str()) {
            queue.extend(referenced_modules(own_mod));
            extra_own.push(own_mod.clone());
        } else if let Some(&idx) = builtin_index.get(dep.as_str()) {
            let Some(builtin) = build::builtin_module_at(idx, false) else {
                continue;
            };
            #[cfg(not(target_arch = "wasm32"))]
            let module = builtin.module_for(Some(&js_env));
            #[cfg(target_arch = "wasm32")]
            let module = builtin.module.clone();
            queue.extend(referenced_modules(&module));
            builtin_modules.push(module);
        }
    }

    sort_unstable_dyn(&mut extra_own, &mut |a, b| a.name.cmp(&b.name));
    sort_unstable_dyn(&mut builtin_modules, &mut |a, b| a.name.cmp(&b.name));

    let mut emitted_builtin_names = Vec::with_capacity(extra_own.len() + builtin_modules.len());
    for m in &extra_own {
        emitted_builtin_names.push(m.name.clone());
    }
    for m in &builtin_modules {
        emitted_builtin_names.push(m.name.clone());
    }

    let own_count = 1 + extra_own.len();
    let mut modules = Vec::with_capacity(own_count + builtin_modules.len());
    modules.push(phrase_ir);
    modules.extend(extra_own);
    modules.extend(builtin_modules);
    let own: Vec<&str> = modules[..own_count]
        .iter()
        .map(|m| m.name.as_str())
        .collect();
    let lang = ir::lang_items_of(&own);

    let program = Program::new(
        &format!("flick {}", flick_core::VERSION),
        modules,
        lang,
        &|file| format!("<repl:{}>", file.index()),
    );
    Ok((program, emitted_builtin_names))
}

#[cfg(not(target_arch = "wasm32"))]
fn parse_js_imports(
    code: &str,
    entry_path: &str,
    prior_phrase_paths: &[(String, String)],
) -> Vec<String> {
    let base_dir: Vec<&str> = match entry_path.rsplit_once('/') {
        Some((dir, _)) if !dir.is_empty() => dir.split('/').collect(),
        _ => Vec::new(),
    };
    let by_path: HashMap<&str, &str> = prior_phrase_paths
        .iter()
        .map(|(m, p)| (p.as_str(), m.as_str()))
        .collect();
    let mut imports = BTreeSet::new();
    for line in code.lines() {
        let trimmed = line.trim_start();
        if !(trimmed.starts_with("import ") || trimmed.starts_with("export ")) {
            continue;
        }
        let Some(after_from) = trimmed.split(" from \"").nth(1) else {
            continue;
        };
        let Some(spec) = after_from.split('"').next() else {
            continue;
        };
        if !(spec.starts_with("./") || spec.starts_with("../")) {
            continue;
        }
        let mut parts: Vec<&str> = base_dir.clone();
        for seg in spec.split('/') {
            match seg {
                "" | "." => {}
                ".." => {
                    parts.pop();
                }
                other => parts.push(other),
            }
        }
        let resolved = parts.join("/");
        if let Some(&module) = by_path.get(resolved.as_str()) {
            imports.insert(module.to_owned());
        } else if let Some(stem) = resolved.strip_suffix(".js") {
            imports.insert(stem.replace('/', "."));
        }
    }
    imports.into_iter().collect()
}

/// A phrase's own module, `Repl.P<n>`, which the engine already holds; the
/// modules a phrase declares, such as a functor application, ship on first use.
fn is_phrase(module: &str) -> bool {
    (module.strip_prefix("Repl.P"))
        .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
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
                // the instances of its superclasses and default methods may
                // live in other modules, as `Functor List` of `Traversable List`
                let dicts = (info.supers.iter().map(|(_, d)| d))
                    .chain(info.defaults.iter().flat_map(|(_, _, ds)| ds));
                for dict in dicts {
                    dict.each_global(&mut |_, module, _| {
                        out.insert(module.to_owned());
                    });
                }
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
        Pat::As(inner, _) => collect_pat_modules(inner, out),
        Pat::Wild | Pat::Bind(_) | Pat::Lit(_) => {}
    }
}
