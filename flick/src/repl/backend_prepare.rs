//! Phrase IR preparation, transitive built-in closure, source-map metadata,
//! and Node runtime package linking for [`super::backend_engine`].

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::symlink;
#[cfg(windows)]
use std::os::windows::fs::symlink_dir;
use std::path::{Path, PathBuf};

use flick_backend::{Descriptor, Diagnostic as BackendDiagnostic, Environment, OptionValue};
use flick_core::build;
use flick_core::ir;
use flick_core::project::{Compilation, TargetOverride};
use flick_core::repl::Session;
use flick_core::source::{FileId, SourceMap};
use flick_ir::{Expr, ExprKind, ItemKind, Module, Pat, Program, Stmt};

use crate::backends::options;
use crate::toolchain;

/// Builds a typechecking [`Session`] configured with the backend descriptor's
/// tags, axes, and session environment (e.g. `lua/repl` with `lua` + dialect
/// tags active while keeping host tags like `wow-retail` / `love` in vocabulary
/// so `#663` `@when` checks reject host-only uses cleanly).
pub(super) fn session_for_backend(
    descriptor: &Descriptor,
    environment: Environment,
    opt_values: &[OptionValue],
) -> Session {
    let mut tags = options::descriptor_tags(descriptor);
    if !tags.matches_name(&environment.backend) {
        return Session::with_target(environment.backend);
    }
    if tags
        .environments
        .first()
        .is_none_or(|(b, p)| b != &environment.backend || p != &environment.platform)
    {
        tags.environments
            .retain(|(b, p)| b != &environment.backend || p != &environment.platform);
        tags.environments
            .insert(0, (environment.backend.clone(), environment.platform));
    }
    let mut opt_map: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for opt in opt_values {
        opt_map
            .entry(opt.key.clone())
            .or_default()
            .push(opt.value.clone());
    }
    let rt = (environment.backend == "js").then_some(true);
    let target = TargetOverride {
        target: Some(tags.short.clone()),
        target_overridden: true,
        backend: Some(tags),
        options: opt_map,
        rt,
        skip_backend_check_target: true,
        ..TargetOverride::default()
    };
    Session::with_target_override(target)
}

/// Formats backend-component refusal diagnostics for user-visible REPL errors.
pub(super) fn format_backend_diagnostics(diagnostics: &[BackendDiagnostic]) -> String {
    if diagnostics.is_empty() {
        return "backend rejected the phrase without diagnostics".to_owned();
    }
    let mut out = String::new();
    for (idx, diag) in diagnostics.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        out.push_str("error[FLICK-");
        out.push_str(&diag.code);
        out.push_str("]: ");
        out.push_str(&diag.message);
        for note in &diag.notes {
            out.push_str("\n  note: ");
            out.push_str(note);
        }
    }
    out
}

/// Result of preparing one REPL phrase's IR bundle and source-map options.
pub(super) struct PreparedPhrase {
    pub program: Program,
    pub extra_options: Vec<OptionValue>,
}

/// Builds a [`Program`] containing the phrase's compiled modules (plus any
/// retained prior own modules in `replay` mode) and any transitively referenced
/// built-in modules not already emitted in this session.
pub(super) fn build_phrase_program(
    sources: &SourceMap,
    compilation: &Compilation,
    phrase_module: &str,
    phrase_id: u32,
    user_input: &str,
    emitted_builtins: &BTreeSet<String>,
    extra_own_modules: &[Module],
) -> PreparedPhrase {
    let builtins = build::builtin_bundle_of(false);
    let builtin_index: BTreeMap<&str, usize> = builtins
        .modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.name.as_str(), i))
        .collect();

    let mut own_modules: Vec<Module> = compilation
        .modules
        .iter()
        .map(|m| (*m.ir).clone())
        .collect();
    let mut own_names: BTreeSet<String> = own_modules.iter().map(|m| m.name.clone()).collect();
    for extra in extra_own_modules {
        if own_names.insert(extra.name.clone()) {
            own_modules.push(extra.clone());
        }
    }
    own_modules.sort_by(|a, b| a.name.cmp(&b.name));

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

    let user_file_count = u32::try_from(sources.files().count()).unwrap_or(0);
    let mut builtin_modules = Vec::new();
    while let Some(name) = queue.pop() {
        let Some(&idx) = builtin_index.get(name.as_str()) else {
            continue;
        };
        let mut module = builtins.module_for(idx, compilation.native_overrides.as_ref());
        for dep in referenced_modules(&module) {
            if !own_names.contains(&dep)
                && !emitted_builtins.contains(&dep)
                && builtin_index.contains_key(dep.as_str())
                && needed.insert(dep.clone())
            {
                queue.push(dep);
            }
        }
        module.each_span_mut(&mut |span| {
            span.file = FileId::new(user_file_count.saturating_add(span.file.index()));
        });
        builtin_modules.push(module);
    }
    builtin_modules.sort_by(|a, b| a.name.cmp(&b.name));

    let mut extra_options = phrase_source_options(sources, phrase_module, phrase_id, user_input);
    let own_csv: Vec<&str> = own_names.iter().map(String::as_str).collect();
    extra_options.push(OptionValue {
        key: "session.own_modules".to_owned(),
        value: own_csv.join(","),
    });
    own_modules.extend(builtin_modules);

    let program = Program::new(
        &format!("flick {}", toolchain::COMPILER),
        own_modules,
        ir::lang_items(),
        &|file| {
            let idx = file.index() as usize;
            if let Some(sf) = sources.files().nth(idx) {
                repl_display_path(&sf.path)
            } else {
                let b_idx = idx.saturating_sub(user_file_count as usize);
                builtins
                    .sources
                    .get(b_idx)
                    .map_or_else(|| "<builtin>".to_owned(), |s| s.name.clone())
            }
        },
    );

    PreparedPhrase {
        program,
        extra_options,
    }
}

fn repl_display_path(path: &str) -> String {
    if let Some(rest) = path.strip_prefix("/repl/Repl/P")
        && let Some(num) = rest.strip_suffix(".fl")
        && !num.is_empty()
        && num.bytes().all(|b| b.is_ascii_digit())
    {
        return format!("<repl:{num}>");
    }
    path.to_owned()
}

fn phrase_source_options(
    sources: &SourceMap,
    phrase_module: &str,
    phrase_id: u32,
    user_input: &str,
) -> Vec<OptionValue> {
    let suffix = format!("{}.fl", phrase_module.replace('.', "/"));
    let Some(file) = sources.files().filter(|f| f.path.ends_with(&suffix)).last() else {
        return Vec::new();
    };
    let header_lines = compute_header_lines(&file.text, user_input);
    vec![
        OptionValue {
            key: "session.source_name".to_owned(),
            value: format!("<repl:{phrase_id}>"),
        },
        OptionValue {
            key: "session.source_text".to_owned(),
            value: file.text.clone(),
        },
        OptionValue {
            key: "session.source_header_lines".to_owned(),
            value: header_lines.to_string(),
        },
    ]
}

fn compute_header_lines(module_text: &str, user_input: &str) -> usize {
    let first_line = user_input
        .lines()
        .find(|line| !line.trim().is_empty())
        .map(str::trim);
    let Some(needle) = first_line else {
        return 0;
    };
    for (idx, line) in module_text.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed == needle || trimmed.ends_with(needle) {
            return idx;
        }
    }
    0
}

/// Ensures `session_dir/node_modules/@flick-lang/runtime` resolves to the built
/// Flick runtime package when running JS sessions inside a temporary directory.
pub(super) fn link_runtime_package(
    session_dir: &Path,
    project_root: Option<&Path>,
) -> Result<(), String> {
    let Some(runtime_dir) = find_runtime_package(project_root) else {
        return Ok(());
    };
    let scope_dir = session_dir.join("node_modules").join("@flick-lang");
    fs::create_dir_all(&scope_dir)
        .map_err(|e| format!("failed to create {}: {e}", scope_dir.display()))?;
    let link_path = scope_dir.join("runtime");
    if link_path.exists() || link_path.symlink_metadata().is_ok() {
        return Ok(());
    }
    #[cfg(unix)]
    symlink(&runtime_dir, &link_path).map_err(|e| {
        format!(
            "failed to symlink {} -> {}: {e}",
            link_path.display(),
            runtime_dir.display()
        )
    })?;
    #[cfg(windows)]
    symlink_dir(&runtime_dir, &link_path).map_err(|e| {
        format!(
            "failed to symlink {} -> {}: {e}",
            link_path.display(),
            runtime_dir.display()
        )
    })?;
    Ok(())
}

fn find_runtime_package(project_root: Option<&Path>) -> Option<PathBuf> {
    if let Some(env_path) = env::var_os("FLICK_RUNTIME_PATH") {
        let p = PathBuf::from(env_path);
        if is_runtime_dir(&p) {
            return Some(p);
        }
    }
    if let Some(root) = project_root {
        for candidate in [
            root.join("node_modules/@flick-lang/runtime"),
            root.join("runtime"),
        ] {
            if is_runtime_dir(&candidate) {
                return Some(candidate);
            }
        }
    }
    if let Ok(cwd) = env::current_dir()
        && let Some(found) = walk_ancestors_for_runtime(&cwd)
    {
        return Some(found);
    }
    if let Ok(exe) = env::current_exe()
        && let Some(parent) = exe.parent()
        && let Some(found) = walk_ancestors_for_runtime(parent)
    {
        return Some(found);
    }
    let manifest_runtime = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .map(|p| p.join("runtime"));
    manifest_runtime.filter(|p| is_runtime_dir(p))
}

fn walk_ancestors_for_runtime(start: &Path) -> Option<PathBuf> {
    for dir in start.ancestors() {
        let nm = dir.join("node_modules/@flick-lang/runtime");
        if is_runtime_dir(&nm) {
            return Some(nm);
        }
        let repo_rt = dir.join("runtime");
        if is_runtime_dir(&repo_rt) {
            return Some(repo_rt);
        }
    }
    None
}

fn is_runtime_dir(dir: &Path) -> bool {
    dir.join("package.json").is_file() && dir.join("dist/rt/repl_session.js").is_file()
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
