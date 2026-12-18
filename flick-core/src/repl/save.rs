//! `:save <path.fl> [Module.Name]` module synthesis, `.fl` declaration splitting
//! for `:load`, and closed phrase interface export for `:image save` (`#1022`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use crate::iface::{Interface, Namespace};
use crate::project::Project;
use crate::resolve::declarations;
use crate::source::FileId;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::lex;
use crate::syntax::parse;
use crate::types::{Type, show_signature_external_qualified};

use super::Session;
use super::analysis::{HandlerStyle, inspect_task, strip_wrappers};
use super::phrase_log::{LoggedPhrase, SessionPhraseKind};
use super::save_helpers::{collect_external_type_modules, slice_node};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum DeclKey {
    Value(String),
    Type(String),
    Instance(String),
    Other(usize),
}

struct SavedDecl {
    source: String,
    defined_names: BTreeSet<String>,
    referenced_names: BTreeSet<String>,
}

enum SessionItem<'a> {
    LetBang(&'a str),
    LocalDecl(&'a str),
}

#[derive(Clone, Copy)]
enum SaveHandlerKind {
    Arms,
    Thunk { returns_task: bool },
    Task { returns_task: bool },
}

impl Session {
    /// Returns closed interfaces for every committed phrase module (`Repl.P*`)
    /// so `:image save` can bundle full `:t`/environment interfaces.
    #[must_use]
    pub fn phrase_interfaces(&self) -> Vec<Interface> {
        self.phrases
            .iter()
            .filter_map(|p| self.phrase_interface(&p.module).cloned())
            .collect()
    }

    /// Creates a clean scratch [`Session`] sharing this session's external
    /// project/host and loaded modules so `:save` type inference sees project
    /// and `:load`ed imports cleanly.
    fn scratch_for_save(&self) -> Self {
        let mut scratch = Self::new();
        let cfg_file = self.sources.get(self.project.config_file);
        let config_file = scratch
            .sources
            .add(cfg_file.path.clone(), cfg_file.text.clone());
        scratch.project = Project {
            root: self.project.root.clone(),
            config: self.project.config.clone(),
            config_file,
            workspace: self.project.workspace.clone(),
        };
        scratch.target.clone_from(&self.target);
        scratch.external_host.clone_from(&self.external_host);
        scratch.has_external_project = self.has_external_project;
        scratch.packages.clone_from(&self.packages);
        scratch.package_selection = self.package_selection;
        scratch.project_roots.clone_from(&self.project_roots);
        scratch.loaded_files.clone_from(&self.loaded_files);
        scratch.pinned_modules.clone_from(&self.pinned_modules);
        scratch.extra_interfaces.clone_from(&self.extra_interfaces);
        scratch
    }

    /// Renders the session into a standalone checked `.fl` module (`:save`):
    /// - writes deduplicated imports and the latest version of each pure
    ///   top-level declaration in dependency order (dropping shadowed earlier
    ///   definitions)
    /// - places `let!` phrases, declarations depending on `let!` binders, and
    ///   any `:handle` / `:provide` wrappers in order inside a generated
    ///   `session : Unit ->{effects} Unit` with its effect/error row inferred
    /// - emits `main` calling `session ()` when no user `main` was declared
    /// - omits REPL `:` commands and pure expressions
    pub fn render_saved_module(&self, module_name: &str) -> Result<String, String> {
        validate_module_name(module_name)?;

        let mut partitioned = partition_phrase_log(&self.phrase_log);
        let retained = select_and_order_declarations(&partitioned.decl_entries);
        let has_user_main = retained.iter().any(|d| d.defined_names.contains("main"));

        // Build a scratch session containing only the saved imports and retained
        // latest declarations so we can infer `session`'s exact effect/error row.
        let mut scratch = self.scratch_for_save();
        for imp in &partitioned.import_lines {
            let _ = scratch.enter(imp);
        }
        for decl in &retained {
            let _ = scratch.enter(&decl.source);
        }

        let mut extra_mods: BTreeSet<String> = BTreeSet::new();
        let mut decl_blocks: Vec<String> = Vec::with_capacity(retained.len());
        for decl in &retained {
            let trimmed = decl.source.trim();
            if let Some(sig_line) =
                synthesize_missing_let_sig(&mut scratch, trimmed, &mut extra_mods)
            {
                decl_blocks.push(format!("{sig_line}\n{trimmed}"));
            } else {
                decl_blocks.push(trimmed.to_owned());
            }
        }

        let session_block = if partitioned.session_items.is_empty()
            && partitioned.handles.is_empty()
            && partitioned.provides.is_empty()
        {
            None
        } else {
            let (sig_str, body_src, session_mods) = build_session_function(
                &mut scratch,
                &partitioned.session_items,
                &partitioned.handles,
                &partitioned.provides,
            )?;
            extra_mods.extend(session_mods);
            Some((sig_str, body_src))
        };

        append_extra_module_imports(
            &mut partitioned.import_lines,
            &mut partitioned.import_set,
            extra_mods,
        );

        Ok(format_saved_module(
            module_name,
            &partitioned.import_lines,
            &decl_blocks,
            session_block.as_ref(),
            has_user_main,
        ))
    }
}

struct PartitionedPhraseLog<'a> {
    import_lines: Vec<String>,
    import_set: BTreeSet<String>,
    decl_entries: Vec<(usize, &'a str)>,
    session_items: Vec<SessionItem<'a>>,
    handles: Vec<&'a str>,
    provides: Vec<&'a str>,
}

fn partition_phrase_log(phrase_log: &[LoggedPhrase]) -> PartitionedPhraseLog<'_> {
    let mut import_lines: Vec<String> = Vec::new();
    let mut import_set: BTreeSet<String> = BTreeSet::new();
    let mut decl_entries: Vec<(usize, &str)> = Vec::new();
    let mut session_items: Vec<SessionItem<'_>> = Vec::new();
    let mut tainted_binders: BTreeSet<String> = BTreeSet::new();
    let mut handles: Vec<&str> = Vec::new();
    let mut provides: Vec<&str> = Vec::new();

    for (idx, entry) in phrase_log.iter().enumerate() {
        match entry.kind {
            SessionPhraseKind::Import => {
                for line in entry.source.lines() {
                    let trimmed = line.trim();
                    if !trimmed.is_empty() && import_set.insert(trimmed.to_owned()) {
                        import_lines.push(trimmed.to_owned());
                    }
                }
            }
            SessionPhraseKind::Declaration | SessionPhraseKind::Redef => {
                let (_, defined) = extract_decl_keys_and_names(idx, &entry.source);
                let mut refs = collect_ident_tokens(&entry.source);
                for name in &defined {
                    refs.remove(name);
                }
                let depends_on_let_bang =
                    !tainted_binders.is_empty() && refs.iter().any(|r| tainted_binders.contains(r));
                if depends_on_let_bang && is_local_let_decl(&entry.source) {
                    tainted_binders.extend(defined);
                    session_items.push(SessionItem::LocalDecl(entry.source.as_str()));
                } else {
                    for name in &defined {
                        tainted_binders.remove(name);
                    }
                    decl_entries.push((idx, entry.source.as_str()));
                }
            }
            SessionPhraseKind::LetBang => {
                tainted_binders.extend(let_bang_binder_names(entry));
                session_items.push(SessionItem::LetBang(entry.source.as_str()));
            }
            SessionPhraseKind::Handle => handles.push(entry.source.as_str()),
            SessionPhraseKind::Provide => provides.push(entry.source.as_str()),
            SessionPhraseKind::Expression => {}
        }
    }

    PartitionedPhraseLog {
        import_lines,
        import_set,
        decl_entries,
        session_items,
        handles,
        provides,
    }
}

fn append_extra_module_imports(
    import_lines: &mut Vec<String>,
    import_set: &mut BTreeSet<String>,
    extra_mods: BTreeSet<String>,
) {
    for mod_name in extra_mods {
        let imp = format!("import {mod_name}");
        let already = import_lines.iter().any(|line| {
            line == &imp
                || line
                    .strip_prefix("import ")
                    .and_then(|rest| rest.split_whitespace().next())
                    == Some(mod_name.as_str())
        });
        if !already && import_set.insert(imp.clone()) {
            import_lines.push(imp);
        }
    }
}

fn format_saved_module(
    module_name: &str,
    import_lines: &[String],
    decl_blocks: &[String],
    session_block: Option<&(String, String)>,
    has_user_main: bool,
) -> String {
    let mut out = format!("module {module_name} exposing (..)\n");
    if !import_lines.is_empty() {
        out.push('\n');
        for line in import_lines {
            let _ = writeln!(out, "{line}");
        }
    }
    for block in decl_blocks {
        out.push('\n');
        out.push_str(block);
        out.push('\n');
    }
    if let Some((sig, body)) = session_block {
        let _ = write!(out, "\nsession : {sig}\nlet session () =\n{body}");
        if !has_user_main {
            let _ = write!(out, "\nmain : {sig}\nlet main () = session ()\n");
        }
    }
    out
}

fn validate_module_name(name: &str) -> Result<(), String> {
    if name.is_empty()
        || !name.split('.').all(|seg| {
            seg.starts_with(|c: char| c.is_ascii_uppercase())
                && seg.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        })
    {
        return Err(format!(
            "invalid module name `{name}` (expected UpperCamel segments like `MySession` or `App.Saved`)"
        ));
    }
    Ok(())
}

fn select_and_order_declarations(entries: &[(usize, &str)]) -> Vec<SavedDecl> {
    let mut latest_by_key: BTreeMap<DeclKey, usize> = BTreeMap::new();
    let mut parsed_entries: Vec<(usize, &str, Vec<DeclKey>, BTreeSet<String>)> =
        Vec::with_capacity(entries.len());

    for &(phrase_idx, src) in entries {
        let (keys, defined) = extract_decl_keys_and_names(phrase_idx, src);
        for key in &keys {
            latest_by_key.insert(key.clone(), phrase_idx);
        }
        parsed_entries.push((phrase_idx, src, keys, defined));
    }

    let mut kept: Vec<SavedDecl> = Vec::new();
    for (phrase_idx, src, keys, defined_names) in parsed_entries {
        let is_live = keys
            .iter()
            .any(|k| latest_by_key.get(k).copied() == Some(phrase_idx));
        if !is_live {
            continue;
        }
        let mut referenced_names = collect_ident_tokens(src);
        for name in &defined_names {
            referenced_names.remove(name);
        }
        kept.push(SavedDecl {
            source: src.to_owned(),
            defined_names,
            referenced_names,
        });
    }

    toposort_declarations(kept)
}

fn toposort_declarations(decls: Vec<SavedDecl>) -> Vec<SavedDecl> {
    let n = decls.len();
    let mut definer_of: BTreeMap<&str, usize> = BTreeMap::new();
    for (idx, decl) in decls.iter().enumerate() {
        for name in &decl.defined_names {
            definer_of.insert(name.as_str(), idx);
        }
    }

    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut indegree: Vec<usize> = vec![0; n];
    for (idx, decl) in decls.iter().enumerate() {
        let mut deps = BTreeSet::new();
        for name in &decl.referenced_names {
            if let Some(&provider) = definer_of.get(name.as_str())
                && provider != idx
            {
                deps.insert(provider);
            }
        }
        indegree[idx] = deps.len();
        for provider in deps {
            dependents[provider].push(idx);
        }
    }

    // Tie-break by original chronological index for stable output.
    let mut ready: BTreeSet<usize> = (0..n).filter(|&i| indegree[i] == 0).collect();
    let mut order: Vec<usize> = Vec::with_capacity(n);
    while let Some(next) = ready.pop_first() {
        order.push(next);
        for &dep in &dependents[next] {
            indegree[dep] -= 1;
            if indegree[dep] == 0 {
                ready.insert(dep);
            }
        }
    }
    // Append any cycle members in original chronological order.
    if order.len() < n {
        for i in 0..n {
            if !order.contains(&i) {
                order.push(i);
            }
        }
    }

    let mut slots: Vec<Option<SavedDecl>> = decls.into_iter().map(Some).collect();
    order.into_iter().filter_map(|i| slots[i].take()).collect()
}

fn extract_decl_keys_and_names(
    phrase_idx: usize,
    source: &str,
) -> (Vec<DeclKey>, BTreeSet<String>) {
    let file = FileId::new(0);
    let parsed = parse(source, file);
    let decls = declarations(&parsed.tree, source, file);
    let mut keys = Vec::new();
    let mut names = BTreeSet::new();
    for decl in decls {
        names.insert(decl.name.clone());
        let key = match decl.namespace {
            Namespace::Value => DeclKey::Value(decl.name),
            Namespace::Constructor => continue,
            Namespace::Type => DeclKey::Type(decl.name),
        };
        keys.push(key);
    }
    for node in parsed.tree.nodes() {
        if node.kind == K::InstanceDecl {
            let header: String = slice_node(source, node)
                .split('=')
                .next()
                .unwrap_or("")
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ");
            keys.push(DeclKey::Instance(header));
        }
    }
    if keys.is_empty() {
        keys.push(DeclKey::Other(phrase_idx));
    }
    (keys, names)
}

fn collect_ident_tokens(source: &str) -> BTreeSet<String> {
    let (tokens, _) = lex(source, FileId::new(0));
    tokens
        .into_iter()
        .filter(|t| matches!(t.kind, K::Ident | K::Con))
        .map(|t| source[t.start as usize..t.end as usize].to_owned())
        .collect()
}

fn synthesize_missing_let_sig(
    scratch: &mut Session,
    src: &str,
    extra_mods: &mut BTreeSet<String>,
) -> Option<String> {
    let file = FileId::new(0);
    let parsed = parse(src, file);
    if parsed
        .tree
        .nodes()
        .any(|c| matches!(c.kind, K::Signature | K::InstanceDecl))
    {
        return None;
    }
    let let_count = parsed
        .tree
        .nodes()
        .filter(|c| c.kind == K::LetDecl && !c.has_token(K::Bang))
        .count();
    if let_count != 1 {
        return None;
    }
    let value_names: Vec<String> = declarations(&parsed.tree, src, file)
        .into_iter()
        .filter(|d| d.namespace == Namespace::Value)
        .map(|d| d.name)
        .collect();
    if value_names.len() != 1 || value_names[0] == "_" {
        return None;
    }
    let name = &value_names[0];
    let ty = scratch.type_of_expr(name).ok()?;
    collect_external_type_modules(&ty, extra_mods);
    Some(format!(
        "{name} : {}",
        show_signature_external_qualified(&ty)
    ))
}

fn let_bang_binder_names(entry: &LoggedPhrase) -> BTreeSet<String> {
    let mut names: BTreeSet<String> = entry
        .let_bang_binders
        .iter()
        .map(|b| b.name.clone())
        .collect();
    if names.is_empty()
        && let Ok((pat, _)) = split_let_bang_source(&entry.source)
    {
        let (tokens, _) = lex(&pat, FileId::new(0));
        for tok in tokens {
            if tok.kind == K::Ident {
                let text = &pat[tok.start as usize..tok.end as usize];
                if text != "_" {
                    names.insert(text.to_owned());
                }
            }
        }
    }
    names
}

fn is_local_let_decl(source: &str) -> bool {
    let parsed = parse(source, FileId::new(0));
    let mut saw_let = false;
    for node in parsed.tree.nodes() {
        match node.kind {
            K::LetDecl => saw_let = true,
            K::Signature => {}
            _ => return false,
        }
    }
    saw_let
}

fn classify_handler(scratch: &mut Session, handler: &str) -> SaveHandlerKind {
    let trimmed = handler.trim();
    if trimmed.starts_with('|') {
        return SaveHandlerKind::Arms;
    }
    if let Ok(accepted) = scratch.enter_handle(trimmed) {
        let style = accepted.style;
        scratch.rollback_last();
        return match style {
            HandlerStyle::Thunk { returns_task } => SaveHandlerKind::Thunk { returns_task },
            HandlerStyle::Task { returns_task } => SaveHandlerKind::Task { returns_task },
        };
    }
    SaveHandlerKind::Thunk {
        returns_task: false,
    }
}

fn render_wrapped_body(
    stmts: &[String],
    handlers: &[(&str, SaveHandlerKind)],
    provides: &[&str],
) -> String {
    let mut body = String::new();
    let depth_total = handlers.len() + provides.len();
    let base_indent = "  ".repeat(1 + depth_total);

    for (depth, (handler, kind)) in handlers.iter().enumerate() {
        let indent = "  ".repeat(1 + depth);
        match kind {
            SaveHandlerKind::Arms => {
                let _ = writeln!(body, "{indent}try");
            }
            SaveHandlerKind::Thunk { returns_task } => {
                let prefix = if *returns_task { "await ((" } else { "(" };
                let _ = writeln!(body, "{indent}{prefix}{}) (fun () ->", handler.trim());
            }
            SaveHandlerKind::Task { returns_task } => {
                let prefix = if *returns_task { "await ((" } else { "(" };
                let _ = writeln!(body, "{indent}{prefix}{}) (task {{", handler.trim());
            }
        }
    }
    for (i, layer) in provides.iter().enumerate() {
        let indent = "  ".repeat(1 + handlers.len() + i);
        let _ = writeln!(body, "{indent}provide ({}) {{", layer.trim());
    }
    for stmt in stmts {
        for line in stmt.lines() {
            if line.trim().is_empty() {
                body.push('\n');
            } else {
                let _ = writeln!(body, "{base_indent}{line}");
            }
        }
    }
    for i in (0..provides.len()).rev() {
        let indent = "  ".repeat(1 + handlers.len() + i);
        let _ = writeln!(body, "{indent}}}");
    }
    for (depth, (handler, kind)) in handlers.iter().enumerate().rev() {
        let indent = "  ".repeat(1 + depth);
        match kind {
            SaveHandlerKind::Arms => {
                let _ = writeln!(body, "{indent}with");
                for line in handler.trim().lines() {
                    if line.trim().is_empty() {
                        body.push('\n');
                    } else {
                        let _ = writeln!(body, "{indent}{line}");
                    }
                }
            }
            SaveHandlerKind::Thunk { returns_task } => {
                let suffix = if *returns_task { "))" } else { ")" };
                let _ = writeln!(body, "{indent}{suffix}");
            }
            SaveHandlerKind::Task { returns_task } => {
                let suffix = if *returns_task { "}))" } else { "})" };
                let _ = writeln!(body, "{indent}{suffix}");
            }
        }
    }
    body
}

fn build_session_function(
    scratch: &mut Session,
    session_items: &[SessionItem<'_>],
    handles: &[&str],
    provides: &[&str],
) -> Result<(String, String, BTreeSet<String>), String> {
    let classified_handles: Vec<(&str, SaveHandlerKind)> = handles
        .iter()
        .map(|h| (*h, classify_handler(scratch, h)))
        .collect();

    let mut stmts: Vec<String> = Vec::with_capacity(session_items.len() + 1);
    for item in session_items {
        match item {
            SessionItem::LetBang(raw) => {
                let (pat, rhs) = split_let_bang_source(raw)?;
                let is_eff = is_task_in_block(scratch, &stmts, &rhs, &classified_handles, provides);
                if is_eff {
                    stmts.push(format!("let {pat} = await ({rhs})"));
                } else {
                    stmts.push(format!("let {pat} = {rhs}"));
                }
            }
            SessionItem::LocalDecl(raw) => {
                stmts.push(raw.trim().to_owned());
            }
        }
    }
    stmts.push("()".to_owned());

    let body = render_wrapped_body(&stmts, &classified_handles, provides);

    let probe_expr = format!("fun () ->\n{body}");
    let inferred = scratch.type_of_expr(&probe_expr).map_err(|diags| {
        let summary = diags
            .into_iter()
            .map(|d| d.message)
            .collect::<Vec<_>>()
            .join("; ");
        format!("could not infer `session` signature for `:save`: {summary}")
    })?;
    let mut extra_mods = BTreeSet::new();
    collect_external_type_modules(&inferred, &mut extra_mods);
    let sig = show_signature_external_qualified(&inferred);
    Ok((sig, body, extra_mods))
}

fn is_task_in_block(
    scratch: &mut Session,
    prior: &[String],
    rhs: &str,
    handlers: &[(&str, SaveHandlerKind)],
    provides: &[&str],
) -> bool {
    let mut probe_stmts = Vec::with_capacity(prior.len() + 1);
    probe_stmts.extend(prior.iter().cloned());
    probe_stmts.push(rhs.to_owned());

    // Prefer checking inside active non-task-returning handlers and `provide`
    // layers so handled effects / provided services resolve identically to the
    // final `session ()` body, falling back to an unwrapped lambda probe.
    let probe_handlers: Vec<(&str, SaveHandlerKind)> = handlers
        .iter()
        .copied()
        .filter(|(_, kind)| {
            matches!(
                kind,
                SaveHandlerKind::Arms
                    | SaveHandlerKind::Thunk {
                        returns_task: false
                    }
            )
        })
        .collect();
    let ty = if !probe_handlers.is_empty() || !provides.is_empty() {
        let wrapped = render_wrapped_body(&probe_stmts, &probe_handlers, provides);
        let probe = format!("fun () ->\n{wrapped}");
        scratch.type_of_expr(&probe).ok().or_else(|| {
            let plain = render_wrapped_body(&probe_stmts, &[], &[]);
            scratch.type_of_expr(&format!("fun () ->\n{plain}")).ok()
        })
    } else {
        let plain = render_wrapped_body(&probe_stmts, &[], &[]);
        scratch.type_of_expr(&format!("fun () ->\n{plain}")).ok()
    };

    let Some(ty) = ty else {
        return false;
    };
    let ret = match strip_wrappers(&ty) {
        Type::Fun { result, .. } => result.as_ref(),
        other => other,
    };
    inspect_task(ret, &[], &[]).is_some()
}

fn split_let_bang_source(raw: &str) -> Result<(String, String), String> {
    let parsed = parse(raw, FileId::new(0));
    let decl = parsed
        .tree
        .nodes()
        .find(|n| n.kind == K::LetDecl && n.has_token(K::Bang))
        .ok_or_else(|| format!("expected `let!` binding, got `{raw}`"))?;
    let bang_end = decl
        .child_tokens()
        .find(|t| t.kind == K::Bang)
        .map(|t| t.end as usize)
        .ok_or_else(|| format!("missing `!` in `{raw}`"))?;
    let eq = decl
        .child_tokens()
        .find(|t| t.kind == K::Eq)
        .ok_or_else(|| format!("missing `=` in `{raw}`"))?;
    let pat = raw[bang_end..eq.start as usize].trim().to_owned();
    let rhs = raw[eq.end as usize..].trim().to_owned();
    Ok((pat, rhs))
}
