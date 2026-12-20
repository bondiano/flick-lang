//! Generated `session ()` body synthesis and `let!` / `:handle` / `:provide`
//! wrapping for REPL `:save`.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use crate::source::FileId;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::parse;
use crate::types::{Type, show_signature_external_qualified};

use super::super::Session;
use super::super::analysis::{HandlerStyle, inspect_task, strip_wrappers};
use super::super::save_helpers::collect_external_type_modules;

pub(super) enum SessionItem<'a> {
    LetBang(&'a str),
    LocalDecl(&'a str),
}

#[derive(Clone, Copy)]
enum SaveHandlerKind {
    Arms,
    Thunk { returns_task: bool },
    Task { returns_task: bool },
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

pub(super) fn build_session_function(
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

pub(super) fn split_let_bang_source(raw: &str) -> Result<(String, String), String> {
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
