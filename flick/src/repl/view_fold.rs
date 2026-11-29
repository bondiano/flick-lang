//! Folds session/runtime prelude imports behind `… N lines of session code`
//! for REPL code views (`:js`, `:go`, `:lua`).

use super::view::{CodeViewKind, ViewScope};

/// Folds session prelude lines for `kind` unless `scope` is [`ViewScope::All`].
#[must_use]
pub(super) fn fold(kind: CodeViewKind, raw: &str, scope: ViewScope) -> String {
    let trimmed = raw.trim_end_matches('\n');
    if scope == ViewScope::All {
        return trimmed.to_owned();
    }
    match kind {
        CodeViewKind::Js => fold_js(trimmed),
        CodeViewKind::Go => fold_go(trimmed),
        CodeViewKind::Lua => fold_lua(trimmed),
        // `:ir` and `:bc` fold session modules/functions at emission time.
        CodeViewKind::Ir | CodeViewKind::Bytecode => trimmed.to_owned(),
    }
}

fn fold_js(text: &str) -> String {
    let lines: Vec<&str> = text.lines().collect();
    let mut start = 0;
    while start < lines.len() {
        let t = lines[start].trim();
        if t.is_empty()
            || t.starts_with("//")
            || t.starts_with("import ")
            || t.starts_with("import{")
            || t.starts_with("import*")
        {
            start += 1;
        } else {
            break;
        }
    }
    let mut end = lines.len();
    while end > start {
        let t = lines[end - 1].trim();
        if t.is_empty() || t.starts_with("//# sourceMappingURL=") {
            end -= 1;
        } else {
            break;
        }
    }
    assemble_folded(&lines, start, end)
}

fn fold_go(text: &str) -> String {
    let lines: Vec<&str> = text.lines().collect();
    let mut start = 0;
    let mut in_import_block = false;
    while start < lines.len() {
        let t = lines[start].trim();
        if in_import_block {
            start += 1;
            if t == ")" {
                in_import_block = false;
            }
            continue;
        }
        if t.is_empty()
            || t.starts_with("//")
            || t.starts_with("package ")
            || t.starts_with("var _ = ")
        {
            start += 1;
        } else if t.starts_with("import (") {
            in_import_block = true;
            start += 1;
        } else if t.starts_with("import ") {
            start += 1;
        } else {
            break;
        }
    }
    assemble_folded(&lines, start, lines.len())
}

fn fold_lua(text: &str) -> String {
    let lines: Vec<&str> = text.lines().collect();
    let mut start = 0;
    while start < lines.len() {
        let t = lines[start].trim();
        if t.is_empty()
            || t.starts_with("--")
            || t == "local _, ns = ..."
            || t.starts_with("local K = ")
            || t == "local M = {}"
            || (t.starts_with("ns[") && t.ends_with("= M"))
            || (t.starts_with("local ") && t.contains(" = ns["))
        {
            start += 1;
        } else {
            break;
        }
    }
    let mut end = lines.len();
    while end > start {
        let t = lines[end - 1].trim();
        if t.is_empty() || t == "return M" {
            end -= 1;
        } else {
            break;
        }
    }
    assemble_folded(&lines, start, end)
}

fn assemble_folded(lines: &[&str], start: usize, end: usize) -> String {
    if start >= end {
        return lines.join("\n");
    }
    let body = &lines[start..end];
    let trailing = lines.len().saturating_sub(end);
    let mut out = Vec::with_capacity(body.len() + 2);
    if start > 0 {
        let unit = if start == 1 { "line" } else { "lines" };
        out.push(format!("… {start} {unit} of session code"));
    }
    out.extend(body.iter().map(|&line| line.to_owned()));
    if trailing > 0 {
        let unit = if trailing == 1 { "line" } else { "lines" };
        out.push(format!("… {trailing} {unit} of session code"));
    }
    out.join("\n")
}
