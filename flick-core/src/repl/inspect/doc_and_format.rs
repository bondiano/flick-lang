use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::ptr;

use super::{DocSection, ExportMatch, ResolvedSymbol, Session};
use crate::diagnostics::suggest::closest;
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::doc;
use crate::iface::Interface;
use crate::repl::doc_render::render_doc_markdown;
use crate::repl::let_bang::is_internal_binding;
use crate::repl::value::PrintOptions;
use crate::source::{FileId, Span};
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::lex;
use crate::syntax::parse;
use crate::types::{
    Form, Instance, Type, TypeDef, builtin_sources, builtins, implicit_package_of, show_type,
};

impl Session {
    /// Resolves a memory-IR `(file, byte_offset)` span to `(display_path, 1_based_line)`,
    /// mapping committed REPL phrase modules back to their original `<repl:N>` line.
    #[must_use]
    pub fn resolve_span_location(&self, file: u32, start: u32) -> Option<(String, u32)> {
        let file_id = FileId::new(file);
        if let Some((input_file, layout)) = self.module_layouts.get(&file_id) {
            let src = self.sources.get(*input_file);
            let line = layout
                .place(Span::new(file_id, start, start), *input_file)
                .map_or(1, |mapped| src.line_col(mapped.start).0);
            return Some((src.path.clone(), line));
        }
        let src = self.sources.files().nth(file as usize)?;
        let (line, _) = src.line_col(start);
        Some((src.path.clone(), line))
    }

    /// Resolves a `Module.name` symbol to its source path and 1-based line number
    /// when no direct IR instruction span is available (e.g. built-in stdlib helpers).
    #[must_use]
    pub fn resolve_symbol_location(&self, module: &str, name: &str) -> Option<(String, u32)> {
        if let Some(n) = phrase_number_of(module) {
            let tag = format!("<repl:{n}>");
            if let Some(src) = self.sources.files().find(|f| f.path == tag) {
                let let_prefix = format!("let {name}");
                let rec_prefix = format!("let rec {name}");
                let sig_prefix = format!("{name} :");
                let line = src
                    .text
                    .lines()
                    .enumerate()
                    .find_map(|(idx, line)| {
                        let trimmed = line.trim_start();
                        (trimmed.starts_with(&let_prefix)
                            || trimmed.starts_with(&rec_prefix)
                            || trimmed.starts_with(&sig_prefix))
                        .then(|| u32::try_from(idx + 1).unwrap_or(u32::MAX))
                    })
                    .unwrap_or(1);
                return Some((tag, line));
            }
            return Some((tag, 1));
        }
        if let Some(iface) = builtins().iter().find(|i| i.module == module) {
            let path = builtin_source_path(module);
            let line = iface
                .exports
                .iter()
                .find(|e| e.entity.name == name)
                .and_then(|e| e.at)
                .and_then(|[start, _]| builtin_line_number(module, start))
                .and_then(|l| u32::try_from(l).ok())
                .unwrap_or(1);
            return Some((path, line));
        }
        None
    }

    pub(super) fn collect_symbol_doc_sections(&self, resolved: &ResolvedSymbol) -> Vec<DocSection> {
        match resolved {
            ResolvedSymbol::Operation {
                display_name,
                service,
                operation,
                effect,
            } => {
                let header = Self::format_operation_info(display_name, service, operation, *effect);
                let markdown = self
                    .lookup_member_doc(
                        &service.defining_module,
                        &service.export.entity.name,
                        &operation.name,
                    )
                    .filter(|s| !s.trim().is_empty());
                vec![DocSection { header, markdown }]
            }
            ResolvedSymbol::Exports {
                display_name,
                entries,
            } => entries
                .iter()
                .map(|entry| DocSection {
                    header: self.format_export_header(display_name, &entry.export),
                    markdown: self
                        .lookup_export_doc(entry)
                        .filter(|s| !s.trim().is_empty()),
                })
                .collect(),
        }
    }

    pub(super) fn collect_module_doc_section(&self, iface: &Interface) -> DocSection {
        let header = format!("module {}", iface.module);
        let markdown = self
            .module_source_text(&iface.module)
            .and_then(doc::module_comment)
            .filter(|s| !s.trim().is_empty());
        DocSection { header, markdown }
    }

    fn lookup_export_doc(&self, matched: &ExportMatch) -> Option<String> {
        let name = &matched.export.entity.name;
        if let Some(iface) = self.find_module_interface(&matched.defining_module)
            && let Some(comment) = iface.docs.get(name)
        {
            return Some(comment.clone());
        }
        if let Some(parent) = matched.export.parent.as_deref()
            && let Some(comment) = self.lookup_member_doc(&matched.defining_module, parent, name)
        {
            return Some(comment);
        }
        self.module_source_text(&matched.defining_module)
            .and_then(|text| doc::comments(text).remove(name))
    }

    fn lookup_member_doc(&self, module: &str, parent: &str, member: &str) -> Option<String> {
        let text = self.module_source_text(module)?;
        let parsed = parse(text, FileId::new(0));
        for decl in parsed.tree.nodes() {
            if !matches!(decl.kind, K::ClassDecl | K::ServiceDecl) {
                continue;
            }
            let decl_name = decl
                .child_tokens()
                .find(|t| t.kind == K::Con)
                .map(|t| t.text(text));
            if decl_name != Some(parent) {
                continue;
            }
            let members = decl.nodes().find(|n| n.kind == K::Members)?;
            let sig = members.nodes().find(|n| {
                n.kind == K::Signature
                    && n.child_tokens()
                        .find(|t| t.kind == K::Ident)
                        .is_some_and(|t| t.text(text) == member)
            })?;
            return doc::leading_doc(members, sig, text).or_else(|| {
                if ptr::eq(members.nodes().next()?, sig) {
                    doc::leading_doc(decl, members, text)
                } else {
                    None
                }
            });
        }
        None
    }

    fn module_source_text(&self, module: &str) -> Option<&str> {
        if let Some(n) = phrase_number_of(module) {
            let path = self.repl_module_path(&format!("Repl.P{n}"));
            if let Some(text) = self.files.get(&path) {
                return Some(text.as_str());
            }
        }
        if let Some(text) = self.loaded_module_source(module) {
            return Some(text);
        }
        builtin_sources()
            .iter()
            .find(|(name, _)| *name == module)
            .map(|(_, text)| *text)
    }

    pub(super) fn unknown_symbol_diagnostic(&self, file: FileId, query: &str) -> Diagnostic {
        let span = Span::new(file, 0, u32::try_from(query.len()).unwrap_or(0));
        let candidates = self.symbol_candidates(query);
        let suggestion = closest(query, candidates.iter().map(String::as_str)).map(str::to_owned);
        Diagnostic::error(codes::T001, format!("cannot find `{query}`"), span)
            .did_you_mean(span, || suggestion)
    }

    pub(super) fn unknown_module_diagnostic(&self, file: FileId, query: &str) -> Diagnostic {
        let span = Span::new(file, 0, u32::try_from(query.len()).unwrap_or(0));
        let candidates = self.module_candidates();
        let suggestion = closest(query, candidates.iter().map(String::as_str)).map(str::to_owned);
        Diagnostic::error(codes::T001, format!("cannot find module `{query}`"), span)
            .did_you_mean(span, || suggestion)
    }

    fn symbol_candidates(&self, query: &str) -> Vec<String> {
        let mut set = BTreeSet::new();
        if let Some((qualifier, _)) = query.rsplit_once('.') {
            let mod_name = self.resolve_module_name(qualifier);
            if let Some(iface) = self.find_module_interface(&mod_name) {
                for export in &iface.exports {
                    if !is_internal_binding(&export.entity.name) {
                        set.insert(format!("{qualifier}.{}", export.entity.name));
                    }
                }
            }
            if let Some(ResolvedSymbol::Exports { entries, .. }) = self.resolve_symbol(qualifier) {
                for entry in entries {
                    if let Some(TypeDef {
                        form: Form::Service { operations, .. },
                        ..
                    }) = &entry.export.definition
                    {
                        for op in operations {
                            set.insert(format!("{qualifier}.{}", op.name));
                        }
                    }
                }
            }
            // If qualifier itself is misspelled, also suggest qualified module names.
            if set.is_empty() {
                for module in self.module_candidates() {
                    if let Some((_, member)) = query.rsplit_once('.')
                        && let Some(iface) = self.find_module_interface(&module)
                        && iface.exports.iter().any(|e| e.entity.name == member)
                    {
                        set.insert(format!("{module}.{member}"));
                    }
                }
            }
        } else {
            for (_, name) in self.scope.names.keys() {
                if !is_internal_binding(name) {
                    set.insert(name.clone());
                }
            }
            for export in self.project_open_exports() {
                set.insert(export.entity.name.clone());
            }
            if let Some(prelude) = builtins().iter().find(|i| i.module == "Prelude") {
                for export in &prelude.exports {
                    set.insert(export.entity.name.clone());
                }
            }
            for module in self.module_candidates() {
                set.insert(module);
            }
        }
        set.into_iter().collect()
    }

    fn module_candidates(&self) -> Vec<String> {
        let mut set = BTreeSet::new();
        set.insert("Repl".to_owned());
        for iface in builtins() {
            if !iface.private {
                set.insert(iface.module.clone());
            }
        }
        for (iface, _) in &self.extra_interfaces {
            if !iface.private {
                set.insert(iface.module.clone());
            }
        }
        for (module, alias) in &self.scope.modules {
            set.insert(module.clone());
            if let Some(alias) = alias {
                set.insert(alias.clone());
            }
        }
        for phrase in &self.phrases {
            set.insert(phrase.module.clone());
        }
        set.into_iter().collect()
    }
}

pub(super) fn format_location(matched: &ExportMatch) -> String {
    if let Some(n) = matched.phrase_number {
        return format!("<repl:{n}>");
    }
    let module = &matched.defining_module;
    let path = builtin_source_path(module);
    let line = matched
        .export
        .at
        .and_then(|[start, _]| builtin_line_number(module, start));
    match line {
        Some(line) => format!("{path}:{line}"),
        None => path,
    }
}

pub(super) fn format_doc_body(header: &str, doc: Option<&str>, options: &PrintOptions) -> String {
    match doc {
        Some(comment) if !comment.trim().is_empty() => {
            let rendered = render_doc_markdown(comment, options);
            format!("{header}\n\n{rendered}")
        }
        _ => format!("{header}\n\n(no documentation comment)"),
    }
}

pub(super) fn phrase_number_of(module: &str) -> Option<usize> {
    module.strip_prefix("Repl.P")?.parse::<usize>().ok()
}

fn builtin_source_path(module: &str) -> String {
    let root = if implicit_package_of(module).is_some() {
        "packages/std/src"
    } else {
        "packages/core/src"
    };
    format!("{root}/{}.fl", module.replace('.', "/"))
}

fn builtin_line_number(module: &str, byte_offset: u32) -> Option<usize> {
    let (_, text) = builtin_sources().iter().find(|(m, _)| *m == module)?;
    let offset = (byte_offset as usize).min(text.len());
    let line = text[..offset].bytes().filter(|&b| b == b'\n').count() + 1;
    Some(line)
}

pub(super) fn format_params(params: &[String]) -> String {
    let mut out = String::new();
    for param in params {
        let _ = write!(out, " {param}");
    }
    out
}

pub(super) fn format_constraints(constraints: &[Type]) -> String {
    match constraints {
        [] => String::new(),
        [one] => format!("{} => ", show_type(one)),
        many => {
            let joined: Vec<String> = many.iter().map(show_type).collect();
            format!("({}) => ", joined.join(", "))
        }
    }
}

pub(super) fn format_instance_head(inst: &Instance) -> String {
    let ctx = format_constraints(&inst.context);
    format!("{ctx}{}", inst.name)
}

/// Desugars Haskell/ML-style operator sections (`(+)`, `(+ 1)`, `(1 +)`, `(==)`,
/// `(++)`, etc.) for `:t` when `trimmed` is parenthesized and is either a bare
/// operator or fails to parse as an ordinary Flick expression.
pub(super) fn desugar_operator_section(trimmed: &str, file: FileId) -> Option<String> {
    let inner = strip_outer_parens(trimmed)?;
    let (raw, lex_diags) = lex(inner, file);
    if lex_diags.iter().any(|d| d.severity == Severity::Error) {
        return None;
    }
    let tokens: Vec<_> = raw
        .iter()
        .filter(|t| !t.kind.is_trivia() && t.kind != K::Eof)
        .collect();
    if tokens.is_empty() {
        return None;
    }

    // Bare operator: `(+)`, `(==)`, `(++)`, `(<)`, ...
    if tokens.len() == 1 && tokens[0].kind.is_binary_op() {
        let op = &inner[tokens[0].start as usize..tokens[0].end as usize];
        return Some(format!(
            "fun __repl_lhs __repl_rhs -> __repl_lhs {op} __repl_rhs"
        ));
    }

    // Only treat as a left/right section if `trimmed` is NOT already a valid
    // Flick expression (so `(-1)` or `(1 + 2)` stays untouched).
    let probe = format!("let __probe = {trimmed}\n");
    let parsed_probe = parse(&probe, file);
    if !parsed_probe
        .diagnostics
        .iter()
        .any(|d| d.severity == Severity::Error)
    {
        return None;
    }

    // Right section: `(<op> <rhs>)`, e.g. `(+ 1)`, `(== 0)`, `(++ "!")`.
    if tokens[0].kind.is_binary_op() {
        let op = &inner[tokens[0].start as usize..tokens[0].end as usize];
        let rhs = inner[tokens[0].end as usize..].trim();
        if !rhs.is_empty() {
            return Some(format!("fun __repl_lhs -> __repl_lhs {op} ({rhs})"));
        }
    }

    // Left section: `(<lhs> <op>)`, e.g. `(1 +)`, `("a" ++)`.
    if let Some(last) = tokens.last()
        && last.kind.is_binary_op()
    {
        let op = &inner[last.start as usize..last.end as usize];
        let lhs = inner[..last.start as usize].trim();
        if !lhs.is_empty() {
            return Some(format!("fun __repl_rhs -> ({lhs}) {op} __repl_rhs"));
        }
    }

    None
}

/// Strips one balanced pair of enclosing parentheses `( ... )` if the opening
/// `(` at byte 0 matches the closing `)` at the final byte.
fn strip_outer_parens(text: &str) -> Option<&str> {
    if !text.starts_with('(') || !text.ends_with(')') {
        return None;
    }
    let mut depth = 0i32;
    let mut in_string = false;
    let mut escaped = false;
    for (idx, ch) in text.char_indices() {
        if in_string {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_string = false;
            }
            continue;
        }
        match ch {
            '"' => in_string = true,
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return (idx + 1 == text.len()).then(|| text[1..text.len() - 1].trim());
                }
            }
            _ => {}
        }
    }
    None
}
