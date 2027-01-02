use std::collections::HashSet;
use std::fmt::Write as _;
use std::ptr;

use super::{ExportMatch, ResolvedSymbol, Session};
use crate::diagnostics::suggest::closest;
use crate::diagnostics::{Diagnostic, codes};
use crate::doc;
use crate::iface::Interface;
use crate::repl::doc_render::render_doc_markdown;
use crate::repl::let_bang::is_hidden_binding;
use crate::repl::value::PrintOptions;
use crate::sort::sort_strings;
use crate::source::{FileId, Span};
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::parse;
use crate::types::{
    Form, Instance, Type, TypeDef, builtin_sources, builtins, implicit_package_of, show_type,
    written,
};

/// One resolved section of `:doc <name>`, pairing its plain signature/header
/// with its raw Markdown documentation comment (if documented).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DocSection {
    pub header: String,
    pub markdown: Option<String>,
}

/// Formats resolved `:doc` sections into terminal text within `options.width`.
#[must_use]
pub fn format_doc_sections(sections: &[DocSection], options: &PrintOptions) -> String {
    sections
        .iter()
        .map(|s| format_doc_body(&written(&s.header), s.markdown.as_deref(), options))
        .collect::<Vec<_>>()
        .join("\n\n")
}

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
                .map_or(1, |mapped| src.line_col(mapped.start).0.saturating_add(1));
            return Some((src.path.clone(), line));
        }
        let src = self.sources.files().nth(file as usize)?;
        let (line, _) = src.line_col(start);
        Some((src.path.clone(), line.saturating_add(1)))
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
                let header = self.format_operation_info(display_name, service, operation, *effect);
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

    pub(super) fn module_source_text(&self, module: &str) -> Option<&str> {
        if module.starts_with("Repl.") {
            let path = self.repl_module_path(module);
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

    pub(in crate::repl) fn unknown_symbol_diagnostic(
        &self,
        file: FileId,
        query: &str,
    ) -> Diagnostic {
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
        let mut set = HashSet::new();
        if let Some((qualifier, _)) = query.rsplit_once('.') {
            let mod_name = self.resolve_module_name(qualifier);
            if let Some(iface) = self.find_module_interface(&mod_name) {
                for export in &iface.exports {
                    if !is_hidden_binding(&export.entity.name) {
                        set.insert(format!("{qualifier}.{}", export.entity.name));
                    }
                }
            }
            if let Some(ResolvedSymbol::Exports { entries, .. }) = self.resolve_symbol(qualifier) {
                for entry in entries {
                    if let Some(TypeDef {
                        form: Form::Service { operations, .. },
                        ..
                    }) = entry.export.definition.as_deref()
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
                if !is_hidden_binding(name) {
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
        let mut out: Vec<String> = set.into_iter().collect();
        sort_strings(&mut out);
        out
    }

    fn module_candidates(&self) -> Vec<String> {
        let mut set = HashSet::new();
        set.insert("Repl".to_owned());
        for iface in builtins() {
            if !iface.private {
                set.insert(iface.module.clone());
            }
        }
        for (iface, _) in &self.extra_interfaces {
            if !iface.private {
                set.insert(self.import_path(&iface.module).into_owned());
            }
        }
        for (module, alias) in &self.scope.modules {
            set.insert(self.import_path(module).into_owned());
            if let Some(alias) = alias {
                set.insert(alias.clone());
            }
        }
        for phrase in &self.phrases {
            set.insert(phrase.module.clone());
        }
        let mut out: Vec<String> = set.into_iter().collect();
        sort_strings(&mut out);
        out
    }
    pub(super) fn format_location(&self, matched: &ExportMatch) -> String {
        if let Some(n) = matched.phrase_number {
            return format!("<repl:{n}>");
        }
        let module = &matched.defining_module;
        #[cfg(not(target_arch = "wasm32"))]
        if let Some(loaded) = self.loaded_modules.get(module) {
            if loaded.attached {
                return module.clone();
            }
            let path = self.external_host.as_ref().map_or_else(
                || loaded.path.display().to_string(),
                |host| host.display(&loaded.path),
            );
            let span_start = matched
                .export
                .at
                .or_else(|| {
                    loaded
                        .declarations
                        .find(matched.export.entity.namespace, &matched.export.entity.name)
                        .and_then(|e| e.at)
                })
                .map(|[start, _]| start);
            return match span_start {
                Some(start) => {
                    let line = self.sources.get(loaded.file).line_col(start).0 as usize + 1;
                    format!("{path}:{line}")
                }
                None => path,
            };
        }
        if let Some((iface, _)) = self
            .extra_interfaces
            .iter()
            .find(|(i, _)| i.module == *module)
            && let Some(source) = &iface.source
        {
            return source.clone();
        }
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
}

pub(super) fn format_doc_body(header: &str, doc: Option<&str>, options: &PrintOptions) -> String {
    match doc {
        Some(comment) if !comment.trim().is_empty() => {
            let cleaned = doc::format_for_display(comment);
            if cleaned.trim().is_empty() {
                return format!("{header}\n\n(no documentation comment)");
            }
            let rendered = render_doc_markdown(&cleaned, options);
            format!("{header}\n\n{rendered}")
        }
        _ => format!("{header}\n\n(no documentation comment)"),
    }
}

pub(in crate::repl) fn phrase_number_of(module: &str) -> Option<usize> {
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
        [one] => {
            let shown = show_type(one);
            if matches!(one, Type::Forall { .. }) {
                format!("({shown}) => ")
            } else {
                format!("{shown} => ")
            }
        }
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
