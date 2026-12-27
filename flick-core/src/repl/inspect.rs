//! Non-evaluating REPL inspection commands: `:t`, `:k`, `:i`, `:browse`, `:ls`, and `:doc`.

use std::collections::BTreeSet;

use super::Session;
use super::let_bang::is_internal_binding;
use super::render::{Layout, Space};
use super::value::PrintOptions;

use crate::diagnostics::{Diagnostic, Severity};
use crate::iface::{Decl, Export, Interface, Namespace};
use crate::implicit_packages::STD;
use crate::resolve::module_syntax;
use crate::syntax::parse;
use crate::types::{
    EvalBudget, Form, Kind, Operation, STD_PRELUDE, Type, TypeDef, TypeQueryOptions,
    TypeQueryReport, builtins, evaluate_type_query, std_prelude, written,
};

mod doc_and_format;
mod info;
mod list;

use doc_and_format::format_doc_body;
pub(super) use doc_and_format::phrase_number_of;

const TYPE_QUERY_BINDING: &str = "__repl_type";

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

/// A resolved target of `:i` or `:doc`.
pub(super) enum ResolvedSymbol {
    /// One or more exports with the same name (for example a type and its
    /// constructor sharing a name).
    Exports {
        display_name: String,
        entries: Vec<ExportMatch>,
    },
    /// A qualified service or effect operation (`Ask.ask`, `Host.Console.stdout_line`).
    Operation {
        display_name: String,
        service: Box<ExportMatch>,
        operation: Operation,
        effect: bool,
    },
}

#[derive(Clone)]
pub(super) struct ExportMatch {
    pub(super) export: Export,
    /// Defining module's interface (used for docs, members, and location).
    pub(super) defining_module: String,
    /// 1-based REPL phrase number when defined in the session.
    pub(super) phrase_number: Option<usize>,
    /// Earlier 1-based REPL phrase numbers shadowed by this binding.
    pub(super) shadowed_phrases: Vec<usize>,
}

impl Session {
    /// Pending queries use the same implicit imports as a submitted phrase.
    pub(super) fn session_prelude(&self) -> Option<&'static Interface> {
        std_prelude().filter(|_| match self.selected_packages() {
            Some(selected) => selected.contains(&STD),
            None => self.project.config.imports_std_prelude(),
        })
    }

    /// Checks `:t <expr>` as a throwaway phrase without evaluating it or
    /// mutating the session, returning its generalized type scheme.
    pub fn type_of_expr(&mut self, expr: &str) -> Result<Type, Vec<Diagnostic>> {
        let trimmed = expr.trim();
        let q = self.next_query_id();
        let module = format!("Repl.Q{q}");
        let path = self.repl_module_path(&module);
        let file = self.sources.add(format!("repl:type:{q}"), trimmed);
        if trimmed.is_empty() {
            return Err(vec![
                self.input_error(file, "expected an expression after `:t`".to_owned()),
            ]);
        }

        let body = trimmed;

        let mut own = BTreeSet::new();
        own.insert((Space::Value, TYPE_QUERY_BINDING.to_owned()));
        let head = self.command_head(&module, &own);
        let initial_layout = Layout::named_expression(&head, TYPE_QUERY_BINDING, body, None);
        let (mut layout, mut diagnostics, mut compilation) =
            self.check_and_sign(&path, initial_layout);
        if self.has_pure_init_error(&path, &diagnostics) {
            let task_layout = Layout::named_task_expression(&head, TYPE_QUERY_BINDING, body);
            (layout, diagnostics, compilation) = self.check_and_sign(&path, task_layout);
        }
        let placed = self.place(diagnostics, &path, &layout, file);
        self.files.remove(&path);
        if placed.iter().any(|d| d.severity == Severity::Error) {
            return Err(placed);
        }
        Self::binding_scheme(&compilation, &module, TYPE_QUERY_BINDING)
            .ok_or_else(|| vec![self.input_error(file, "could not infer a type".to_owned())])
    }

    /// Parses `:k <type>` via `parse_type_at` and infers its [`Kind`] without
    /// mutating the session.
    pub fn kind_of_type(&mut self, ty_src: &str) -> Result<Kind, Vec<Diagnostic>> {
        self.evaluate_kind_query(ty_src, EvalBudget::INTERACTIVE)
            .map(|report| report.kind)
    }

    /// Evaluates `:k <type>` with bounded interactive reduction, returning plain
    /// kind output for non-reducible types/kinds and appending reduction status
    /// (`= …`, `-- blocked on …`, or `-- reduction stopped: …`) for reducible calls.
    pub fn kind_report(&mut self, ty_src: &str) -> Result<String, Vec<Diagnostic>> {
        self.kind_report_with_budget(ty_src, EvalBudget::INTERACTIVE)
    }

    /// [`Session::kind_report`] with a caller-supplied [`EvalBudget`].
    pub fn kind_report_with_budget(
        &mut self,
        ty_src: &str,
        budget: EvalBudget,
    ) -> Result<String, Vec<Diagnostic>> {
        let report = self.evaluate_kind_query(ty_src, budget)?;
        let mut out = report.kind_display;
        report.status.append_to(&mut out, true);
        Ok(out)
    }

    fn evaluate_kind_query(
        &mut self,
        ty_src: &str,
        budget: EvalBudget,
    ) -> Result<TypeQueryReport, Vec<Diagnostic>> {
        let trimmed = ty_src.trim();
        let q = self.next_query_id();
        let module = format!("Repl.K{q}");
        let file = self.sources.add(format!("repl:kind:{q}"), trimmed);
        if trimmed.is_empty() {
            return Err(vec![self.input_error(
                file,
                "expected a type expression after `:k`".to_owned(),
            )]);
        }
        let head = self.command_head(&module, &BTreeSet::new());
        let head_file = self.sources.add(format!("repl:kind-head:{q}"), &head);
        let parsed_head = parse(&head, head_file);
        let mut syntax = self.with_ids(module_syntax(&parsed_head.tree, &head, head_file));
        let prelude = self.session_prelude();
        if prelude.is_some() {
            syntax.import_implicitly(STD_PRELUDE, head_file);
        }
        let imported = |name: &str| {
            (self.phrase_interface(name))
                .or_else(|| self.loaded_module_interface(name))
                .or_else(|| builtins().iter().chain(prelude).find(|i| i.module == name))
                .cloned()
        };
        let opts = TypeQueryOptions {
            own_declarations: None,
            local_vars: &[],
            budget,
            cancelled: None,
            calls: 0,
        };
        evaluate_type_query(
            trimmed,
            file,
            &module,
            &syntax,
            &imported,
            builtins(),
            &opts,
        )
    }

    /// Formats `:i <name>` showing what the name is, its signature/definition,
    /// where it is defined (`file:line` or `<repl:N>`), shadowing notes, and
    /// instances in scope.
    pub fn info_of(&mut self, name: &str) -> Result<String, Vec<Diagnostic>> {
        let trimmed = name.trim();
        let q = self.next_query_id();
        let file = self.sources.add(format!("repl:info:{q}"), trimmed);
        if trimmed.is_empty() {
            return Err(vec![
                self.input_error(file, "expected a name after `:i`".to_owned()),
            ]);
        }

        let Some(resolved) = self.resolve_symbol(trimmed) else {
            return Err(vec![self.unknown_symbol_diagnostic(file, trimmed)]);
        };

        let mut sections = Vec::new();
        match resolved {
            ResolvedSymbol::Operation {
                display_name,
                service,
                operation,
                effect,
            } => {
                sections.push(self.format_operation_info(
                    &display_name,
                    &service,
                    &operation,
                    effect,
                ));
            }
            ResolvedSymbol::Exports {
                display_name,
                entries,
            } => {
                for entry in entries {
                    sections.push(self.format_export_info(&display_name, &entry));
                }
            }
        }
        Ok(written(&sections.join("\n\n")).into_owned())
    }

    /// Formats `:browse <Module>` grouping exports by kind with signatures and
    /// marking session-defined items. An empty argument or `Repl` browses the
    /// live bindings of the current session.
    pub fn browse_module(&mut self, module_query: &str) -> Result<String, Vec<Diagnostic>> {
        let trimmed = module_query.trim();
        let q = self.next_query_id();
        let file = self.sources.add(format!("repl:browse:{q}"), trimmed);
        if trimmed.is_empty() || trimmed == "Repl" {
            return Ok(self.format_session_browse());
        }

        let resolved_name = self.resolve_module_name(trimmed);
        let Some(iface) = self.find_module_interface(&resolved_name) else {
            return Err(vec![self.unknown_module_diagnostic(file, trimmed)]);
        };

        Ok(written(&self.format_interface_browse(iface)).into_owned())
    }

    /// Resolves `:doc <name>` into structured signature headers and raw Markdown
    /// doc comments without mutating session state.
    pub fn doc_sections(&mut self, name: &str) -> Result<Vec<DocSection>, Vec<Diagnostic>> {
        let trimmed = name.trim();
        let q = self.next_query_id();
        let file = self.sources.add(format!("repl:doc:{q}"), trimmed);
        if trimmed.is_empty() {
            return Err(vec![
                self.input_error(file, "expected a name after `:doc`".to_owned()),
            ]);
        }

        if let Some(resolved) = self.resolve_symbol(trimmed) {
            return Ok(self.collect_symbol_doc_sections(&resolved));
        }

        let resolved_mod = self.resolve_module_name(trimmed);
        if let Some(iface) = self.find_module_interface(&resolved_mod) {
            return Ok(vec![self.collect_module_doc_section(iface)]);
        }

        Err(vec![self.unknown_symbol_diagnostic(file, trimmed)])
    }

    /// Formats `:doc <name>` rendering its Markdown doc comment for a terminal
    /// within `options.width` (using ANSI styling only when `options.color` is
    /// true), or printing its signature and noting the absence of documentation.
    pub fn doc_of(
        &mut self,
        name: &str,
        options: &PrintOptions,
    ) -> Result<String, Vec<Diagnostic>> {
        let sections = self.doc_sections(name)?;
        Ok(format_doc_sections(&sections, options))
    }

    pub(super) fn phrase_interface(&self, module: &str) -> Option<&Interface> {
        if let Some(n) = phrase_number_of(module)
            && let Some(phrase) = self.phrases.get(n.checked_sub(1)?)
            && phrase.module == module
        {
            return Some(&phrase.interface);
        }
        self.phrases
            .iter()
            .find(|p| p.module == module)
            .map(|p| &p.interface)
    }

    pub(super) fn find_module_interface(&self, module: &str) -> Option<&Interface> {
        self.phrase_interface(module)
            .or_else(|| {
                self.extra_interfaces
                    .iter()
                    .find(|(iface, _)| iface.module == module)
                    .map(|(iface, _)| iface)
            })
            .or_else(|| builtins().iter().find(|i| i.module == module))
            .or_else(|| {
                let (parent, child) = module.rsplit_once('.')?;
                self.find_module_interface(parent)?.modules.get(child)
            })
    }

    /// Returns `true` when `capability` (qualified such as `"Repl.P1.Clock"` or
    /// unqualified `"Clock"`) names a `service` declaration rather than an
    /// `effect` declaration.
    #[must_use]
    pub fn is_service(&self, capability: &str) -> bool {
        let is_non_effect_service = |iface: &Interface, name: &str| {
            iface
                .find(Namespace::Type, name)
                .and_then(|e| e.definition.as_ref())
                .is_some_and(|def| matches!(def.form, Form::Service { effect: false, .. }))
        };
        if let Some((module, name)) = capability.rsplit_once('.')
            && let Some(iface) = self.find_module_interface(module)
        {
            return is_non_effect_service(iface, name);
        }
        let short = capability.rsplit('.').next().unwrap_or(capability);
        if let Some((_, source_mod)) = self.scope.names.get(&(Space::Con, short.to_owned()))
            && let Some(iface) = self.find_module_interface(source_mod)
        {
            return is_non_effect_service(iface, short);
        }
        if let Some(phrase) = self
            .phrases
            .iter()
            .rev()
            .find(|p| p.interface.find(Namespace::Type, short).is_some())
        {
            return is_non_effect_service(&phrase.interface, short);
        }
        for (iface, _) in &self.extra_interfaces {
            if iface.find(Namespace::Type, short).is_some() {
                return is_non_effect_service(iface, short);
            }
        }
        builtins()
            .iter()
            .find(|i| i.find(Namespace::Type, short).is_some())
            .is_some_and(|iface| is_non_effect_service(iface, short))
    }

    pub(super) fn resolve_module_name(&self, name: &str) -> String {
        let (head, rest) = name.split_once('.').unwrap_or((name, ""));
        for (module, alias) in &self.scope.modules {
            if alias.as_deref() == Some(head) {
                return if rest.is_empty() {
                    module.clone()
                } else {
                    format!("{module}.{rest}")
                };
            }
        }
        self.module_id(name).unwrap_or_else(|| name.to_owned())
    }

    pub(super) fn resolve_symbol(&self, query: &str) -> Option<ResolvedSymbol> {
        if let Some((qualifier, member)) = query.rsplit_once('.') {
            return self.resolve_qualified(query, qualifier, member);
        }

        // Unqualified lookup follows the checker's explicit and implicit imports.
        let mut entries = Vec::new();
        let mut occupied = BTreeSet::new();
        for space in [Space::Con, Space::Value] {
            if let Some((phrase_idx, source_mod)) = self.scope.names.get(&(space, query.to_owned()))
            {
                let shadowed = self.earlier_phrases_defining(space, query, *phrase_idx);
                if let Some(iface) = self.find_module_interface(source_mod) {
                    for export in iface.exports.iter().filter(|e| {
                        e.entity.name == query && Space::of(e.entity.namespace) == space
                    }) {
                        if is_internal_binding(&export.entity.name) {
                            continue;
                        }
                        occupied.insert(space);
                        entries.push(ExportMatch {
                            export: export.clone(),
                            defining_module: export.entity.module.clone(),
                            phrase_number: phrase_number_of(&export.entity.module),
                            shadowed_phrases: shadowed.clone(),
                        });
                    }
                }
            }
        }

        for export in self.project_open_exports() {
            if export.entity.name == query {
                occupied.insert(Space::of(export.entity.namespace));
                entries.push(export_match(export));
            }
        }

        if let Some(prelude) = builtins().iter().find(|i| i.module == "Prelude") {
            let found = prelude
                .exports
                .iter()
                .filter(|e| {
                    e.entity.name == query && !occupied.contains(&Space::of(e.entity.namespace))
                })
                .map(export_match);
            entries.extend(found);
        }

        (!entries.is_empty()).then(|| ResolvedSymbol::Exports {
            display_name: query.to_owned(),
            entries,
        })
    }

    fn resolve_qualified(
        &self,
        full_query: &str,
        qualifier: &str,
        member: &str,
    ) -> Option<ResolvedSymbol> {
        // 1. Qualifier as a module name or alias (`List.map`, `Host.Console`).
        let mod_name = self.resolve_module_name(qualifier);
        if let Some(iface) = self.find_module_interface(&mod_name) {
            let found: Vec<ExportMatch> = iface
                .exports
                .iter()
                .filter(|e| e.entity.name == member && !is_internal_binding(&e.entity.name))
                .map(export_match)
                .collect();
            if !found.is_empty() {
                return Some(ResolvedSymbol::Exports {
                    display_name: full_query.to_owned(),
                    entries: found,
                });
            }
        }

        // 2. Qualifier as a class, service, or effect (`Show.show`, `Ask.ask`).
        if let Some(ResolvedSymbol::Exports { entries, .. }) = self.resolve_symbol(qualifier) {
            for service in entries {
                if matches!(service.export.decl, Decl::Class)
                    && let Some(export) = self
                        .find_module_interface(&service.defining_module)
                        .and_then(|i| i.find(Namespace::Value, member))
                        .filter(|e| {
                            e.parent.as_deref() == Some(service.export.entity.name.as_str())
                        })
                {
                    return Some(ResolvedSymbol::Exports {
                        display_name: full_query.to_owned(),
                        entries: vec![export_match(export)],
                    });
                }
                let matched_op = match service.export.definition.as_deref() {
                    Some(TypeDef {
                        form:
                            Form::Service {
                                operations, effect, ..
                            },
                        ..
                    }) => operations
                        .iter()
                        .find(|o| o.name == member)
                        .map(|op| (op.clone(), *effect)),
                    _ => None,
                };
                if let Some((operation, effect)) = matched_op {
                    return Some(ResolvedSymbol::Operation {
                        display_name: full_query.to_owned(),
                        service: Box::new(service),
                        operation,
                        effect,
                    });
                }
            }
        }

        None
    }

    fn earlier_phrases_defining(&self, space: Space, name: &str, newest_idx: usize) -> Vec<usize> {
        let mut earlier = Vec::new();
        for (idx, phrase) in self.phrases.iter().enumerate().take(newest_idx) {
            let defined_here = phrase
                .names
                .iter()
                .any(|e| e.entity.name == name && Space::of(e.entity.namespace) == space);
            if defined_here {
                earlier.push(idx + 1);
            }
        }
        earlier
    }
}

fn export_match(export: &Export) -> ExportMatch {
    ExportMatch {
        export: export.clone(),
        defining_module: export.entity.module.clone(),
        phrase_number: phrase_number_of(&export.entity.module),
        shadowed_phrases: Vec::new(),
    }
}
