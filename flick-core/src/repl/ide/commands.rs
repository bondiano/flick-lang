//! Session-aware argument completion for REPL `:` commands (`:t`, `:k`, `:i`,
//! `:browse`, `:ls`, `:doc`, `:set`, `:backend`, `:search`, `:compare`, and code-view
//! commands).

use std::collections::BTreeSet;

use super::command_catalog::{
    complete_backend_names, complete_flag_prefix, complete_set_args, maybe_complete_flags,
    skip_leading_flags,
};
use super::complete::{ReplCompletion, decl_completion_kind, doc_first_line, word_prefix};
use super::{EXPR_COMMANDS, MODULE_COMMANDS, SYMBOL_COMMANDS, TYPE_COMMANDS, clamp_char_boundary};
use crate::doc;
use crate::iface::{Export, Namespace};
use crate::repl::Session;
use crate::repl::let_bang::is_internal_binding;
use crate::repl::render::Space;
use crate::sort::filled;
use crate::types::{Form, TypeDef, builtin_sources, builtins, sees_module, show_signature};

const VIEW_COMMANDS: &[&str] = &[":js", ":go", ":ir", ":bc", ":bytecode"];

impl Session {
    pub(super) fn complete_command_arg(
        &self,
        cmd: &str,
        arg: &str,
        rel_cursor: usize,
        dotted: bool,
    ) -> Vec<ReplCompletion> {
        let clamped = clamp_char_boundary(arg, rel_cursor);
        if matches!(cmd, ":alloc" | ":time" | ":profile") {
            return self.complete_measure_arg(cmd, arg, clamped, dotted);
        }
        if EXPR_COMMANDS.contains(&cmd) {
            let rel = u32::try_from(clamped).unwrap_or(u32::MAX);
            return self.complete_flick_phrase(arg, rel, dotted, cmd == ":handle");
        }
        if VIEW_COMMANDS.contains(&cmd) {
            return self.complete_flagged_expr(cmd, arg, clamped, dotted);
        }
        if cmd == ":compare" {
            return self.complete_compare_arg(arg, clamped, dotted);
        }
        if cmd == ":search" {
            return complete_flag_prefix(arg, clamped, &[("--all", "show every matching result")]);
        }
        if cmd == ":reload" {
            return complete_flag_prefix(
                arg,
                clamped,
                &[("--force", "confirm a full reload if types changed")],
            );
        }
        if cmd == ":stack" {
            return complete_flag_prefix(
                arg,
                clamped,
                &[("--handlers", "show handlers installed around each frame")],
            );
        }
        if TYPE_COMMANDS.contains(&cmd) {
            return self.complete_type_names(arg, clamped, dotted);
        }
        if MODULE_COMMANDS.contains(&cmd) {
            return self.complete_module_names(arg, clamped);
        }
        if cmd == ":ls" {
            return self.complete_list_names(arg, clamped, dotted);
        }
        if SYMBOL_COMMANDS.contains(&cmd) {
            return self.complete_symbol_names(arg, clamped, dotted);
        }
        if cmd == ":backend" {
            return complete_backend_names(arg, clamped);
        }
        if cmd == ":set" {
            return complete_set_args(arg, clamped);
        }
        Vec::new()
    }

    fn complete_flagged_expr(
        &self,
        cmd: &str,
        arg: &str,
        rel_cursor: usize,
        dotted: bool,
    ) -> Vec<ReplCompletion> {
        let flags: &[(&str, &str)] = if cmd == ":ir" {
            &[
                ("--opt", "show optimized IR"),
                ("--all", "include session prelude and imports"),
            ]
        } else {
            &[
                ("--all", "include session prelude and imports"),
                ("--debug", "emit with debug profile"),
                ("--release", "emit with release profile"),
            ]
        };
        if let Some(flag_items) = maybe_complete_flags(arg, rel_cursor, flags) {
            return flag_items;
        }
        let expr_start = skip_leading_flags(arg, rel_cursor, &[]);
        if rel_cursor < expr_start {
            return Vec::new();
        }
        let rel = u32::try_from(rel_cursor - expr_start).unwrap_or(u32::MAX);
        self.complete_flick_phrase(&arg[expr_start..], rel, dotted, false)
    }

    fn complete_measure_arg(
        &self,
        cmd: &str,
        arg: &str,
        rel_cursor: usize,
        dotted: bool,
    ) -> Vec<ReplCompletion> {
        let (flags, value_flags): (&[(&str, &str)], &[&str]) = match cmd {
            ":alloc" => (
                &[(
                    "--check-leaks",
                    "fail if any heap object remains live after evaluation",
                )],
                &[],
            ),
            ":time" => (
                &[(
                    "--runs",
                    "number of timed runs (reports median and IQR when > 1)",
                )],
                &["--runs"],
            ),
            _ => (
                &[
                    ("--interval", "sampling interval in VM instructions"),
                    ("--folded", "write folded stack samples to a file path"),
                ],
                &["--interval", "--folded"],
            ),
        };
        if let Some(flag_items) = maybe_complete_flags(arg, rel_cursor, flags) {
            return flag_items;
        }
        let expr_start = skip_leading_flags(arg, rel_cursor, value_flags);
        if rel_cursor < expr_start {
            return Vec::new();
        }
        let rel = u32::try_from(rel_cursor - expr_start).unwrap_or(u32::MAX);
        self.complete_flick_phrase(&arg[expr_start..], rel, dotted, false)
    }

    fn complete_compare_arg(
        &self,
        arg: &str,
        rel_cursor: usize,
        dotted: bool,
    ) -> Vec<ReplCompletion> {
        let flags = &[
            ("--backends", "comma-separated backends (e.g. vm,js,go)"),
            ("--pure", "reject effectful expressions"),
        ];
        if let Some(flag_items) = maybe_complete_flags(arg, rel_cursor, flags) {
            return flag_items;
        }
        let expr_start = skip_leading_flags(arg, rel_cursor, &["--backends"]);
        if rel_cursor < expr_start {
            return Vec::new();
        }
        let rel = u32::try_from(rel_cursor - expr_start).unwrap_or(u32::MAX);
        self.complete_flick_phrase(&arg[expr_start..], rel, dotted, false)
    }

    fn complete_type_names(
        &self,
        arg: &str,
        rel_cursor: usize,
        dotted: bool,
    ) -> Vec<ReplCompletion> {
        let prefix = dotted_or_word_prefix(arg, rel_cursor, dotted);
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        if let Some((qual, member_prefix)) = split_qualified_prefix(prefix, dotted) {
            let resolved_mod = self.resolve_module_name(qual);
            if let Some(iface) = self.find_module_interface(&resolved_mod) {
                for exp in &iface.exports {
                    if exp.entity.namespace == Namespace::Type
                        && !is_internal_binding(&exp.entity.name)
                        && exp.entity.name.starts_with(member_prefix)
                        && seen.insert(exp.entity.name.clone())
                    {
                        out.push(self.export_completion(exp, &iface.module, "type"));
                    }
                }
            }
            return out;
        }
        for ((space, name), (_, source_mod)) in &self.scope.names {
            if *space != Space::Con || is_internal_binding(name) || !name.starts_with(prefix) {
                continue;
            }
            if let Some(iface) = self.find_module_interface(source_mod)
                && let Some(exp) = iface
                    .exports
                    .iter()
                    .find(|e| e.entity.name == *name && e.entity.namespace == Namespace::Type)
                && seen.insert(name.clone())
            {
                out.push(self.export_completion(exp, &iface.module, "type"));
            }
        }
        if let Some(prelude) = builtins().iter().find(|i| i.module == "Prelude") {
            for exp in &prelude.exports {
                if exp.entity.namespace == Namespace::Type
                    && exp.entity.name.starts_with(prefix)
                    && seen.insert(exp.entity.name.clone())
                {
                    out.push(self.export_completion(exp, &prelude.module, "type"));
                }
            }
        }
        out
    }

    pub(super) fn complete_module_names(
        &self,
        arg: &str,
        rel_cursor: usize,
    ) -> Vec<ReplCompletion> {
        let prefix = word_prefix(arg, rel_cursor);
        let mut names = BTreeSet::new();
        names.insert("Repl".to_owned());
        for iface in builtins() {
            if !iface.private && sees_module(self.selected_packages(), &iface.module) {
                names.insert(iface.module.clone());
            }
        }
        for (iface, _) in &self.extra_interfaces {
            if !iface.private {
                names.insert(self.import_path(&iface.module).into_owned());
            }
        }
        for (module, alias) in &self.scope.modules {
            names.insert(self.import_path(module).into_owned());
            if let Some(alias) = alias {
                names.insert(alias.clone());
            }
        }
        names
            .into_iter()
            .filter(|name| name.starts_with(prefix))
            .map(|label| {
                let documentation = self.module_doc_summary(&label);
                ReplCompletion {
                    label,
                    kind: "module",
                    detail: None,
                    documentation,
                }
            })
            .collect()
    }

    fn complete_symbol_names(
        &self,
        arg: &str,
        rel_cursor: usize,
        dotted: bool,
    ) -> Vec<ReplCompletion> {
        let prefix = dotted_or_word_prefix(arg, rel_cursor, dotted);
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        if let Some((qual, member_prefix)) = split_qualified_prefix(prefix, dotted) {
            let resolved_mod = self.resolve_module_name(qual);
            if let Some(iface) = self.find_module_interface(&resolved_mod) {
                for exp in &iface.exports {
                    if !is_internal_binding(&exp.entity.name)
                        && exp.entity.name.starts_with(member_prefix)
                        && seen.insert(exp.entity.name.clone())
                    {
                        out.push(self.export_completion(
                            exp,
                            &iface.module,
                            decl_completion_kind(exp.decl),
                        ));
                    }
                }
            }
            if let Some(super::ResolvedSymbol::Exports { entries, .. }) = self.resolve_symbol(qual)
            {
                for entry in entries {
                    if let Some(TypeDef {
                        form: Form::Service { operations, .. },
                        ..
                    }) = entry.export.definition.as_deref()
                    {
                        for op in operations {
                            if op.name.starts_with(member_prefix) && seen.insert(op.name.clone()) {
                                out.push(ReplCompletion {
                                    label: op.name.clone(),
                                    kind: "operation",
                                    detail: Some(show_signature(&op.ty)),
                                    documentation: None,
                                });
                            }
                        }
                    }
                }
            }
            return out;
        }
        for ((_, name), (_, source_mod)) in &self.scope.names {
            if !is_internal_binding(name) && name.starts_with(prefix) && seen.insert(name.clone()) {
                let item = self
                    .find_module_interface(source_mod)
                    .and_then(|iface| {
                        iface
                            .exports
                            .iter()
                            .find(|e| e.entity.name == *name)
                            .map(|exp| {
                                self.export_completion(
                                    exp,
                                    &iface.module,
                                    decl_completion_kind(exp.decl),
                                )
                            })
                    })
                    .unwrap_or_else(|| ReplCompletion {
                        label: name.clone(),
                        kind: "value",
                        detail: None,
                        documentation: None,
                    });
                out.push(item);
            }
        }
        for exp in self.project_open_exports() {
            if exp.entity.name.starts_with(prefix) && seen.insert(exp.entity.name.clone()) {
                out.push(self.export_completion(
                    exp,
                    &exp.entity.module,
                    decl_completion_kind(exp.decl),
                ));
            }
        }
        if let Some(prelude) = builtins().iter().find(|i| i.module == "Prelude") {
            for exp in &prelude.exports {
                if exp.entity.name.starts_with(prefix) && seen.insert(exp.entity.name.clone()) {
                    out.push(self.export_completion(
                        exp,
                        &prelude.module,
                        decl_completion_kind(exp.decl),
                    ));
                }
            }
        }
        for item in self.complete_module_names(arg, rel_cursor) {
            if seen.insert(item.label.clone()) {
                out.push(item);
            }
        }
        out
    }

    fn complete_list_names(
        &self,
        arg: &str,
        rel_cursor: usize,
        dotted: bool,
    ) -> Vec<ReplCompletion> {
        let prefix = dotted_or_word_prefix(arg, rel_cursor, dotted);
        let (namespace, member_prefix) = prefix.rsplit_once('.').unwrap_or(("", prefix));
        let qualified = if namespace.is_empty() {
            String::new()
        } else {
            format!("{namespace}.")
        };
        let mut items = self.complete_symbol_names(arg, rel_cursor, dotted);
        let mut seen: BTreeSet<_> = filled(items.iter().map(|item| item.label.clone()));
        for path in self.list_module_paths() {
            if let Some(label) = path.strip_prefix(&qualified)
                && label.starts_with(member_prefix)
                && !label.contains('.')
                && seen.insert(label.to_owned())
            {
                items.push(ReplCompletion {
                    label: label.to_owned(),
                    kind: "module",
                    detail: None,
                    documentation: self.module_doc_summary(&path),
                });
            }
        }
        items
    }

    fn export_completion(&self, exp: &Export, module: &str, kind: &'static str) -> ReplCompletion {
        let detail = exp
            .scheme
            .as_ref()
            .map(show_signature)
            .or_else(|| exp.definition.as_ref().map(|d| d.kind.to_string()));
        let documentation = self
            .lookup_item_doc(&exp.entity.module, &exp.entity.name)
            .or_else(|| self.lookup_item_doc(module, &exp.entity.name));
        ReplCompletion {
            label: exp.entity.name.clone(),
            kind,
            detail,
            documentation,
        }
    }

    pub(super) fn module_doc_summary(&self, module: &str) -> Option<String> {
        if module == "Repl" {
            return Some("current interactive REPL session".to_owned());
        }
        let resolved = self.resolve_module_name(module);
        let (_, text) = builtin_sources()
            .iter()
            .find(|(name, _)| *name == resolved)?;
        let comment = doc::module_comment(text)?;
        doc_first_line(&comment).map(str::to_owned)
    }
}

fn dotted_or_word_prefix(arg: &str, rel_cursor: usize, dotted: bool) -> &str {
    let end = if dotted && arg.as_bytes().get(rel_cursor) == Some(&b'.') {
        rel_cursor + 1
    } else {
        rel_cursor
    };
    word_prefix(arg, end)
}

fn split_qualified_prefix(prefix: &str, dotted: bool) -> Option<(&str, &str)> {
    if let Some((qual, member)) = prefix.rsplit_once('.') {
        return Some((qual, member));
    }
    if dotted && !prefix.is_empty() {
        return Some((prefix, ""));
    }
    None
}
