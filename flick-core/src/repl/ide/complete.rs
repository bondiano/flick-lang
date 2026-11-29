//! Completion queries over a pending REPL phrase against the live [`Session`].

use std::collections::BTreeSet;

use super::{
    CommandSlice, EXPR_COMMANDS, MODULE_COMMANDS, SYMBOL_COMMANDS, TYPE_COMMANDS, split_command_at,
};
use crate::ide::{CompletionKind, Ide};
use crate::iface::{Decl, Namespace};
use crate::repl::Session;
use crate::repl::let_bang::is_internal_binding;
use crate::repl::render::Space;
use crate::source::FileId;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::lex;
use crate::types::builtins;

/// REPL `:` command catalog for completion.
const REPL_COMMANDS: &[(&str, &str)] = &[
    (
        ":t",
        "print the type of an expression without evaluating it",
    ),
    (
        ":type",
        "print the type of an expression without evaluating it",
    ),
    (":k", "print the kind of a type expression"),
    (":kind", "print the kind of a type expression"),
    (
        ":i",
        "inspect a name, its definition, and instances in scope",
    ),
    (
        ":info",
        "inspect a name, its definition, and instances in scope",
    ),
    (
        ":browse",
        "list exports of a module (or the current session)",
    ),
    (":b", "list exports of a module (or the current session)"),
    (":doc", "render documentation for a name or module"),
    (":fix", "preview safe fixes for the last failed phrase"),
    (
        ":fix!",
        "apply safe fixes for the last failed phrase immediately",
    ),
    (":handle", "install a session-wide effect handler"),
    (":provide", "install a session-wide service layer"),
    (":bg", "run a task in the background"),
    (":jobs", "list background jobs"),
    (":kill", "stop a background job with finalization"),
    (
        ":backend",
        "show or switch the active REPL execution backend",
    ),
    (
        ":reset",
        "clear all committed phrases and reset the session",
    ),
    (":drop", "drop the last committed phrase"),
    (":help", "show available REPL commands"),
    (":h", "show available REPL commands"),
    (":quit", "exit the REPL"),
    (":q", "exit the REPL"),
];

/// One completion item for a pending REPL phrase.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplCompletion {
    pub label: String,
    pub kind: &'static str,
    pub detail: Option<String>,
}

impl Session {
    /// Completes identifiers, fields, earlier phrase declarations, `let!`, or
    /// REPL `:` commands at UTF-8 byte offset `at` in the pending `input`.
    #[must_use]
    pub fn complete_pending(&self, input: &str, at: u32, dotted: bool) -> Vec<ReplCompletion> {
        let cursor = (at as usize).min(input.len());
        if let Some(cmd_slice) = split_command_at(input, cursor) {
            return match cmd_slice {
                CommandSlice::Command { prefix } => complete_commands(prefix),
                CommandSlice::Argument {
                    cmd,
                    arg,
                    arg_start,
                } => self.complete_command_arg(cmd, arg, cursor - arg_start, dotted),
            };
        }

        let mut items = self.complete_flick_phrase(input, at, dotted);
        if !dotted && at_phrase_start(input, cursor) {
            items.push(ReplCompletion {
                label: "let!".to_owned(),
                kind: "keyword",
                detail: Some("bind the awaited result of an effectful expression".to_owned()),
            });
        }
        items
    }

    fn complete_command_arg(
        &self,
        cmd: &str,
        arg: &str,
        rel_cursor: usize,
        dotted: bool,
    ) -> Vec<ReplCompletion> {
        let rel = u32::try_from(rel_cursor).unwrap_or(u32::MAX);
        if EXPR_COMMANDS.contains(&cmd) {
            return self.complete_flick_phrase(arg, rel, dotted);
        }
        if TYPE_COMMANDS.contains(&cmd) {
            return self.complete_type_names(arg, rel_cursor);
        }
        if MODULE_COMMANDS.contains(&cmd) {
            return self.complete_module_names(arg, rel_cursor);
        }
        if SYMBOL_COMMANDS.contains(&cmd) {
            return self.complete_symbol_names(arg, rel_cursor);
        }
        if cmd == ":backend" {
            return ["vm", "js"]
                .into_iter()
                .map(|name| ReplCompletion {
                    label: name.to_owned(),
                    kind: "keyword",
                    detail: Some(format!("switch REPL engine to {name}")),
                })
                .collect();
        }
        Vec::new()
    }

    fn complete_flick_phrase(&self, input: &str, at: u32, dotted: bool) -> Vec<ReplCompletion> {
        let Some(pending) = self.analyze_pending_phrase(input, false) else {
            return Vec::new();
        };
        let Some(mod_at) = pending.layout.to_module(at) else {
            return Vec::new();
        };
        let ide = Ide {
            analysis: &pending.analysis,
            sources: &pending.sources,
        };
        ide.complete(pending.file, mod_at, dotted)
            .into_iter()
            .filter(|c| !is_internal_binding(&c.label))
            .map(|c| ReplCompletion {
                label: c.label,
                kind: completion_kind_str(c.kind),
                detail: c.detail,
            })
            .collect()
    }

    fn complete_type_names(&self, arg: &str, rel_cursor: usize) -> Vec<ReplCompletion> {
        let prefix = word_prefix(arg, rel_cursor);
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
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
                out.push(ReplCompletion {
                    label: name.clone(),
                    kind: "type",
                    detail: exp.definition.as_ref().map(|d| d.kind.to_string()),
                });
            }
        }
        if let Some(prelude) = builtins().iter().find(|i| i.module == "Prelude") {
            for exp in &prelude.exports {
                if exp.entity.namespace == Namespace::Type
                    && exp.entity.name.starts_with(prefix)
                    && seen.insert(exp.entity.name.clone())
                {
                    out.push(ReplCompletion {
                        label: exp.entity.name.clone(),
                        kind: "type",
                        detail: exp.definition.as_ref().map(|d| d.kind.to_string()),
                    });
                }
            }
        }
        out
    }

    fn complete_module_names(&self, arg: &str, rel_cursor: usize) -> Vec<ReplCompletion> {
        let prefix = word_prefix(arg, rel_cursor);
        let mut names = BTreeSet::new();
        names.insert("Repl".to_owned());
        for iface in builtins() {
            if !iface.private {
                names.insert(iface.module.clone());
            }
        }
        for (module, alias) in &self.scope.modules {
            names.insert(module.clone());
            if let Some(alias) = alias {
                names.insert(alias.clone());
            }
        }
        names
            .into_iter()
            .filter(|name| name.starts_with(prefix))
            .map(|label| ReplCompletion {
                label,
                kind: "module",
                detail: None,
            })
            .collect()
    }

    fn complete_symbol_names(&self, arg: &str, rel_cursor: usize) -> Vec<ReplCompletion> {
        let prefix = word_prefix(arg, rel_cursor);
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        if let Some((qual, member_prefix)) = prefix.rsplit_once('.') {
            let resolved_mod = self.resolve_module_name(qual);
            if let Some(iface) = self.find_module_interface(&resolved_mod) {
                for exp in &iface.exports {
                    if !is_internal_binding(&exp.entity.name)
                        && exp.entity.name.starts_with(member_prefix)
                        && seen.insert(exp.entity.name.clone())
                    {
                        out.push(ReplCompletion {
                            label: exp.entity.name.clone(),
                            kind: decl_completion_kind(exp.decl),
                            detail: None,
                        });
                    }
                }
            }
            return out;
        }
        for ((_, name), (_, source_mod)) in &self.scope.names {
            if !is_internal_binding(name) && name.starts_with(prefix) && seen.insert(name.clone()) {
                let kind = self
                    .find_module_interface(source_mod)
                    .and_then(|i| i.exports.iter().find(|e| e.entity.name == *name))
                    .map_or("value", |e| decl_completion_kind(e.decl));
                out.push(ReplCompletion {
                    label: name.clone(),
                    kind,
                    detail: None,
                });
            }
        }
        if let Some(prelude) = builtins().iter().find(|i| i.module == "Prelude") {
            for exp in &prelude.exports {
                if exp.entity.name.starts_with(prefix) && seen.insert(exp.entity.name.clone()) {
                    out.push(ReplCompletion {
                        label: exp.entity.name.clone(),
                        kind: decl_completion_kind(exp.decl),
                        detail: None,
                    });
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
}

fn complete_commands(prefix: &str) -> Vec<ReplCompletion> {
    REPL_COMMANDS
        .iter()
        .filter(|&&(cmd, _)| cmd.starts_with(prefix))
        .map(|&(cmd, detail)| ReplCompletion {
            label: cmd.to_owned(),
            kind: "command",
            detail: Some(detail.to_owned()),
        })
        .collect()
}

fn at_phrase_start(input: &str, cursor: usize) -> bool {
    let before = &input[..cursor];
    let (tokens, _) = lex(before, FileId::new(0));
    let non_trivia: Vec<_> = tokens
        .into_iter()
        .filter(|t| !t.kind.is_trivia() && t.kind != K::Eof)
        .collect();
    match non_trivia.as_slice() {
        [] => true,
        [only] => only.end as usize == cursor && matches!(only.kind, K::Ident | K::LetKw),
        _ => false,
    }
}

fn word_prefix(text: &str, cursor: usize) -> &str {
    let clamped = cursor.min(text.len());
    let before = &text[..clamped];
    let start = before
        .rfind(|c: char| !c.is_alphanumeric() && c != '_' && c != '.')
        .map_or(0, |i| i + 1);
    &before[start..]
}

fn completion_kind_str(kind: CompletionKind) -> &'static str {
    match kind {
        CompletionKind::Local => "local",
        CompletionKind::Value => "value",
        CompletionKind::Constructor => "constructor",
        CompletionKind::Type => "type",
        CompletionKind::Module => "module",
        CompletionKind::Field => "field",
        CompletionKind::Operation => "operation",
        CompletionKind::Keyword => "keyword",
    }
}

fn decl_completion_kind(decl: Decl) -> &'static str {
    match decl {
        Decl::Constructor => "constructor",
        Decl::Method => "operation",
        Decl::Let | Decl::Foreign | Decl::Blocked => "value",
        Decl::Adt
        | Decl::Alias
        | Decl::Opaque
        | Decl::Abstract
        | Decl::Error
        | Decl::Class
        | Decl::Service
        | Decl::Kind
        | Decl::KindMember
        | Decl::ModuleType => "type",
    }
}
