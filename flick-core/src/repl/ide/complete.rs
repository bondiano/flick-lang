//! Completion queries over a pending REPL phrase against the live [`Session`].

use std::collections::{BTreeSet, HashMap};
use std::sync::OnceLock;

use super::command_catalog::complete_commands;
use super::{CommandSlice, clamp_char_boundary, split_command_at};
use crate::doc;
use crate::ide::{CompletionKind, Ide};
use crate::iface::Decl;
use crate::repl::Session;
use crate::repl::let_bang::is_internal_binding;
use crate::source::FileId;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::lex;
use crate::types::{builtin_sources, builtins, sees_module};
use crate::world::PerWorld;

/// Sort group for `auto_imports` in `crate::ide::enrich` (`ELSEWHERE = 4`,
/// `MISFIT = 5`), excluded from unqualified REPL completions so unimported
/// names do not shadow or clutter in-scope candidates.
const AUTO_IMPORT_MOD: u8 = 5;
const AUTO_IMPORT_GROUP: u8 = 4;

/// One completion item for a pending REPL phrase.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplCompletion {
    pub label: String,
    pub kind: &'static str,
    pub detail: Option<String>,
    pub documentation: Option<String>,
}

impl Session {
    /// Completes identifiers, fields, earlier phrase declarations, `let!`, or
    /// REPL `:` commands at UTF-8 byte offset `at` in the pending `input`.
    #[must_use]
    pub fn complete_pending(&self, input: &str, at: u32, dotted: bool) -> Vec<ReplCompletion> {
        let cursor = clamp_char_boundary(input, at as usize);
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

        let clamped_at = u32::try_from(cursor).unwrap_or(u32::MAX);
        let mut items = self.complete_flick_phrase(input, clamped_at, dotted, false);
        if !dotted && at_phrase_start(input, cursor) {
            items.push(ReplCompletion {
                label: "let!".to_owned(),
                kind: "keyword",
                detail: Some("bind the awaited result of an effectful expression".to_owned()),
                documentation: None,
            });
        }
        items
    }

    pub(super) fn complete_flick_phrase(
        &self,
        input: &str,
        at: u32,
        dotted: bool,
        allow_handle_arms: bool,
    ) -> Vec<ReplCompletion> {
        let Some(pending) = self.analyze_pending_phrase(input, allow_handle_arms) else {
            return Vec::new();
        };
        let Some(mod_at) = pending.layout.to_module(at) else {
            return Vec::new();
        };
        let ide = Ide {
            analysis: &pending.analysis,
            sources: &pending.sources,
        };
        let has_prev_it = self.value("it").is_some();
        let mut ranked: Vec<(u8, ReplCompletion)> = ide
            .complete_in_scope(pending.file, mod_at, dotted)
            .into_iter()
            .filter(|c| !is_internal_binding(&c.label))
            .filter(|c| {
                dotted || (c.edits.is_empty() && c.sort % AUTO_IMPORT_MOD != AUTO_IMPORT_GROUP)
            })
            .filter(|c| {
                !(c.kind == CompletionKind::Module && self.is_synthetic_phrase_module(&c.label))
            })
            .filter(|c| dotted || has_prev_it || c.label != "it")
            .map(|c| {
                let documentation = c
                    .documentation
                    .as_deref()
                    .and_then(doc_first_line)
                    .map(str::to_owned)
                    .or_else(|| {
                        c.module
                            .as_deref()
                            .and_then(|m| self.lookup_item_doc(m, &c.label))
                    });
                (
                    c.sort,
                    ReplCompletion {
                        label: c.label,
                        kind: completion_kind_str(c.kind),
                        detail: c.detail,
                        documentation,
                    },
                )
            })
            .collect();

        ranked.sort_by(|(sa, a), (sb, b)| sa.cmp(sb).then_with(|| a.label.cmp(&b.label)));
        let mut seen = BTreeSet::new();
        let mut out = Vec::with_capacity(ranked.len());
        for (_, item) in ranked {
            if seen.insert(item.label.clone()) {
                out.push(item);
            }
        }

        if !dotted {
            self.append_visible_modules(&mut out, &mut seen);
        }
        out
    }

    fn append_visible_modules(&self, out: &mut Vec<ReplCompletion>, seen: &mut BTreeSet<String>) {
        let mut modules = BTreeSet::new();
        for iface in builtins() {
            if !iface.private
                && !iface.module.contains('.')
                && !matches!(iface.module.as_str(), "Prelude" | "Instances")
                && sees_module(self.selected_packages(), &iface.module)
            {
                modules.insert(iface.module.clone());
            }
        }
        for (iface, _) in &self.extra_interfaces {
            if !iface.private {
                modules.insert(self.import_path(&iface.module).into_owned());
            }
        }
        for (module, alias) in &self.scope.modules {
            modules.insert(self.import_path(module).into_owned());
            if let Some(alias) = alias {
                modules.insert(alias.clone());
            }
        }
        for module in modules {
            if seen.insert(module.clone()) {
                let documentation = self.module_doc_summary(&module);
                out.push(ReplCompletion {
                    label: module,
                    kind: "module",
                    detail: None,
                    documentation,
                });
            }
        }
    }

    fn is_synthetic_phrase_module(&self, name: &str) -> bool {
        let Some(rest) = name.strip_prefix('P') else {
            return false;
        };
        if rest.is_empty() || !rest.bytes().all(|b| b.is_ascii_digit()) {
            return false;
        }
        !self
            .scope
            .modules
            .values()
            .any(|alias| alias.as_deref() == Some(name))
    }

    pub(super) fn lookup_item_doc(&self, module: &str, name: &str) -> Option<String> {
        if let Some(iface) = self.find_module_interface(module)
            && let Some(comment) = iface.docs.get(name)
            && let Some(first) = doc_first_line(comment)
        {
            return Some(first.to_owned());
        }
        let comment = builtin_comments(module)?.get(name)?;
        doc_first_line(comment).map(str::to_owned)
    }
}

// A missing doc on each prelude name used to parse the whole source again.
// Only built-in sources are immutable within a world. Session docs above
// must still follow shadowing and reloads.
fn builtin_comments(module: &str) -> Option<&'static HashMap<String, String>> {
    struct Source {
        text: &'static str,
        comments: OnceLock<HashMap<String, String>>,
    }
    static SOURCES: PerWorld<HashMap<&'static str, Source>> = PerWorld::new();
    let sources = SOURCES.get_or_init(|| {
        let mut sources = HashMap::new();
        for &(name, text) in builtin_sources() {
            sources.entry(name).or_insert_with(|| Source {
                text,
                comments: OnceLock::new(),
            });
        }
        sources
    });
    let source = sources.get(module)?;
    Some(source.comments.get_or_init(|| doc::comments(source.text)))
}

/// Extracts the first non-empty summary line from a Markdown doc comment.
#[must_use]
pub fn doc_first_line(doc_text: &str) -> Option<&str> {
    doc_text
        .lines()
        .map(str::trim)
        .find(|line| !line.is_empty() && !line.starts_with("```"))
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

pub(super) fn word_prefix(text: &str, cursor: usize) -> &str {
    let clamped = clamp_char_boundary(text, cursor);
    let before = &text[..clamped];
    let start = before
        .char_indices()
        .rev()
        .find(|&(_, c)| !c.is_alphanumeric() && c != '_' && c != '.' && c != '-')
        .map_or(0, |(i, c)| i + c.len_utf8());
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

pub(super) fn decl_completion_kind(decl: Decl) -> &'static str {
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
        | Decl::TypeLet
        | Decl::ModuleType => "type",
    }
}
