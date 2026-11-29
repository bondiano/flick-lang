//! Pending-phrase IDE queries (`complete`, `hover`, `signature_help`,
//! `semantic_tokens`) evaluated against the live [`Session`] environment.

mod complete;

use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};

use super::inspect::ResolvedSymbol;
use super::render::{Layout, Name, Space, starts_declaration};
use super::{ROOT, Session};

use crate::ide::{Help, Ide, TOKEN_TYPES};
use crate::iface::Decl;
use crate::project::{self, Analysis, Host};
use crate::resolve::{declarations, module_syntax};
use crate::source::{FileId, SourceMap, Span};
use crate::syntax::parse_repl_phrase;

pub use complete::ReplCompletion;

/// Token type legend for REPL semantic tokens: [`TOKEN_TYPES`] plus `"command"`.
pub const REPL_TOKEN_TYPES: [&str; 12] = [
    TOKEN_TYPES[0],
    TOKEN_TYPES[1],
    TOKEN_TYPES[2],
    TOKEN_TYPES[3],
    TOKEN_TYPES[4],
    TOKEN_TYPES[5],
    TOKEN_TYPES[6],
    TOKEN_TYPES[7],
    TOKEN_TYPES[8],
    TOKEN_TYPES[9],
    TOKEN_TYPES[10],
    "command",
];

pub(super) const EXPR_COMMANDS: &[&str] = &[":t", ":type", ":handle", ":provide", ":bg"];
pub(super) const TYPE_COMMANDS: &[&str] = &[":k", ":kind"];
pub(super) const SYMBOL_COMMANDS: &[&str] = &[":i", ":info", ":doc"];
pub(super) const MODULE_COMMANDS: &[&str] = &[":browse", ":b"];

/// Overlay [`Host`] serving all committed session phrase modules plus one
/// transient pending module.
struct OverlayFiles<'a> {
    committed: &'a BTreeMap<PathBuf, String>,
    pending_path: &'a Path,
    pending_text: &'a str,
}

impl Host for OverlayFiles<'_> {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if path == self.pending_path {
            Ok(self.pending_text.as_bytes().to_vec())
        } else if let Some(text) = self.committed.get(path) {
            Ok(text.as_bytes().to_vec())
        } else {
            Err(ErrorKind::NotFound.into())
        }
    }

    fn display(&self, path: &Path) -> String {
        path.strip_prefix(ROOT)
            .unwrap_or(path)
            .display()
            .to_string()
    }
}

pub(super) struct PendingAnalysis {
    pub(super) sources: SourceMap,
    pub(super) analysis: Analysis,
    pub(super) file: FileId,
    pub(super) layout: Layout,
}

pub(super) enum CommandSlice<'a> {
    /// Cursor is inside the `:cmd` token itself.
    Command { prefix: &'a str },
    /// Cursor is after `:cmd` whitespace inside its argument.
    Argument {
        cmd: &'a str,
        arg: &'a str,
        arg_start: usize,
    },
}

impl Session {
    /// Returns hover Markdown and UTF-8 byte range `(start, end)` inside the
    /// pending `input` at UTF-8 byte offset `at`.
    #[must_use]
    pub fn hover_pending(&self, input: &str, at: u32) -> Option<(String, (u32, u32))> {
        let cursor = (at as usize).min(input.len());
        if let Some(cmd_slice) = split_command_at(input, cursor) {
            return match cmd_slice {
                CommandSlice::Command { .. } => None,
                CommandSlice::Argument {
                    cmd,
                    arg,
                    arg_start,
                } => {
                    let rel = u32::try_from(cursor - arg_start).ok()?;
                    let shift = u32::try_from(arg_start).ok()?;
                    if EXPR_COMMANDS.contains(&cmd) {
                        let (text, (s, e)) = self.hover_flick(arg, rel, cmd == ":handle")?;
                        Some((text, (s + shift, e + shift)))
                    } else if TYPE_COMMANDS.contains(&cmd) {
                        let (text, (s, e)) = self.hover_type_expr(arg, rel)?;
                        Some((text, (s + shift, e + shift)))
                    } else {
                        None
                    }
                }
            };
        }
        self.hover_flick(input, at, false)
    }

    /// Returns signature help for the function call at UTF-8 byte offset `at`
    /// inside the pending `input`.
    #[must_use]
    pub fn signature_help_pending(&self, input: &str, at: u32) -> Option<Help> {
        let cursor = (at as usize).min(input.len());
        if let Some(cmd_slice) = split_command_at(input, cursor) {
            return match cmd_slice {
                CommandSlice::Argument {
                    cmd,
                    arg,
                    arg_start,
                } if EXPR_COMMANDS.contains(&cmd) => {
                    let rel = u32::try_from(cursor - arg_start).ok()?;
                    self.signature_help_flick(arg, rel, cmd == ":handle")
                }
                CommandSlice::Command { .. } | CommandSlice::Argument { .. } => None,
            };
        }
        self.signature_help_flick(input, at, false)
    }

    /// Returns sorted, non-overlapping semantic tokens `(byte_start, byte_end,
    /// token_type)` for the pending `input` against the live session environment,
    /// covering REPL `:` commands and `let!`.
    #[must_use]
    pub fn semantic_tokens_pending(&self, input: &str) -> Vec<(u32, u32, &'static str)> {
        let lead = input.len() - input.trim_start().len();
        if input[lead..].starts_with(':') {
            return self.semantic_tokens_command(input, lead);
        }
        self.semantic_tokens_flick(input, false)
    }

    fn hover_flick(
        &self,
        input: &str,
        at: u32,
        allow_handle_arms: bool,
    ) -> Option<(String, (u32, u32))> {
        let pending = self.analyze_pending_phrase(input, allow_handle_arms)?;
        let mod_at = pending.layout.to_module(at)?;
        let ide = Ide {
            analysis: &pending.analysis,
            sources: &pending.sources,
        };
        let (text, (start, end)) = ide.hover(pending.file, mod_at)?;
        let placed = pending
            .layout
            .place(Span::new(pending.file, start, end), FileId::new(0))?;
        Some((text, (placed.start, placed.end)))
    }

    fn hover_type_expr(&self, ty_src: &str, at: u32) -> Option<(String, (u32, u32))> {
        let pending = self.analyze_pending_type(ty_src)?;
        let mod_at = pending.layout.to_module(at)?;
        let ide = Ide {
            analysis: &pending.analysis,
            sources: &pending.sources,
        };
        let (text, (start, end)) = ide.hover(pending.file, mod_at)?;
        let placed = pending
            .layout
            .place(Span::new(pending.file, start, end), FileId::new(0))?;
        Some((text, (placed.start, placed.end)))
    }

    fn signature_help_flick(&self, input: &str, at: u32, allow_handle_arms: bool) -> Option<Help> {
        let pending = self.analyze_pending_phrase(input, allow_handle_arms)?;
        let mod_at = pending.layout.to_module(at)?;
        let ide = Ide {
            analysis: &pending.analysis,
            sources: &pending.sources,
        };
        ide.signature_help(pending.file, mod_at)
    }

    fn semantic_tokens_command(&self, input: &str, lead: usize) -> Vec<(u32, u32, &'static str)> {
        let after_lead = &input[lead..];
        let cmd_len = after_lead
            .find(char::is_whitespace)
            .unwrap_or(after_lead.len());
        let cmd_end = lead + cmd_len;
        let cmd = &input[lead..cmd_end];
        let mut out = vec![(
            u32::try_from(lead).unwrap_or(0),
            u32::try_from(cmd_end).unwrap_or(0),
            "command",
        )];
        if cmd_end >= input.len() {
            return out;
        }
        let rest_raw = &input[cmd_end..];
        let gap = rest_raw.len() - rest_raw.trim_start().len();
        let arg_start = cmd_end + gap;
        let arg = &input[arg_start..];
        if arg.trim().is_empty() {
            return out;
        }
        let shift = u32::try_from(arg_start).unwrap_or(0);
        if EXPR_COMMANDS.contains(&cmd) {
            for (s, e, kind) in self.semantic_tokens_flick(arg, cmd == ":handle") {
                out.push((s + shift, e + shift, kind));
            }
        } else if TYPE_COMMANDS.contains(&cmd) {
            if let Some(pending) = self.analyze_pending_type(arg) {
                out.extend(
                    collect_placed_tokens(&pending)
                        .into_iter()
                        .map(|(s, e, kind)| (s + shift, e + shift, kind)),
                );
            }
        } else if SYMBOL_COMMANDS.contains(&cmd) || MODULE_COMMANDS.contains(&cmd) {
            let trimmed = arg.trim_end();
            let end = arg_start + trimmed.len();
            if let Some(kind) = self.classify_symbol_token(trimmed) {
                out.push((shift, u32::try_from(end).unwrap_or(shift), kind));
            }
        }
        out.sort_by_key(|&(s, e, _)| (s, e));
        out
    }

    fn semantic_tokens_flick(
        &self,
        input: &str,
        allow_handle_arms: bool,
    ) -> Vec<(u32, u32, &'static str)> {
        let let_bang_span = leading_let_bang_span(input);
        let mut out = Vec::new();
        if let Some((start, end)) = let_bang_span {
            out.push((start, end, "keyword"));
        }
        if let Some(pending) = self.analyze_pending_phrase(input, allow_handle_arms) {
            for (s, e, kind) in collect_placed_tokens(&pending) {
                if let Some((lb_s, lb_e)) = let_bang_span
                    && s < lb_e
                    && lb_s < e
                {
                    continue;
                }
                out.push((s, e, kind));
            }
        }
        out.sort_by_key(|&(s, e, _)| (s, e));
        out.dedup_by(|a, b| a.0 == b.0 && a.1 == b.1);
        out
    }

    fn classify_symbol_token(&self, query: &str) -> Option<&'static str> {
        if let Some(resolved) = self.resolve_symbol(query) {
            return Some(match resolved {
                ResolvedSymbol::Operation { .. } => "method",
                ResolvedSymbol::Exports { entries, .. } => match entries.first()?.export.decl {
                    Decl::Constructor => "enumMember",
                    Decl::Method => "method",
                    Decl::Let | Decl::Foreign | Decl::Blocked => "function",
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
                },
            });
        }
        let mod_name = self.resolve_module_name(query);
        if self.find_module_interface(&mod_name).is_some() {
            return Some("namespace");
        }
        None
    }

    pub(super) fn analyze_pending_phrase(
        &self,
        input: &str,
        allow_handle_arms: bool,
    ) -> Option<PendingAnalysis> {
        let module = "Repl.Pending";
        let pending_path = PathBuf::from(format!("{ROOT}/Repl/Pending.fl"));
        let trimmed = input.trim_start();
        let (normalized, is_decl) = if allow_handle_arms && trimmed.starts_with('|') {
            (input.to_owned(), false)
        } else if leading_let_bang_span(input).is_some() {
            (normalize_let_bang(input), true)
        } else {
            let temp_file = FileId::new(0);
            let is_decl = starts_declaration(input, temp_file);
            (input.to_owned(), is_decl)
        };

        let mut own: BTreeSet<Name> = BTreeSet::new();
        let mut again: Vec<String> = Vec::new();
        if is_decl {
            let temp_file = FileId::new(0);
            let parsed = parse_repl_phrase(&normalized, temp_file);
            let syntax = module_syntax(&parsed.tree, &normalized, temp_file);
            again.extend(syntax.imports.into_iter().map(|i| i.module));
            for d in declarations(&parsed.tree, &normalized, temp_file) {
                own.insert((Space::of(d.namespace), d.name));
            }
        } else {
            own.insert((Space::Value, "it".to_owned()));
        }

        let earlier: Vec<String> = self.phrases.iter().map(|p| p.module.clone()).collect();
        let head = format!(
            "module {module} exposing (..)\n{}",
            self.scope.imports(&earlier, &own, &again)
        );
        let previous_it = self
            .scope
            .names
            .get(&(Space::Value, "it".to_owned()))
            .map(|(_, m)| m.clone());
        let layout = if allow_handle_arms && trimmed.starts_with('|') {
            Layout::handle_arms(&head, "__repl_handler", &normalized)
        } else if is_decl {
            Layout::declarations(&head, &normalized)
        } else {
            Layout::pending_expression(&head, &normalized, previous_it.as_deref())
        };

        self.run_pending_analysis(&pending_path, layout)
    }

    fn analyze_pending_type(&self, ty_src: &str) -> Option<PendingAnalysis> {
        let module = "Repl.Pending";
        let pending_path = PathBuf::from(format!("{ROOT}/Repl/Pending.fl"));
        let head = self.command_head(module, &BTreeSet::new());
        let mut layout = Layout::default();
        layout.generated(&head);
        layout.generated("type __ReplKind = __ReplWrap (");
        layout.input(ty_src, 0);
        layout.generated(")\n");
        self.run_pending_analysis(&pending_path, layout)
    }

    fn run_pending_analysis(&self, pending_path: &Path, layout: Layout) -> Option<PendingAnalysis> {
        let host = OverlayFiles {
            committed: &self.files,
            pending_path,
            pending_text: &layout.text,
        };
        let mut sources = SourceMap::default();
        let roots = [pending_path.to_path_buf()];
        let analysis = project::analyze(&host, &mut sources, Some(&self.project), &roots);
        let file = analysis
            .modules
            .iter()
            .find(|m| m.path == pending_path)
            .map(|m| m.file)?;
        Some(PendingAnalysis {
            sources,
            analysis,
            file,
            layout,
        })
    }
}

fn collect_placed_tokens(pending: &PendingAnalysis) -> Vec<(u32, u32, &'static str)> {
    let ide = Ide {
        analysis: &pending.analysis,
        sources: &pending.sources,
    };
    ide.semantic_tokens(pending.file)
        .into_iter()
        .filter_map(|(start, end, kind)| {
            let placed = pending
                .layout
                .place(Span::new(pending.file, start, end), FileId::new(0))?;
            if placed.start >= placed.end {
                return None;
            }
            let name = TOKEN_TYPES
                .get(kind as usize)
                .copied()
                .unwrap_or("variable");
            Some((placed.start, placed.end, name))
        })
        .collect()
}

fn leading_let_bang_span(input: &str) -> Option<(u32, u32)> {
    let lead = input.len() - input.trim_start().len();
    let rest = &input[lead..];
    if rest.starts_with("let!") {
        let after = rest.as_bytes().get(4).copied();
        if after.is_none_or(|b| !b.is_ascii_alphanumeric() && b != b'_') {
            return Some((u32::try_from(lead).ok()?, u32::try_from(lead + 4).ok()?));
        }
    }
    None
}

fn normalize_let_bang(input: &str) -> String {
    let lead = input.len() - input.trim_start().len();
    let mut out = String::with_capacity(input.len());
    out.push_str(&input[..lead]);
    out.push_str("let ");
    out.push_str(&input[lead + 4..]);
    out
}

pub(super) fn split_command_at(input: &str, cursor: usize) -> Option<CommandSlice<'_>> {
    let lead = input.len() - input.trim_start().len();
    if !input[lead..].starts_with(':') {
        return None;
    }
    let after_lead = &input[lead..];
    let cmd_len = after_lead
        .find(char::is_whitespace)
        .unwrap_or(after_lead.len());
    let cmd_end = lead + cmd_len;
    if cursor <= cmd_end {
        let end = cursor.max(lead);
        return Some(CommandSlice::Command {
            prefix: &input[lead..end],
        });
    }
    let rest_raw = &input[cmd_end..];
    let gap = rest_raw.len() - rest_raw.trim_start().len();
    let arg_start = (cmd_end + gap).min(cursor);
    Some(CommandSlice::Argument {
        cmd: &input[lead..cmd_end],
        arg: &input[arg_start..],
        arg_start,
    })
}
