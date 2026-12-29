//! Layout edits work on lexer tokens, including when a phrase is incomplete.
//! The editor's insertion points and the lexer both count UTF-8 bytes.

use std::iter::{once, repeat_n};

use flick_core::source::FileId;
use flick_core::syntax::kind::SyntaxKind as K;
use flick_core::syntax::lexer::{RawToken, lex};
use reedline::{EditCommand, ReedlineEvent};

use super::highlighter::EditorSnapshot;
use super::validator::continuation_indent;

const STEP: usize = 2;

fn closing(kind: K) -> Option<K> {
    match kind {
        K::LParen => Some(K::RParen),
        K::LBracket => Some(K::RBracket),
        K::LBrace => Some(K::RBrace),
        _ => None,
    }
}

/// Prefer the delimiter under the caret, falling back to the one just typed.
pub(super) fn bracket_pair(line: &str, cursor: usize) -> Option<(usize, usize)> {
    let is_bracket = |idx| {
        matches!(
            line.as_bytes().get(idx),
            Some(b'(' | b')' | b'[' | b']' | b'{' | b'}')
        )
    };
    let at = if is_bracket(cursor) {
        cursor
    } else {
        cursor.checked_sub(1).filter(|&i| is_bracket(i))?
    };
    let mut stack = Vec::new();
    for token in lex(line, FileId::new(0)).0 {
        let start = token.start as usize;
        if let Some(close) = closing(token.kind) {
            stack.push((close, start));
        } else if token.kind.is_closer() {
            if let Some((expected, open)) = stack.pop()
                && expected == token.kind
            {
                if at == open || at == start {
                    return Some((open, start));
                }
            } else {
                stack.clear();
            }
        }
    }
    None
}

pub(super) fn layout_event(
    event: &ReedlineEvent,
    snapshot: &EditorSnapshot,
) -> Option<ReedlineEvent> {
    match event {
        ReedlineEvent::ExecuteHostCommand(cmd) if cmd == "reindent" => {
            let buffer = snapshot.lock().ok()?;
            Some(reindent_event(&buffer.0, buffer.1))
        }
        ReedlineEvent::UntilFound(options)
            if matches!(
                options.as_slice(),
                [ReedlineEvent::Menu(_), ReedlineEvent::MenuNext]
            ) =>
        {
            tab(snapshot, false)
        }
        ReedlineEvent::MenuPrevious => tab(snapshot, true),
        // Reedline can parse several keystrokes or a paste and Alt-Q before
        // painting again. Keep inserted text visible until that authoritative repaint.
        ReedlineEvent::Edit(commands) => {
            let (input, at) = &mut *snapshot.lock().ok()?;
            if !input.is_char_boundary(*at) {
                return None;
            }
            match commands.as_slice() {
                [EditCommand::InsertString(text)] => {
                    input.insert_str(*at, text);
                    *at += text.len();
                }
                [EditCommand::InsertChar(ch)] => {
                    input.insert(*at, *ch);
                    *at += ch.len_utf8();
                    if matches!(ch, 'e' | '}' | '|') {
                        return dedent(input, at, *ch);
                    }
                }
                _ => {}
            }
            None
        }
        _ => None,
    }
}

fn tab(snapshot: &EditorSnapshot, backward: bool) -> Option<ReedlineEvent> {
    let (input, at) = &mut *snapshot.lock().ok()?;
    let prefix = input.get(..*at)?.rsplit('\n').next()?;
    if !prefix.trim_matches([' ', '\t']).is_empty() {
        return None;
    }
    let (menu, commands) = if backward {
        let width = if prefix.ends_with("  ") {
            STEP
        } else {
            prefix.len().min(1)
        };
        input.drain(*at - width..*at);
        *at -= width;
        (
            ReedlineEvent::MenuPrevious,
            vec![EditCommand::Backspace; width],
        )
    } else {
        let indent = " ".repeat(STEP);
        input.insert_str(*at, &indent);
        *at += STEP;
        (
            ReedlineEvent::MenuNext,
            vec![EditCommand::InsertString(indent)],
        )
    };
    Some(ReedlineEvent::UntilFound(vec![
        menu,
        ReedlineEvent::Edit(commands),
    ]))
}

#[derive(Default)]
struct Layout {
    next: usize,
    braces: Vec<(K, usize)>,
    conditions: Vec<usize>,
    arms: Vec<usize>,
}

impl Layout {
    fn anchor(&self, first: K) -> Option<usize> {
        match first {
            K::ElseKw => self.conditions.last().copied(),
            K::Pipe => self.arms.last().copied(),
            close if close.is_closer() => self
                .braces
                .last()
                .filter(|(expected, _)| *expected == close)
                .map(|(_, indent)| *indent),
            _ => None,
        }
    }

    fn observe(&mut self, input: &str, tokens: &[RawToken], indent: usize) {
        let mut code = tokens.iter().filter(|t| !t.kind.is_trivia());
        let Some(first) = code.next() else { return };
        let mut last = first;
        for token in once(first).chain(code) {
            last = token;
            let kind = token.kind;
            if let Some(close) = closing(kind) {
                self.braces.push((close, indent));
            } else if kind.is_closer() {
                self.braces.pop();
                self.arms.retain(|&col| col <= indent);
            } else if kind == K::IfKw {
                self.conditions.push(indent);
            } else if kind == K::ElseKw {
                self.conditions.pop();
            }
        }
        let line = &input[first.start as usize..last.end as usize];
        self.next = if line.contains('\n') {
            indent
        } else {
            indent + continuation_indent(line, line.len()).len()
        };
        match last.kind {
            K::WithKw => {
                let col = if first.kind == K::LetKw {
                    indent + STEP
                } else {
                    indent
                };
                self.arms.push(col);
            }
            K::FunKw | K::Backslash => {
                self.next = indent + STEP;
                self.arms.push(self.next);
            }
            _ => {}
        }
    }
}

/// Skip the interior of a multi-line token and comments. Each token belongs
/// to the line containing its start, including a string spanning several lines.
fn walk(input: &str, mut visit: impl FnMut(usize, &str, &[RawToken])) {
    let (tokens, _) = lex(input, FileId::new(0));
    let mut remaining = tokens.as_slice();
    let mut start = 0;
    for line in input.split_inclusive('\n') {
        let end = start + line.len();
        let n = remaining.partition_point(|t| (t.start as usize) < end);
        let (here, rest) = remaining.split_at(n);
        visit(start, line, here);
        remaining = rest;
        start = end;
    }
}

fn indent_len(line: &str) -> usize {
    line.len() - line.trim_start_matches([' ', '\t']).len()
}

fn reindent(input: &str, cursor: usize) -> (String, usize) {
    let mut layout = Layout::default();
    let mut output = String::with_capacity(input.len());
    let mut mapped = cursor;
    // Keep exits from layout blocks. The original columns distinguish, for
    // example, a sibling let from a declaration inside the preceding body.
    let mut levels: Vec<(usize, usize)> = Vec::new();
    walk(input, |start, line, tokens| {
        let old = indent_len(line);
        let first = tokens.iter().find(|t| !t.kind.is_trivia());
        let Some(token) = first.filter(|t| t.start as usize == start + old) else {
            output.push_str(line);
            return;
        };
        let mut next = layout.next;
        if let Some(&(prev, col)) = levels.last()
            && old < prev
            && next <= col
        {
            while levels.last().is_some_and(|&(n, _)| n > old) {
                levels.pop();
            }
            if let Some(&(n, new)) = levels.last()
                && n == old
                && layout.braces.last().is_none_or(|&(_, open)| new > open)
            {
                next = new;
                if token.kind == K::Pipe && layout.arms.contains(&new) {
                    layout.arms.retain(|&arm| arm <= new);
                }
            }
        }
        let indent = layout.anchor(token.kind).unwrap_or(next);
        if levels.last().is_some_and(|&(n, _)| n == old) {
            levels.pop();
        }
        levels.push((old, indent));
        if cursor > start {
            mapped = mapped - old.min(cursor - start)
                + if cursor < start + old {
                    indent.min(cursor - start)
                } else {
                    indent
                };
        }
        output.extend(repeat_n(' ', indent));
        output.push_str(&line[old..]);
        layout.observe(input, tokens, indent);
    });
    (output, mapped)
}

fn reindent_event(input: &str, cursor: usize) -> ReedlineEvent {
    let (text, position) = reindent(input, cursor);
    if text == input {
        return ReedlineEvent::None;
    }
    ReedlineEvent::Edit(vec![
        EditCommand::SelectAll,
        EditCommand::InsertString(text),
        EditCommand::MoveToPosition {
            position,
            select: false,
        },
    ])
}

/// Only remove excess indentation. Never replace a manually outdented line,
/// a pipe in an expression, or punctuation inside a string or comment.
fn dedent(input: &mut String, at: &mut usize, ch: char) -> Option<ReedlineEvent> {
    let line = input[..*at].rsplit('\n').next()?;
    let old = indent_len(line);
    if old == 0 || !matches!(&line[old..], "else" | "|" | "}") {
        return None;
    }
    let line_start = *at - line.len();
    let mut layout = Layout::default();
    let mut anchor = None;
    let end = input[*at..].find('\n').map_or(input.len(), |n| *at + n);
    walk(&input[..end], |start, text, tokens| {
        if start == line_start {
            anchor = tokens
                .iter()
                .find(|t| t.start as usize == start + old)
                .and_then(|token| layout.anchor(token.kind));
        } else {
            layout.observe(input, tokens, indent_len(text));
        }
    });
    let target = anchor.filter(|&col| col < old)?;
    let removed = old - target;
    input.drain(line_start..line_start + removed);
    *at -= removed;
    Some(ReedlineEvent::Edit(vec![
        EditCommand::InsertChar(ch),
        EditCommand::MoveToLineStart { select: false },
        EditCommand::ReplaceChars(removed, String::new()),
        EditCommand::MoveToPosition {
            position: *at,
            select: false,
        },
    ]))
}

#[cfg(test)]
mod tests;
