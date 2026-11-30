//! Lexical package-use and outer-local-read analysis over Go token streams.

use std::collections::HashSet;

use super::{eat_import_spec, lex};

/// Skip `package ...` and top-level `import ...` clauses in `tokens`, returning
/// the index of the first token after the import prologue.
pub(super) fn skip_package_and_imports(
    tokens: &[lex::Token<'_>],
    mut on_import: impl FnMut(&str),
) -> usize {
    let mut pos = 0usize;
    let skip_semi = |pos: &mut usize| {
        while tokens.get(*pos).is_some_and(|t| t.kind == lex::Kind::Semi) {
            *pos += 1;
        }
    };
    skip_semi(&mut pos);
    if tokens
        .get(pos)
        .is_some_and(|t| t.kind == lex::Kind::Ident && t.text == "package")
    {
        pos += 1;
        if tokens.get(pos).is_some_and(|t| t.kind == lex::Kind::Ident) {
            pos += 1;
        }
    }
    loop {
        skip_semi(&mut pos);
        let Some(tok) = tokens.get(pos) else {
            break;
        };
        if tok.kind != lex::Kind::Ident || tok.text != "import" {
            break;
        }
        pos += 1;
        if tokens.get(pos).is_some_and(|t| t.kind == lex::Kind::LParen) {
            pos += 1;
            while let Some(t) = tokens.get(pos) {
                if t.kind == lex::Kind::RParen || t.kind == lex::Kind::Eof {
                    pos += 1;
                    break;
                }
                if t.kind == lex::Kind::Semi {
                    pos += 1;
                    continue;
                }
                if let Some(path) = eat_import_spec(tokens, &mut pos) {
                    on_import(&path);
                } else {
                    break;
                }
            }
        } else if let Some(path) = eat_import_spec(tokens, &mut pos) {
            on_import(&path);
        } else {
            break;
        }
    }
    pos
}

/// Returns `true` when `src` references `pkg.<Export>` outside its `package` and
/// `import` prologue (ignoring comments, string literals, and `.pkg.` field chains).
pub(crate) fn uses_package_ident(src: &str, pkg: &str) -> bool {
    let Ok(tokens) = lex::lex(src) else {
        return src.contains(&format!("{pkg}."));
    };
    let start = skip_package_and_imports(&tokens, |_| {});
    for i in start..tokens.len() {
        if tokens[i].kind == lex::Kind::Ident
            && tokens[i].text == pkg
            && tokens
                .get(i + 1)
                .is_some_and(|next| next.kind == lex::Kind::Dot)
            && (i == start || tokens[i - 1].kind != lex::Kind::Dot)
        {
            return true;
        }
    }
    false
}

struct ScopeScan<'a> {
    scopes: Vec<HashSet<&'a str>>,
    ctrl_headers: Vec<(usize, HashSet<&'a str>)>,
    pending_func: Option<HashSet<&'a str>>,
    paren_depth: usize,
    used: HashSet<String>,
}

/// Returns all identifiers read as outer local variables inside a Go `{ ... }`
/// block string `block_src`.
pub(crate) fn used_outer_locals(block_src: &str) -> HashSet<String> {
    let Ok(tokens) = lex::lex(block_src) else {
        return HashSet::new();
    };
    let Some(first_brace) = tokens.iter().position(|t| t.kind == lex::Kind::LBrace) else {
        return HashSet::new();
    };
    let mut state = ScopeScan {
        scopes: vec![HashSet::new()],
        ctrl_headers: Vec::new(),
        pending_func: None,
        paren_depth: 0,
        used: HashSet::new(),
    };
    let mut pos = first_brace + 1;
    while let Some(tok) = tokens.get(pos) {
        match tok.kind {
            lex::Kind::Eof => break,
            lex::Kind::LParen | lex::Kind::LBracket => {
                state.paren_depth += 1;
                pos += 1;
            }
            lex::Kind::RParen | lex::Kind::RBracket => {
                state.paren_depth = state.paren_depth.saturating_sub(1);
                pos += 1;
            }
            lex::Kind::LBrace => {
                let next_scope = if let Some(func_params) = state.pending_func.take() {
                    func_params
                } else if state.paren_depth == 0
                    && state
                        .ctrl_headers
                        .last()
                        .is_some_and(|(depth, _)| *depth == state.scopes.len())
                {
                    state
                        .ctrl_headers
                        .pop()
                        .map_or_else(HashSet::new, |(_, h)| h)
                } else {
                    HashSet::new()
                };
                state.scopes.push(next_scope);
                pos += 1;
            }
            lex::Kind::RBrace => {
                let closing_depth = state.scopes.len().saturating_sub(1);
                state.ctrl_headers.retain(|(d, _)| *d < closing_depth);
                state.scopes.pop();
                if state.scopes.is_empty() {
                    break;
                }
                pos += 1;
            }
            lex::Kind::Ident => {
                pos = state.step_ident(&tokens, pos);
            }
            _ => pos += 1,
        }
    }
    state.used
}

impl<'a> ScopeScan<'a> {
    fn step_ident(&mut self, tokens: &[lex::Token<'a>], mut pos: usize) -> usize {
        let tok = &tokens[pos];
        if self.paren_depth == 0 && matches!(tok.text, "for" | "if" | "switch") {
            self.ctrl_headers.push((self.scopes.len(), HashSet::new()));
            return pos + 1;
        }
        if tok.text == "func" {
            let after_rbracket = pos > 0 && tokens[pos - 1].kind == lex::Kind::RBracket;
            pos += 1;
            if let Some((params, after_sig, has_body)) = scan_func_sig(tokens, pos, after_rbracket)
            {
                pos = after_sig;
                if has_body {
                    self.pending_func = Some(params.into_iter().filter(|&p| p != "_").collect());
                }
            }
            return pos;
        }
        if matches!(
            tok.text,
            "var" | "const" | "type" | "goto" | "break" | "continue"
        ) {
            return self.step_decl_or_jump(tokens, pos);
        }
        if let Some((lhs, end_op, op_kind)) = scan_ident_lhs(tokens, pos) {
            if op_kind == lex::Kind::Define {
                for name in lhs {
                    if name == "_" {
                        continue;
                    }
                    if self.paren_depth == 0
                        && let Some((depth, hdr)) = self.ctrl_headers.last_mut()
                        && *depth == self.scopes.len()
                    {
                        hdr.insert(name);
                    } else if self.scopes.len() >= 2
                        && let Some(inner) = self.scopes.last_mut()
                    {
                        inner.insert(name);
                    }
                }
                return end_op + 1;
            }
            if op_kind == lex::Kind::Assign && is_lhs_start(tokens, pos) {
                return end_op + 1;
            }
        }
        let prev_dot = pos > 0 && tokens[pos - 1].kind == lex::Kind::Dot;
        let next_colon = tokens
            .get(pos + 1)
            .is_some_and(|t| t.kind == lex::Kind::Colon);
        let shadowed = self
            .ctrl_headers
            .iter()
            .any(|(_, hdr)| hdr.contains(tok.text))
            || self.scopes[1..].iter().any(|s| s.contains(tok.text));
        if !prev_dot && !next_colon && tok.text != "_" && !is_go_keyword(tok.text) && !shadowed {
            self.used.insert(tok.text.to_owned());
        }
        pos + 1
    }

    fn step_decl_or_jump(&mut self, tokens: &[lex::Token<'a>], mut pos: usize) -> usize {
        let kw = tokens[pos].text;
        pos += 1;
        if let Some(name_tok) = tokens.get(pos)
            && name_tok.kind == lex::Kind::Ident
        {
            if matches!(kw, "var" | "const" | "type")
                && self.scopes.len() >= 2
                && let Some(inner) = self.scopes.last_mut()
                && name_tok.text != "_"
            {
                inner.insert(name_tok.text);
            }
            pos += 1;
            if kw == "var" {
                while let Some(t) = tokens.get(pos) {
                    if matches!(t.kind, lex::Kind::Assign | lex::Kind::Semi | lex::Kind::Eof) {
                        break;
                    }
                    pos += 1;
                }
                if tokens.get(pos).is_some_and(|t| t.kind == lex::Kind::Assign) {
                    pos += 1;
                }
            }
        }
        pos
    }
}

fn is_lhs_start(tokens: &[lex::Token<'_>], pos: usize) -> bool {
    if pos == 0 {
        return true;
    }
    let prev = &tokens[pos - 1];
    matches!(
        prev.kind,
        lex::Kind::LBrace | lex::Kind::Semi | lex::Kind::Colon
    ) || (prev.kind == lex::Kind::Ident && matches!(prev.text, "for" | "if" | "switch" | "else"))
}

fn scan_ident_lhs<'a>(
    tokens: &[lex::Token<'a>],
    start: usize,
) -> Option<(Vec<&'a str>, usize, lex::Kind)> {
    if start > 0 && tokens[start - 1].kind == lex::Kind::Dot {
        return None;
    }
    let mut names = Vec::new();
    let mut i = start;
    loop {
        let tok = tokens.get(i)?;
        if tok.kind != lex::Kind::Ident {
            return None;
        }
        names.push(tok.text);
        i += 1;
        let sep = tokens.get(i)?;
        if sep.kind == lex::Kind::Comma {
            i += 1;
            continue;
        }
        if matches!(sep.kind, lex::Kind::Define | lex::Kind::Assign) {
            return Some((names, i, sep.kind));
        }
        return None;
    }
}

fn scan_func_sig<'a>(
    tokens: &[lex::Token<'a>],
    mut pos: usize,
    after_rbracket: bool,
) -> Option<(Vec<&'a str>, usize, bool)> {
    if tokens.get(pos).is_some_and(|t| t.kind == lex::Kind::Ident) {
        pos += 1;
    }
    if !tokens.get(pos).is_some_and(|t| t.kind == lex::Kind::LParen) {
        return None;
    }
    let (params, after_params) = parse_param_names(tokens, pos)?;
    pos = after_params;
    pos = skip_optional_func_result(tokens, pos);
    let has_body = !after_rbracket && tokens.get(pos).is_some_and(|t| t.kind == lex::Kind::LBrace);
    Some((params, pos, has_body))
}

fn parse_param_names<'a>(
    tokens: &[lex::Token<'a>],
    open_paren: usize,
) -> Option<(Vec<&'a str>, usize)> {
    let mut depth = 0usize;
    let mut i = open_paren;
    let mut seg_start = open_paren + 1;
    let mut segments: Vec<&[lex::Token<'a>]> = Vec::new();
    while let Some(tok) = tokens.get(i) {
        match tok.kind {
            lex::Kind::LParen | lex::Kind::LBracket | lex::Kind::LBrace => depth += 1,
            lex::Kind::RParen => {
                depth -= 1;
                if depth == 0 {
                    if seg_start < i {
                        segments.push(&tokens[seg_start..i]);
                    }
                    let has_named_params =
                        segments.iter().any(|seg| segment_has_name_and_type(seg));
                    let mut out = Vec::new();
                    if has_named_params {
                        for seg in segments {
                            if let Some(first) = seg.first()
                                && first.kind == lex::Kind::Ident
                            {
                                out.push(first.text);
                            }
                        }
                    }
                    return Some((out, i + 1));
                }
            }
            lex::Kind::RBracket | lex::Kind::RBrace => depth = depth.saturating_sub(1),
            lex::Kind::Comma if depth == 1 => {
                segments.push(&tokens[seg_start..i]);
                seg_start = i + 1;
            }
            lex::Kind::Eof => return None,
            _ => {}
        }
        i += 1;
    }
    None
}

fn segment_has_name_and_type(seg: &[lex::Token<'_>]) -> bool {
    if seg.len() < 2 || seg[0].kind != lex::Kind::Ident {
        return false;
    }
    match seg[1].kind {
        lex::Kind::Dot => false,
        lex::Kind::LBracket => {
            seg.get(2).is_some_and(|t| t.kind == lex::Kind::RBracket)
                || seg.get(3).is_some_and(|t| t.kind == lex::Kind::RBracket)
        }
        _ => true,
    }
}

fn skip_optional_func_result(tokens: &[lex::Token<'_>], mut pos: usize) -> usize {
    if tokens.get(pos).is_some_and(|t| t.kind == lex::Kind::LParen) {
        return skip_balanced(tokens, pos, lex::Kind::LParen, lex::Kind::RParen);
    }
    loop {
        let Some(tok) = tokens.get(pos) else {
            return pos;
        };
        match tok.kind {
            lex::Kind::Star | lex::Kind::Arrow => pos += 1,
            lex::Kind::LBracket => {
                pos = skip_balanced(tokens, pos, lex::Kind::LBracket, lex::Kind::RBracket);
            }
            lex::Kind::Ident if tok.text == "map" => {
                pos += 1;
                if tokens
                    .get(pos)
                    .is_some_and(|t| t.kind == lex::Kind::LBracket)
                {
                    pos = skip_balanced(tokens, pos, lex::Kind::LBracket, lex::Kind::RBracket);
                }
            }
            lex::Kind::Ident if tok.text == "chan" => {
                pos += 1;
                if tokens.get(pos).is_some_and(|t| t.kind == lex::Kind::Arrow) {
                    pos += 1;
                }
            }
            lex::Kind::Ident if tok.text == "func" => {
                pos += 1;
                if tokens.get(pos).is_some_and(|t| t.kind == lex::Kind::LParen) {
                    pos = skip_balanced(tokens, pos, lex::Kind::LParen, lex::Kind::RParen);
                    pos = skip_optional_func_result(tokens, pos);
                }
                return pos;
            }
            lex::Kind::Ident if matches!(tok.text, "interface" | "struct") => {
                pos += 1;
                if tokens.get(pos).is_some_and(|t| t.kind == lex::Kind::LBrace) {
                    pos = skip_balanced(tokens, pos, lex::Kind::LBrace, lex::Kind::RBrace);
                }
                return pos;
            }
            lex::Kind::Ident => {
                pos += 1;
                if tokens.get(pos).is_some_and(|t| t.kind == lex::Kind::Dot)
                    && tokens
                        .get(pos + 1)
                        .is_some_and(|t| t.kind == lex::Kind::Ident)
                {
                    pos += 2;
                }
                if tokens
                    .get(pos)
                    .is_some_and(|t| t.kind == lex::Kind::LBracket)
                {
                    pos = skip_balanced(tokens, pos, lex::Kind::LBracket, lex::Kind::RBracket);
                }
                return pos;
            }
            _ => return pos,
        }
    }
}

fn skip_balanced(
    tokens: &[lex::Token<'_>],
    mut pos: usize,
    open: lex::Kind,
    close: lex::Kind,
) -> usize {
    let mut depth = 0usize;
    while let Some(tok) = tokens.get(pos) {
        if tok.kind == open {
            depth += 1;
        } else if tok.kind == close {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return pos + 1;
            }
        } else if tok.kind == lex::Kind::Eof {
            break;
        }
        pos += 1;
    }
    pos
}

fn is_go_keyword(s: &str) -> bool {
    matches!(
        s,
        "break"
            | "case"
            | "chan"
            | "const"
            | "continue"
            | "default"
            | "defer"
            | "else"
            | "fallthrough"
            | "for"
            | "func"
            | "go"
            | "goto"
            | "if"
            | "import"
            | "interface"
            | "map"
            | "package"
            | "range"
            | "return"
            | "select"
            | "struct"
            | "switch"
            | "type"
            | "var"
    )
}
