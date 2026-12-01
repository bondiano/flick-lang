//! Scope-aware unresolved identifier, selector, and host-service trigger
//! scanner over Go token streams for `flickrt` file dependency extraction.

use std::collections::HashSet;
use std::mem;

use super::sig::{collect_param_bindings, parse_func_bindings};
use super::{FileScan, skip_balanced, unquote_simple};
use crate::lex::{Kind, Token};

#[derive(Clone, Copy, PartialEq, Eq)]
enum BraceKind {
    Code,
    StructDef,
    InterfaceDef,
    CompositeStruct,
    MapOrSlice,
}

struct UseScanner<'a> {
    map_or_slice_types: &'a HashSet<String>,
    scopes: Vec<HashSet<&'a str>>,
    ctrl_headers: Vec<(usize, HashSet<&'a str>)>,
    brace_kinds: Vec<(BraceKind, usize, usize)>,
    pending_func: Option<(usize, HashSet<&'a str>)>,
    pending_defines: Vec<(bool, &'a str)>,
    skip_positions: HashSet<usize>,
    paren_depth: usize,
    bracket_depth: usize,
    recent_map_type: bool,
}

pub(super) fn scan_file_uses<'a>(
    tokens: &[Token<'a>],
    map_or_slice_types: &'a HashSet<String>,
    scan: &mut FileScan,
) {
    let import_names = mem::take(&mut scan.import_names);
    scan_with_imports(tokens, map_or_slice_types, &import_names, scan);
}

fn scan_with_imports<'a>(
    tokens: &[Token<'a>],
    map_or_slice_types: &'a HashSet<String>,
    import_names: &'a HashSet<String>,
    scan: &mut FileScan,
) {
    let mut root_scope = HashSet::new();
    for imp in import_names {
        root_scope.insert(imp.as_str());
    }
    let mut st = UseScanner {
        map_or_slice_types,
        scopes: vec![root_scope],
        ctrl_headers: Vec::new(),
        brace_kinds: Vec::new(),
        pending_func: None,
        pending_defines: Vec::new(),
        skip_positions: HashSet::new(),
        paren_depth: 0,
        bracket_depth: 0,
        recent_map_type: false,
    };
    let mut pos = 0usize;
    while let Some(tok) = tokens.get(pos) {
        match tok.kind {
            Kind::Eof => break,
            Kind::String => {
                let s = unquote_simple(tok.text);
                if matches!(s.as_str(), "Host.Clock" | "Host.Random" | "Host.Process") {
                    scan.host_triggers.insert(s);
                }
                st.recent_map_type = false;
                pos += 1;
            }
            Kind::LParen => {
                st.paren_depth += 1;
                pos += 1;
            }
            Kind::RParen => {
                st.paren_depth = st.paren_depth.saturating_sub(1);
                pos += 1;
            }
            Kind::LBracket => {
                st.bracket_depth += 1;
                pos += 1;
            }
            Kind::RBracket => {
                st.bracket_depth = st.bracket_depth.saturating_sub(1);
                pos += 1;
            }
            Kind::LBrace => {
                st.flush_defines();
                st.open_brace(tokens, pos);
                pos += 1;
            }
            Kind::RBrace => {
                st.flush_defines();
                st.close_brace(tokens, pos);
                pos += 1;
            }
            Kind::Semi => {
                st.flush_defines();
                st.recent_map_type = false;
                pos += 1;
            }
            Kind::Ident => {
                pos = st.step_ident(tokens, pos, scan);
            }
            _ => pos += 1,
        }
    }
}

impl<'a> UseScanner<'a> {
    fn open_brace(&mut self, tokens: &[Token<'a>], pos: usize) {
        if let Some((body_pos, params)) = self.pending_func.take()
            && body_pos == pos
        {
            self.brace_kinds
                .push((BraceKind::Code, self.paren_depth, self.bracket_depth));
            self.scopes.push(params);
            self.recent_map_type = false;
            return;
        }
        let prev = pos.checked_sub(1).and_then(|p| tokens.get(p));
        let kind = if prev.is_some_and(|t| t.kind == Kind::Ident && t.text == "struct") {
            BraceKind::StructDef
        } else if prev.is_some_and(|t| t.kind == Kind::Ident && t.text == "interface") {
            BraceKind::InterfaceDef
        } else if self.recent_map_type
            || prev
                .is_some_and(|t| t.kind == Kind::Ident && self.map_or_slice_types.contains(t.text))
        {
            BraceKind::MapOrSlice
        } else if self.paren_depth == 0
            && self.bracket_depth == 0
            && self
                .ctrl_headers
                .last()
                .is_some_and(|(d, _)| *d == self.scopes.len())
        {
            let hdr = self
                .ctrl_headers
                .last()
                .map_or_else(HashSet::new, |(_, h)| h.clone());
            self.brace_kinds
                .push((BraceKind::Code, self.paren_depth, self.bracket_depth));
            self.scopes.push(hdr);
            self.recent_map_type = false;
            return;
        } else if prev.is_some_and(|t| {
            matches!(t.kind, Kind::Semi | Kind::Colon)
                || (t.kind == Kind::Ident && matches!(t.text, "else" | "select"))
        }) {
            BraceKind::Code
        } else {
            BraceKind::CompositeStruct
        };
        self.brace_kinds
            .push((kind, self.paren_depth, self.bracket_depth));
        self.scopes.push(HashSet::new());
        self.recent_map_type = false;
    }

    fn close_brace(&mut self, tokens: &[Token<'a>], pos: usize) {
        self.brace_kinds.pop();
        if self.scopes.len() > 1 {
            self.scopes.pop();
        }
        let followed_by_else = tokens
            .get(pos + 1)
            .is_some_and(|t| t.kind == Kind::Ident && t.text == "else");
        if !followed_by_else {
            let depth = self.scopes.len();
            self.ctrl_headers.retain(|(d, _)| *d < depth);
        }
        self.recent_map_type = false;
    }

    fn step_ident(&mut self, tokens: &[Token<'a>], pos: usize, scan: &mut FileScan) -> usize {
        let tok = &tokens[pos];
        if pos > 0 && tokens[pos - 1].kind == Kind::Dot {
            scan.selectors.insert(tok.text.to_owned());
            return pos + 1;
        }
        if self.skip_positions.remove(&pos) {
            return pos + 1;
        }
        if let Some(next_pos) = self.skip_member_decl(tokens, pos) {
            return next_pos;
        }
        if tok.text == "map"
            && tokens
                .get(pos + 1)
                .is_some_and(|t| t.kind == Kind::LBracket)
        {
            self.recent_map_type = true;
            return pos + 1;
        }
        if self.paren_depth == 0
            && self.bracket_depth == 0
            && matches!(tok.text, "for" | "if" | "switch")
        {
            self.ctrl_headers.push((self.scopes.len(), HashSet::new()));
            return pos + 1;
        }
        if tok.text == "func" {
            let is_top_decl =
                self.scopes.len() == 1 && (pos == 0 || tokens[pos - 1].kind == Kind::Semi);
            if let Some(func_scope) =
                parse_func_bindings(tokens, pos, is_top_decl, &mut self.skip_positions)
            {
                self.pending_func = Some(func_scope);
            }
            return pos + 1;
        }
        if matches!(tok.text, "var" | "const" | "type") && self.scopes.len() > 1 {
            return self.bind_local_decl(tokens, pos + 1);
        }
        if matches!(tok.text, "goto" | "break" | "continue") {
            if tokens.get(pos + 1).is_some_and(|t| t.kind == Kind::Ident) {
                return pos + 2;
            }
            return pos + 1;
        }
        if let Some((lhs, end_op, op_kind)) = scan_short_lhs(tokens, pos)
            && op_kind == Kind::Define
        {
            self.queue_define(&lhs);
            return end_op + 1;
        }
        if self.should_record_ident(tokens, pos) {
            scan.raw_uses.insert(tok.text.to_owned());
        }
        pos + 1
    }

    fn should_record_ident(&self, tokens: &[Token<'a>], pos: usize) -> bool {
        let tok = &tokens[pos];
        if tok.text == "_" || is_go_keyword(tok.text) {
            return false;
        }
        if tokens.get(pos + 1).is_some_and(|t| t.kind == Kind::Colon) {
            let prev = pos.checked_sub(1).and_then(|p| tokens.get(p));
            if let Some(&(bkind, bp, bb)) = self.brace_kinds.last()
                && self.paren_depth == bp
                && self.bracket_depth == bb
            {
                if bkind == BraceKind::Code
                    && prev.is_some_and(|p| matches!(p.kind, Kind::LBrace | Kind::Semi))
                {
                    return false;
                }
                if bkind == BraceKind::CompositeStruct
                    && prev.is_some_and(|p| matches!(p.kind, Kind::LBrace | Kind::Comma))
                {
                    return false;
                }
            }
        }
        let shadowed = self.ctrl_headers.iter().any(|(_, h)| h.contains(tok.text))
            || self.scopes.iter().any(|s| s.contains(tok.text));
        !shadowed
    }

    fn skip_member_decl(&mut self, tokens: &[Token<'a>], pos: usize) -> Option<usize> {
        let &(bkind, bp, bb) = self.brace_kinds.last()?;
        if self.paren_depth != bp || self.bracket_depth != bb {
            return None;
        }
        let prev = pos.checked_sub(1).and_then(|p| tokens.get(p))?;
        if !matches!(prev.kind, Kind::LBrace | Kind::Semi) {
            return None;
        }
        match bkind {
            BraceKind::StructDef => {
                let next = tokens.get(pos + 1)?;
                let is_embedded = match next.kind {
                    Kind::Semi | Kind::RBrace | Kind::Dot | Kind::String => true,
                    Kind::LBracket => {
                        let after = skip_balanced(tokens, pos + 1, Kind::LBracket, Kind::RBracket);
                        tokens.get(after).is_some_and(|t| {
                            matches!(t.kind, Kind::Semi | Kind::RBrace | Kind::String)
                        })
                    }
                    _ => false,
                };
                if is_embedded {
                    return None;
                }
                let mut cur = pos;
                while tokens.get(cur).is_some_and(|t| t.kind == Kind::Ident) {
                    cur += 1;
                    if tokens.get(cur).is_some_and(|t| t.kind == Kind::Comma) {
                        cur += 1;
                    } else {
                        break;
                    }
                }
                Some(cur)
            }
            BraceKind::InterfaceDef => {
                if tokens.get(pos + 1).is_some_and(|t| t.kind == Kind::LParen) {
                    let mut dummy = HashSet::new();
                    let after_params = collect_param_bindings(
                        tokens,
                        pos + 1,
                        &mut dummy,
                        &mut self.skip_positions,
                    );
                    if tokens
                        .get(after_params)
                        .is_some_and(|t| t.kind == Kind::LParen)
                    {
                        collect_param_bindings(
                            tokens,
                            after_params,
                            &mut dummy,
                            &mut self.skip_positions,
                        );
                    }
                    return Some(pos + 1);
                }
                None
            }
            _ => None,
        }
    }

    fn queue_define(&mut self, lhs: &[&'a str]) {
        let in_hdr = self.paren_depth == 0
            && self.bracket_depth == 0
            && self
                .ctrl_headers
                .last()
                .is_some_and(|(depth, _)| *depth == self.scopes.len());
        for &name in lhs {
            if name != "_" {
                self.pending_defines.push((in_hdr, name));
            }
        }
    }

    fn flush_defines(&mut self) {
        for (in_hdr, name) in self.pending_defines.drain(..) {
            if in_hdr
                && let Some((depth, hdr)) = self.ctrl_headers.last_mut()
                && *depth == self.scopes.len()
            {
                hdr.insert(name);
            } else if self.scopes.len() > 1
                && let Some(scope) = self.scopes.last_mut()
            {
                scope.insert(name);
            }
        }
    }

    fn bind_local_decl(&mut self, tokens: &[Token<'a>], mut pos: usize) -> usize {
        if tokens.get(pos).is_some_and(|t| t.kind == Kind::LParen) {
            return pos;
        }
        while let Some(tok) = tokens.get(pos).filter(|t| t.kind == Kind::Ident) {
            if tok.text != "_"
                && let Some(scope) = self.scopes.last_mut()
            {
                scope.insert(tok.text);
            }
            self.skip_positions.insert(pos);
            pos += 1;
            if tokens.get(pos).is_some_and(|t| t.kind == Kind::Comma) {
                pos += 1;
            } else {
                break;
            }
        }
        pos
    }
}

fn scan_short_lhs<'a>(tokens: &[Token<'a>], start: usize) -> Option<(Vec<&'a str>, usize, Kind)> {
    if start > 0 && tokens[start - 1].kind == Kind::Dot {
        return None;
    }
    let mut out = Vec::new();
    let mut i = start;
    loop {
        let tok = tokens.get(i)?;
        if tok.kind != Kind::Ident {
            return None;
        }
        out.push(tok.text);
        i += 1;
        let sep = tokens.get(i)?;
        if sep.kind == Kind::Comma {
            i += 1;
            continue;
        }
        if matches!(sep.kind, Kind::Define | Kind::Assign) {
            return Some((out, i, sep.kind));
        }
        return None;
    }
}

pub(super) fn is_go_keyword(s: &str) -> bool {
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
