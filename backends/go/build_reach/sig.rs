//! Function and method signature parameter extraction for `flickrt` reachability.

use std::collections::HashSet;

use super::skip_balanced;
use super::uses::is_go_keyword;
use crate::lex::{Kind, Token};

pub(super) fn parse_func_bindings<'a>(
    tokens: &[Token<'a>],
    func_pos: usize,
    is_top_level: bool,
    skip: &mut HashSet<usize>,
) -> Option<(usize, HashSet<&'a str>)> {
    if func_pos > 0 && tokens[func_pos - 1].kind == Kind::RBracket {
        return None;
    }
    let mut pos = func_pos + 1;
    let mut bound: HashSet<&'a str> = HashSet::new();
    if is_top_level && tokens.get(pos).is_some_and(|t| t.kind == Kind::LParen) {
        pos = collect_param_bindings(tokens, pos, &mut bound, skip);
    }
    if let Some(name_tok) = tokens.get(pos).filter(|t| t.kind == Kind::Ident) {
        skip.insert(pos);
        if !is_top_level && name_tok.text != "_" {
            bound.insert(name_tok.text);
        }
        pos += 1;
    }
    if tokens.get(pos).is_some_and(|t| t.kind == Kind::LBracket) {
        pos = collect_type_params(tokens, pos, &mut bound, skip);
    }
    if !tokens.get(pos).is_some_and(|t| t.kind == Kind::LParen) {
        return None;
    }
    pos = collect_param_bindings(tokens, pos, &mut bound, skip);
    if tokens.get(pos).is_some_and(|t| t.kind == Kind::LParen) {
        pos = collect_param_bindings(tokens, pos, &mut bound, skip);
    } else {
        pos = skip_single_result_type(tokens, pos);
    }
    tokens
        .get(pos)
        .is_some_and(|t| t.kind == Kind::LBrace)
        .then_some((pos, bound))
}

fn collect_type_params<'a>(
    tokens: &[Token<'a>],
    open_bracket: usize,
    bound: &mut HashSet<&'a str>,
    skip: &mut HashSet<usize>,
) -> usize {
    let end = skip_balanced(tokens, open_bracket, Kind::LBracket, Kind::RBracket);
    let close = end.saturating_sub(1);
    let mut seg_start = open_bracket + 1;
    let mut depth = 0usize;
    for (i, tok) in tokens.iter().enumerate().take(close).skip(open_bracket + 1) {
        match tok.kind {
            Kind::LParen | Kind::LBracket | Kind::LBrace => depth += 1,
            Kind::RParen | Kind::RBracket | Kind::RBrace => depth = depth.saturating_sub(1),
            Kind::Comma if depth == 0 => {
                if let Some(first) = tokens.get(seg_start).filter(|t| t.kind == Kind::Ident) {
                    bound.insert(first.text);
                    skip.insert(seg_start);
                }
                seg_start = i + 1;
            }
            _ => {}
        }
    }
    if seg_start < close
        && let Some(first) = tokens.get(seg_start).filter(|t| t.kind == Kind::Ident)
    {
        bound.insert(first.text);
        skip.insert(seg_start);
    }
    end
}

pub(super) fn collect_param_bindings<'a>(
    tokens: &[Token<'a>],
    open_paren: usize,
    bound: &mut HashSet<&'a str>,
    skip: &mut HashSet<usize>,
) -> usize {
    let end = skip_balanced(tokens, open_paren, Kind::LParen, Kind::RParen);
    let mut segments: Vec<(usize, usize)> = Vec::new();
    let mut seg_start = open_paren + 1;
    let mut depth = 0usize;
    let close = end.saturating_sub(1);
    for (i, tok) in tokens.iter().enumerate().take(close).skip(open_paren + 1) {
        match tok.kind {
            Kind::LParen | Kind::LBracket | Kind::LBrace => depth += 1,
            Kind::RParen | Kind::RBracket | Kind::RBrace => depth = depth.saturating_sub(1),
            Kind::Comma if depth == 0 => {
                segments.push((seg_start, i));
                seg_start = i + 1;
            }
            _ => {}
        }
    }
    if seg_start < close {
        segments.push((seg_start, close));
    }
    let has_named = segments
        .iter()
        .any(|&(s, e)| segment_has_param_name(&tokens[s..e]));
    if has_named {
        for (s, e) in segments {
            if s < e && tokens[s].kind == Kind::Ident {
                skip.insert(s);
                if tokens[s].text != "_" {
                    bound.insert(tokens[s].text);
                }
            }
        }
    }
    end
}

fn segment_has_param_name(seg: &[Token<'_>]) -> bool {
    if seg.len() < 2 || seg[0].kind != Kind::Ident || is_go_keyword(seg[0].text) {
        return false;
    }
    match seg[1].kind {
        Kind::Dot => false,
        Kind::LBracket => matches!(
            seg.get(2).map(|t| t.kind),
            Some(Kind::RBracket | Kind::Number | Kind::Ellipsis)
        ),
        _ => true,
    }
}

fn skip_single_result_type(tokens: &[Token<'_>], mut pos: usize) -> usize {
    loop {
        let Some(tok) = tokens.get(pos) else {
            return pos;
        };
        match tok.kind {
            Kind::Star | Kind::Arrow => pos += 1,
            Kind::LBracket => pos = skip_balanced(tokens, pos, Kind::LBracket, Kind::RBracket),
            Kind::Ident if tok.text == "map" => {
                pos += 1;
                if tokens.get(pos).is_some_and(|t| t.kind == Kind::LBracket) {
                    pos = skip_balanced(tokens, pos, Kind::LBracket, Kind::RBracket);
                }
            }
            Kind::Ident if tok.text == "chan" => {
                pos += 1;
                if tokens.get(pos).is_some_and(|t| t.kind == Kind::Arrow) {
                    pos += 1;
                }
            }
            Kind::Ident if tok.text == "func" => {
                pos += 1;
                if tokens.get(pos).is_some_and(|t| t.kind == Kind::LParen) {
                    pos = skip_balanced(tokens, pos, Kind::LParen, Kind::RParen);
                    if tokens.get(pos).is_some_and(|t| t.kind == Kind::LParen) {
                        pos = skip_balanced(tokens, pos, Kind::LParen, Kind::RParen);
                    } else {
                        pos = skip_single_result_type(tokens, pos);
                    }
                }
                return pos;
            }
            Kind::Ident if matches!(tok.text, "interface" | "struct") => {
                pos += 1;
                if tokens.get(pos).is_some_and(|t| t.kind == Kind::LBrace) {
                    pos = skip_balanced(tokens, pos, Kind::LBrace, Kind::RBrace);
                }
                return pos;
            }
            Kind::Ident => {
                pos += 1;
                if tokens.get(pos).is_some_and(|t| t.kind == Kind::Dot)
                    && tokens.get(pos + 1).is_some_and(|t| t.kind == Kind::Ident)
                {
                    pos += 2;
                }
                if tokens.get(pos).is_some_and(|t| t.kind == Kind::LBracket) {
                    pos = skip_balanced(tokens, pos, Kind::LBracket, Kind::RBracket);
                }
                return pos;
            }
            _ => return pos,
        }
    }
}
