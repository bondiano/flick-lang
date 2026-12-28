//! Contextual loop recognition and lexical control expressions.
use super::expr::{at_operand_start, expr, for_expr, starts_expr_at, stmt};
use super::{Done, K, Parser};

pub(super) fn is_defer_head(p: &Parser) -> bool {
    !p.flags.no_brace
        && p.at(K::Ident)
        && (p.at_word("defer") || p.at_word("errdefer"))
        && p.nth(1) == K::LBrace
}

pub(super) fn defer_stmt(p: &mut Parser) -> Done {
    let m = p.start();
    let keyword = if p.at_word("errdefer") {
        K::ErrdeferKw
    } else {
        K::DeferKw
    };
    p.bump_as(keyword);
    p.braces(K::Block, stmt, |_| false);
    p.complete(m, K::DeferStmt)
}

/// Whether a token immediately before `do { … }` forces `do { … }` to be an
/// operand expression rather than a `while … do` / `for … do` body separator.
pub(super) fn expects_operand(kind: K) -> bool {
    kind.is_binary_op()
        || kind.is_assign_op()
        || matches!(
            kind,
            K::Minus
                | K::NotKw
                | K::AwaitKw
                | K::LazyKw
                | K::IgnoreKw
                | K::EchoKw
                | K::ThenKw
                | K::ElseKw
                | K::Arrow
                | K::LArrow
                | K::DoKw
                | K::YieldKw
                | K::InKw
                | K::WhenKw
                | K::Comma
                | K::Semi
                | K::LParen
                | K::LBracket
                | K::LBrace
                | K::DotDot
                | K::DotDotLt
        )
}

pub(super) fn while_ahead(p: &Parser) -> bool {
    if !starts_expr_at(p, 1) {
        return false;
    }
    let mut depth = 0u32;
    let mut conditional = 0u32;
    let mut for_loops = 0u32;
    let mut unpacks = 0u32;
    let mut saw_pack = false;
    let mut arms = false;
    let mut in_pattern = false;
    let mut lambda = false;
    for i in p.pos + 1..p.toks.len() {
        let kind = p.toks[i].kind;
        if depth == 0 {
            if p.sep_at(i).is_some()
                || (kind == K::Comma && !in_pattern)
                || kind.is_assign_op()
                || matches!(
                    kind,
                    K::Semi | K::RParen | K::RBracket | K::RBrace | K::WhereKw
                )
            {
                return false;
            }
            if kind == K::DoKw {
                let is_do_block_operand = p.toks.get(i + 1).is_some_and(|t| t.kind == K::LBrace)
                    && (i == p.pos + 1 || expects_operand(p.toks[i - 1].kind));
                if !is_do_block_operand {
                    if for_loops > 0 {
                        for_loops -= 1;
                    } else {
                        return !p.flags.in_for_head;
                    }
                }
            }
            match kind {
                K::IfKw => conditional += 1,
                K::ThenKw | K::ElseKw if conditional == 0 => return false,
                K::ElseKw => conditional -= 1,
                K::ForKw => for_loops += 1,
                K::YieldKw if for_loops == 0 => return false,
                K::YieldKw => for_loops -= 1,
                K::Ident if p.text_of(p.toks[i]) == "pack" => saw_pack = true,
                K::Ident if p.text_of(p.toks[i]) == "unpack" => unpacks += 1,
                K::AsKw => {
                    let assert_msg = p.toks.get(i + 1).is_some_and(|t| t.kind == K::String);
                    if assert_msg || (!saw_pack && unpacks == 0) {
                        return false;
                    }
                    saw_pack = false;
                }
                K::InKw if unpacks == 0 => return false,
                K::InKw => unpacks -= 1,
                K::MatchKw | K::TryKw | K::CatchKw => arms = true,
                K::WithKw | K::Pipe if !arms => return false,
                K::FunKw | K::Backslash => {
                    lambda = true;
                    arms |= p.toks.get(i + 1).is_some_and(|t| t.kind == K::Pipe);
                }
                K::Pipe => in_pattern = true,
                K::Arrow if !arms && !lambda => return false,
                K::WhenKw | K::Arrow => in_pattern = false,
                _ => {}
            }
        }
        match kind {
            K::LParen | K::LBracket | K::LBrace => depth += 1,
            K::RParen | K::RBracket | K::RBrace => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    false
}

pub(super) fn control_expr(p: &mut Parser) -> Done {
    let m = p.start();
    if p.at(K::Label) {
        p.bump();
        p.eat(K::Colon);
    }
    let keyword = if p.at_word("loop") {
        K::LoopKw
    } else if p.at_word("while") {
        K::WhileKw
    } else {
        p.current()
    };
    if keyword == K::ForKw {
        let kind = for_expr(p);
        return p.complete(m, kind);
    }
    let kind = match keyword {
        K::LoopKw => {
            p.bump_as(keyword);
            p.braces(K::Block, stmt, |_| false);
            K::LoopExpr
        }
        K::WhileKw => {
            p.bump_as(keyword);
            expr(p);
            if p.expect(K::DoKw) {
                if p.at(K::LBrace) {
                    p.braces(K::Block, stmt, |_| false);
                } else {
                    p.body(K::Block, stmt);
                }
            }
            K::WhileExpr
        }
        K::BreakKw => {
            p.bump_as(keyword);
            if p.at(K::Label) {
                p.bump();
            }
            if at_operand_start(p) {
                expr(p);
            }
            K::BreakExpr
        }
        K::ContinueKw => {
            p.bump_as(keyword);
            if p.at(K::Label) {
                p.bump();
            }
            K::ContinueExpr
        }
        _ => {
            p.error_expected("a loop, `while` or `for`");
            K::Error
        }
    };
    p.complete(m, kind)
}

#[cfg(test)]
mod tests {
    use crate::source::SourceMap;
    use crate::syntax::parser::parse;

    #[test]
    fn parse_labeled_loops() {
        let mut map = SourceMap::default();
        let src = "let f () =\n  'outer: loop {\n    break 'outer 1\n  }\n  'w: while true do {\n    continue 'w\n  }\n  'f: for x <- xs do {\n    break 'f\n  }\n  'no_colon loop {\n    break\n  }\n";
        let file = map.add("t.fl", src);
        let parsed = parse(src, file);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    }
}
