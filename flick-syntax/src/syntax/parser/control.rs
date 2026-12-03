//! Contextual loop recognition and lexical control expressions.
use super::expr::{at_operand_start, expr, for_expr, head_without_braces, stmt};
use super::{Done, K, Parser};

pub(super) fn is_defer_head(p: &Parser) -> bool {
    !p.no_brace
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

pub(super) fn while_ahead(p: &Parser) -> bool {
    let mut depth = 0;
    let mut conditional = 0;
    let mut arms = false;
    let mut in_pattern = false;
    let mut lambda = false;
    for i in p.pos + 1..p.toks.len() {
        let kind = p.toks[i].kind;
        if depth == 0 {
            if p.sep_at(i).is_some()
                || (kind == K::Comma && !in_pattern)
                || matches!(kind, K::Semi | K::RParen | K::RBracket | K::RBrace)
            {
                return false;
            }
            if kind == K::DoKw {
                return true;
            }
            match kind {
                K::IfKw => conditional += 1,
                K::ThenKw | K::ElseKw if conditional == 0 => return false,
                K::ElseKw => conditional -= 1,
                K::MatchKw | K::TryKw | K::CatchKw => arms = true,
                K::WithKw | K::Pipe if !arms => return false,
                K::FunKw => {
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
            K::RParen | K::RBracket | K::RBrace => depth -= 1,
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
            head_without_braces(p, |p| {
                expr(p);
            });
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
