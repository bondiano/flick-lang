//! Depth-aware context (`=>`) lookahead for class, instance, and GADT variant heads.

use super::{K, Parser};

/// Whether `=>` comes before the end of the constructor it would belong to.
pub(super) fn variant_context_ahead(p: &Parser) -> bool {
    let mut depth: usize = 0;
    for i in p.pos..p.toks.len() {
        let kind = p.toks[i].kind;
        if kind == K::Eof || (depth == 0 && p.sep_at(i).is_some()) {
            break;
        }
        match kind {
            K::LParen | K::LBracket | K::LBrace => depth += 1,
            K::RParen | K::RBracket | K::RBrace => {
                if depth == 0 {
                    break;
                }
                depth -= 1;
            }
            K::FatArrow if depth == 0 => return true,
            K::Eq | K::Pipe | K::Colon | K::DerivingKw if depth == 0 => break,
            _ => {}
        }
    }
    false
}

/// Whether `=>` comes before the `=` of a class or instance head.
pub(super) fn context_ahead(p: &Parser) -> bool {
    let mut depth: usize = 0;
    for i in p.pos..p.toks.len() {
        let kind = p.toks[i].kind;
        if kind == K::Eof || (depth == 0 && p.sep_at(i).is_some()) {
            break;
        }
        match kind {
            K::LParen | K::LBracket | K::LBrace => depth += 1,
            K::RParen | K::RBracket | K::RBrace => {
                if depth == 0 {
                    break;
                }
                depth -= 1;
            }
            K::FatArrow if depth == 0 => return true,
            K::Eq if depth == 0 => break,
            _ => {}
        }
    }
    false
}
