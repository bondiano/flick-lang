//! The name of a package before the module path of an `import`.

use super::{Lexer, is_ident_byte};
use crate::syntax::kind::SyntaxKind;

impl Lexer<'_> {
    /// The end of `my-lib` in `import my-lib.Duration`: one name, as the
    /// manifest writes it. Its parts may be keywords or numbers.
    pub(super) fn hyphenated_package(&self, start: usize) -> Option<usize> {
        let before = (self.tokens.iter().rev()).find(|t| !t.kind.is_trivia())?;
        if before.kind != SyntaxKind::ImportKw || !self.src[start].is_ascii_lowercase() {
            return None;
        }
        let rest = &self.src[start..];
        let len = (rest
            .iter()
            .take_while(|b| is_ident_byte(**b) || **b == b'-'))
        .count();
        (rest[len - 1] != b'-' && rest.get(len) == Some(&b'.')).then_some(start + len)
    }
}
