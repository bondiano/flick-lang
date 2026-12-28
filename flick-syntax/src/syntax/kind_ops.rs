//! Operator tables, trivia/delimiter predicates, and human-readable names for
//! [`SyntaxKind`].

use super::SyntaxKind;

impl SyntaxKind {
    /// Tokens the parser skips. `Unknown` is among them: the lexer already
    /// reported it, and skipping it keeps the parse free of a second error.
    pub fn is_trivia(self) -> bool {
        use SyntaxKind as K;
        matches!(
            self,
            K::Whitespace
                | K::Newline
                | K::LineComment
                | K::DocComment
                | K::BlockComment
                | K::Unknown
        )
    }

    pub fn is_comment(self) -> bool {
        use SyntaxKind as K;
        matches!(self, K::LineComment | K::DocComment | K::BlockComment)
    }

    pub fn is_closer(self) -> bool {
        use SyntaxKind as K;
        matches!(self, K::RParen | K::RBracket | K::RBrace)
    }

    /// Keyword tokens that remain valid as explicit record field labels
    /// (`{ orelse = … }`, `{ orelse : … }`, `{ orelse = p }`, `r.orelse`,
    /// `.orelse`, and the same for `catch`).
    pub fn is_record_label(self) -> bool {
        matches!(self, Self::OrElse | Self::CatchKw)
    }

    /// The operators with a function form `(+)` and sections `(+ 1)`,
    /// `(1 +)`; `-` has no right section, `(- 1)` is a negation.
    pub fn is_section_op(self) -> bool {
        use SyntaxKind as K;
        matches!(
            self,
            K::Plus
                | K::Minus
                | K::Star
                | K::Slash
                | K::Percent
                | K::StarStar
                | K::PlusPlus
                | K::EqEq
                | K::NotEq
                | K::Lt
                | K::Le
                | K::Gt
                | K::Ge
        )
    }

    /// Assignment operator tokens (`=` and compound `+=`, `-=`, `*=`, `/=`, `%=`, `++=`).
    pub fn is_assign_op(self) -> bool {
        use SyntaxKind as K;
        matches!(
            self,
            K::Eq | K::PlusEq | K::MinusEq | K::StarEq | K::SlashEq | K::PercentEq | K::PlusPlusEq
        )
    }

    /// Underlying binary operator of a compound assignment token, or `None` for plain `=`.
    pub fn compound_base_op(self) -> Option<SyntaxKind> {
        use SyntaxKind as K;
        Some(match self {
            K::PlusEq => K::Plus,
            K::MinusEq => K::Minus,
            K::StarEq => K::Star,
            K::SlashEq => K::Slash,
            K::PercentEq => K::Percent,
            K::PlusPlusEq => K::PlusPlus,
            _ => return None,
        })
    }

    /// Binary operator tokens of the fixed operator table.
    pub fn is_binary_op(self) -> bool {
        self.binding_power().is_some()
    }

    /// Left and right binding powers of a binary operator, weakest first
    /// (syntax.md); the formatter groups operators of one left power.
    pub fn binding_power(self) -> Option<(u8, u8)> {
        use SyntaxKind as K;
        Some(match self {
            // `<|` and `|>` do not mix, nor `>>` and `<<` (validate.rs).
            // Postfix `catch` sits below `<|`, outside `expr_bp(p, 2)`.
            K::LtPipe => (2, 2),
            K::OrElse => (4, 4),
            K::PipeGt => (6, 7),
            K::OrOr => (8, 8),
            K::AndAnd => (10, 10),
            K::EqEq | K::NotEq | K::Lt | K::Le | K::Gt | K::Ge => (12, 13),
            K::PlusPlus => (14, 14),
            K::Plus | K::Minus => (16, 17),
            K::Star | K::Slash | K::Percent => (18, 19),
            K::StarStar => (22, 22),
            K::GtGt => (24, 25),
            K::LtLt => (24, 24),
            _ => return None,
        })
    }
}

/// The words after `foreign` that say how a binding runs: keywords there
/// only, names everywhere else.
/// The words a `foreign` may name its mode with; without one the signature
/// tells: a call of the host, awaited when its row has `Async`. `sync` and
/// `async` are the words of before, which a fix removes.
pub const FOREIGN_MODES: [&str; 5] = ["pure", "effect", "blocked", "sync", "async"];

/// How a kind is shown in "expected …" messages.
pub fn describe(kind: SyntaxKind) -> &'static str {
    use SyntaxKind as K;
    if let Some(word) = kind.quoted() {
        return word;
    }
    match kind {
        K::Label => "a label",
        K::Ident => "a name",
        K::Placeholder => "a numbered placeholder",
        K::Con => "a capitalized name",
        K::Number | K::BigInt => "a number",
        K::String => "a string",
        K::Char => "a character",
        K::StringMid | K::StringEnd => "`}` to close `\\{`",
        K::LParen => "`(`",
        K::RParen => "`)`",
        K::LBracket => "`[`",
        K::RBracket => "`]`",
        K::LBrace => "`{`",
        K::RBrace => "`}`",
        K::Comma => "`,`",
        K::Semi => "`;`",
        K::Colon => "`:`",
        K::Dot => "`.`",
        K::Eq => "`=`",
        K::PlusEq => "`+=`",
        K::MinusEq => "`-=`",
        K::StarEq => "`*=`",
        K::SlashEq => "`/=`",
        K::PercentEq => "`%=`",
        K::PlusPlusEq => "`++=`",
        K::Backslash => "`\\`",
        K::Arrow => "`->`",
        K::LArrow => "`<-`",
        K::Question => "`?`",
        K::Bang => "`!`",
        K::At => "`@`",
        K::Pipe => "`|`",
        K::Eof => "end of file",
        K::LayoutSep => "a new line",
        _ => "a token",
    }
}
