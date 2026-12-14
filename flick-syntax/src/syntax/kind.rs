//! Token and node kinds of the lossless syntax tree.

/// Defines `SyntaxKind`. A keyword with a word is reserved: the lexer makes
/// it of that word, and no name may spell it. One without a word is
/// contextual, and the parser gives the kind where the word means it.
macro_rules! syntax_kinds {
    (
        before { $( $(#[$b:meta])* $before:ident, )* }
        keywords { $( $(#[$k:meta])* $kw:ident $(= $word:literal)?, )* }
        after { $( $(#[$a:meta])* $after:ident, )* }
    ) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub enum SyntaxKind {
            $( $(#[$b])* $before, )*
            $( $(#[$k])* $kw, )*
            $( $(#[$a])* $after, )*
        }

        /// The reserved words.
        pub const KEYWORDS: &[&str] = &[$($($word,)?)*];

        impl SyntaxKind {
            pub fn is_keyword(self) -> bool {
                matches!(self, $(SyntaxKind::$kw)|*)
            }

            /// `` `word` `` of a reserved word.
            fn quoted(self) -> Option<&'static str> {
                match self {
                    $($(SyntaxKind::$kw => Some(concat!("`", $word, "`")),)?)*
                    _ => None,
                }
            }
        }

        #[inline]
        pub fn keyword(text: &str) -> Option<SyntaxKind> {
            let bytes = text.as_bytes();
            if !(2..=8).contains(&bytes.len()) || !bytes[0].is_ascii_lowercase() {
                return None;
            }
            match text {
                $($($word => Some(SyntaxKind::$kw),)?)*
                _ => None,
            }
        }
    };
}

syntax_kinds! {
    before {
        // trivia
        Whitespace,
        Newline,
        LineComment,
        DocComment,
        BlockComment,

        // literals and names
        Ident,
        Con,
        Number,
        BigInt,
        String,
        Label,
        /// `"text\{` of a string with holes: up to its first hole.
        StringStart,
        /// `}text\{` between two holes.
        StringMid,
        /// `}text"` after the last hole.
        StringEnd,
        /// `'a'`, `'\n'`: one Unicode scalar, an index of the kind `Char`.
        Char,

    }
    keywords {
        ModuleKw = "module",
        ExposingKw = "exposing",
        ImportKw = "import",
        AsKw = "as",
        LetKw = "let",
        MutKw = "mut",
        RecKw = "rec",
        AssertKw = "assert",
        FunKw = "fun",
        MatchKw = "match",
        WithKw = "with",
        TryKw = "try",
        CatchKw = "catch",
        IfKw = "if",
        ThenKw = "then",
        ElseKw = "else",
        TaskKw = "task",
        AwaitKw = "await",
        LazyKw = "lazy",
        ScopeKw = "scope",
        ProvideKw = "provide",
        IgnoreKw = "ignore",
        TodoKw = "todo",
        EchoKw = "echo",
        TypeKw = "type",
        OpaqueKw = "opaque",
        WhereKw = "where",
        KindKw = "kind",
        ErrorKw = "error",
        ServiceKw = "service",
        ClassKw = "class",
        InstanceKw = "instance",
        DerivingKw = "deriving",
        ForeignKw = "foreign",
        FromKw = "from",
        ForallKw = "forall",
        NotKw = "not",
        NoneKw = "none",
        TrueKw = "true",
        FalseKw = "false",
        InKw = "in",
        WhenKw = "when",
        LoopKw,
        WhileKw,
        DeferKw,
        ErrdeferKw,
        ResultKw,
        BreakKw = "break",
        ContinueKw = "continue",
        ForKw = "for",
        YieldKw = "yield",
        DoKw = "do",
        OrElse = "orelse",
    }
    after {
        /// `atomic` before the label of an atomic record type field.
        AtomicKw,
        /// `linear` and `affine` before `type` or in a `forall`/class binder.
        LinearKw,
        AffineKw,
        /// `and` between the bindings of a `do` group, a keyword only there.
        AndKw,
        /// `plugin` before a head in the exposed items of an import, a keyword
        /// only there.
        PluginKw,
        /// `effect` before the name of an effect declaration, a keyword only
        /// there.
        EffectKw,
        /// `tail`, `abort` and `control` before an operation of an effect, the
        /// class of its handler's branch; keywords only there.
        TailKw,
        AbortKw,
        ControlKw,
        /// `return` before the pattern of a handler's branch for the value of
        /// its body, a keyword only there.
        ReturnKw,
        /// `proof` before the name of a proof declaration, a keyword only
        /// there.
        ProofKw,
        /// `law` before the name of a law in a class, a keyword only there.
        LawKw,
        /// `require` and `ensure` at the head of an entry of a function's
        /// contract, keywords only there.
        RequireKw,
        EnsureKw,
        /// `via` after the classes of a `deriving` clause, a keyword only there.
        ViaKw,

        // punctuation and operators
        LParen,
        RParen,
        LBracket,
        RBracket,
        LBrace,
        RBrace,
        Comma,
        Semi,
        Colon,
        Dot,
        DotDot,
        /// `..<` of a range without its end.
        DotDotLt,
        DotDotDot,
        Eq,
        Arrow,
        FatArrow,
        /// `<-` of a `do` binding.
        LArrow,
        Pipe,
        PipeGt,
        /// `<|`, application with the function on the left.
        LtPipe,
        /// `>>` and `<<`, composition of functions.
        GtGt,
        LtLt,
        OrOr,
        AndAnd,
        EqEq,
        NotEq,
        Bang,
        Lt,
        Le,
        Gt,
        Ge,
        PlusPlus,
        Plus,
        Minus,
        Star,
        Slash,
        Percent,
        StarStar,
        Caret,
        Dollar,
        /// `@`, which starts an attribute: `@lang int`.
        At,
        /// `~` before the parameter of a function type: a suspended parameter.
        Tilde,
        /// Postfix `?`: the value of an `Option` or a `Result`, or an early exit.
        Question,
        Underscore,
        /// `_1`, `_2`, …: a numbered placeholder of an expression section.
        /// Exact `_` plus ASCII digits is never a name.
        Placeholder,
        /// A character that starts no token.
        Unknown,
        Eof,
        /// Virtual token the parser reports at a layout boundary; never in a tree.
        LayoutSep,

        // nodes: declarations
        SourceFile,
        ModuleHeader,
        /// A private inline child whose declarations share its parent's source file.
        InlineModuleDecl,
        /// A named static application: `module Names = Set.Make(Key)`.
        ModuleApplyDecl,
        ModuleParam,
        ModuleParamGroup,
        ModuleResult,
        ModuleSignatureArrow,
        ModuleSignatureBinder,
        ModuleSignatureParen,
        ModuleSignatureRefinement,
        ModuleTypeEquality,
        ModuleMember,
        ModuleApplyExpr,
        ModuleParamExpr,
        ModuleParenExpr,
        ModuleAnnotExpr,
        Exposing,
        ExposeItem,
        ModulePath,
        ImportDecl,
        Signature,
        LetDecl,
        Params,
        RecGroup,
        TypeDecl,
        /// `type module Name = ...`: a structural module contract.
        ModuleTypeDecl,
        /// An abstract or manifest type required by a module contract.
        ModuleTypeMember,
        /// `class C = M.C` or `service S = M.S` in a module contract.
        ModuleNominalMember,
        /// `instance C T from dictionary` in a module contract.
        ModuleInstanceReq,
        TypeParam,
        Variant,
        /// `: T index…` after the fields of a constructor of a GADT: the type
        /// it builds.
        VariantResult,
        DerivingClause,
        /// `{ … }` after a class in `deriving`: the arguments of its derive,
        /// tokens its plugin reads.
        DerivingArgs,
        /// `deriving instance C (T a)`: an instance a class's derive makes for a
        /// type of another module.
        DerivingDecl,
        /// `@name argument…` before a declaration or a constructor.
        Attribute,
        KindDecl,
        ErrorDecl,
        ServiceDecl,
        ClassDecl,
        InstanceDecl,
        Context,
        Fundep,
        Members,
        ForeignDecl,
        /// `foreign module inline "…"`: host-language preamble shared by the
        /// module's foreign bindings.
        ForeignPreamble,
        ForeignSource,
        ForeignMeta,
        MetaItem,
        /// `@native <binding> when <cond>` (plus optional adapter metadata) on a top-level `let`.
        NativeOverride,
        /// Unquoted boolean environment condition after `when` in `@native`.
        WhenCond,
        /// `proof name params where goal = proof`: a checked, erased statement.
        ProofDecl,
        /// The goal of a proof or of a premise: an expression, `equal l r`.
        Goal,
        /// `same_type A B`: a goal of two types.
        SameTypeGoal,
        /// `(h : goal)`: a parameter of a proof that is a proof itself.
        Premise,
        /// `law name params where goal`: a statement every instance of the
        /// class satisfies, erased.
        LawDecl,
        /// `lawful C T [from d]`: the laws of `C` and its superclasses for a
        /// dictionary.
        LawfulGoal,
        /// `where` and the entries of a function's contract, before its `=`.
        Contract,
        /// `require e`: the contract's precondition, a `Bool` of the parameters.
        Requires,
        /// `ensure e`: its postcondition, a function of the result to a `Bool`.
        Ensures,
        Error,

        // nodes: expressions
        Block,
        Literal,
        /// `"text \{e} text"`: a string with holes, each a `display` of its expression.
        InterpExpr,
        NameExpr,
        Path,
        FieldExpr,
        /// `.address.city`: a function reading the path of fields of its
        /// argument, one `AccessorStep` for each `.label`.
        AccessorExpr,
        /// `.label` of an accessor; without the label when it is missing.
        AccessorStep,
        /// `e?`.
        QuestionExpr,
        /// `a..b`, `a..<b`, `a..`.
        RangeExpr,
        AppExpr,
        BinExpr,
        PrefixExpr,
        PackExpr,
        UnpackExpr,
        /// `todo` or `todo "what is missing"`.
        TodoExpr,
        /// `_`: an expression hole capturing one argument of an application.
        HoleExpr,
        /// `_1`: a numbered placeholder, a parameter of its expression section.
        PlaceholderExpr,
        /// `(+)`, `(+ 10)` or `(10 +)`: an operator as a function, or with one
        /// operand given.
        OperatorSection,
        /// `(_.price * 0.9)`, `(_2 - _1)` or `(_, 0)`: parentheses or a tuple
        /// owning the holes of their expression, a function of them.
        SectionExpr,
        ParenExpr,
        TupleExpr,
        UnitExpr,
        AnnotExpr,
        ListExpr,
        RecordExpr,
        RecordField,
        /// `...record` in a record literal.
        RecordSpread,
        FunExpr,
        /// `fun | pattern, … -> body | …` with one or more match arms.
        ClauseFunExpr,
        MatchExpr,
        MatchArm,
        Guard,
        TryExpr,
        /// `result { … }`: eager typed-error boundary returning `Result (Errors e) a`.
        ResultExpr,
        CatchExpr,
        IfExpr,
        TaskExpr,
        /// `lazy { … }`: a computation run at most once, at its first `await`.
        LazyExpr,
        /// `do { … }`: statements sequenced through `Monad`.
        DoExpr,
        /// `pattern <- expr` in a `do` block.
        BindStmt,
        /// `name = expr`: an assignment to a `let mut` variable.
        AssignStmt,
        /// `p <- a and q <- b`: bindings that run independently (`map2`).
        BindGroup,
        /// `if condition` without `then` in a `do` block: a guard through `Alternative`.
        GuardStmt,
        /// `for { … } yield e`: a lazy `Seq`; in `[ ]` alone, a strict `List`.
        LoopExpr,
        WhileExpr,
        BreakExpr,
        ContinueExpr,
        ForExpr,
        ScopeExpr,
        /// `mut [region] { … }`: a fresh region for local mutable storage.
        MutExpr,
        ProvideExpr,
        /// `defer { … }` or `errdefer { … }`: scope-owned cleanup statement.
        DeferStmt,
        /// The lines under a call that are its arguments, one each, where a
        /// plugin's block asks for them: the children of an element of `ui`.
        Children,
        /// A body with a module open, which only generated code writes: the
        /// names of the module are in sight in it before the file's own.
        OpenExpr,
        /// `head { … }` of a head an import exposes as `plugin head`: the body is
        /// kept as tokens, which the plugin reads.
        PluginExpr,
        /// `( … )` among the arguments of a plugin block's head, kept as tokens.
        PluginArgs,
        /// A plugin block that stands as a declaration of the module: `head args
        /// { … }`, or `head args` and the rest of the declaration.
        PluginDecl,
        /// The rest of a declaration after a plugin head and its arguments, kept
        /// as tokens up to the next declaration.
        PluginRest,

        // nodes: patterns
        WildcardPat,
        VarPat,
        ConPat,
        LitPat,
        TuplePat,
        UnitPat,
        ParenPat,
        ListPat,
        RecordPat,
        RecordPatField,
        AnnotPat,
        OrPat,
        /// `...rest` closing a list pattern; not a pattern by itself.
        RestPat,

        // nodes: types and kinds
        NameType,
        AppType,
        ArrowType,
        /// `~T`, the parameter of a function that takes its argument as a
        /// computation: a direct call there is passed as `task { … }`.
        SuspendedType,
        ErasedType,
        EffectAnnot,
        Row,
        /// `mut s` in a row of services: the local state of region `s`.
        LocalRow,
        RowTail,
        RowSpread,
        RowOmit,
        ForallType,
        ExistsType,
        ConstrainedType,
        TupleType,
        UnitType,
        ParenType,
        RecordType,
        RecordTypeField,
        RowType,
        UnionType,
        /// `_`: a type left for the checker to infer.
        HoleType,
        /// `todo`: a required type placeholder that keeps checking the draft.
        TodoType,
        CaptureType,

        /// `use` at the head of a `use` statement, a keyword only there.
        UseKw,
        /// `use p … <- e` and, in its `Block`, the statements after it in
        /// its block: `e (fun p … -> statements)`.
        UseStmt,
        // nodes: type-level functions and index expressions
        /// `type F : K`: the kind of a type-level name, apart from its definition.
        KindSignature,
        /// `type let [rec] F params = body`: a type-level function or constant.
        TypeLetDecl,
        /// The body of a type-level binding, arm, lambda or branch: local
        /// `let`s, then the result.
        TypeBlock,
        /// `let p = body` in a type-level block.
        TypeLet,
        /// `fun x y -> body` at the type level.
        FunType,
        /// `if c then a else b` at the type level.
        IfType,
        /// `match t with | p -> body …` at the type level.
        MatchType,
        /// `| p -> body`, an arm of a type-level `match`.
        TypeArm,
        /// `3`, `-1`, `'a'`: a literal index.
        LitType,
        /// `[a, b]`: a list of indices.
        ListType,
        /// `a * b`, `a < b`, `xs |> F`: an operator on indices; `+` stays a
        /// `UnionType`, whose meaning its kind decides.
        BinaryType,
    }
}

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
