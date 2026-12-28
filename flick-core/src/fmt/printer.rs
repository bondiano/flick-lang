//! The state of a layout, the dispatch on node kinds, and the generic layout
//! of the nodes no rule covers: their tokens on one line, spaced by the
//! table in [`space`].

use flick_pretty::{Document, DocumentArena, docvec};

use super::comments::{Comment, Comments};
use super::plugins::Layouts;
use crate::syntax::cst::{Element, Node, Token};
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::patterns::column_group;

pub(super) type Doc<'a> = Document<'a>;

/// Columns per level of indentation.
pub(super) const INDENT: usize = 2;

pub(super) struct Printer<'a> {
    pub a: &'a DocumentArena<'a>,
    pub text: &'a str,
    pub comments: Comments<'a>,
    /// What the plugins of the file's blocks lay them out as.
    pub layouts: &'a Layouts,
    /// The column the declarations being laid out start at: 0 at the top
    /// level, one level in for the members of a class or a `rec` group.
    pub column: usize,
    /// The node about to be laid out is followed by a `,` on its line: the
    /// parser takes no `,` after a block on lines of its own, so its last
    /// branch, arm or function body stays on its line.
    pub tail_inline: bool,
    /// The next [`body`](Printer::body) stays on the line of its `->`.
    pub inline_body: bool,
    /// How a call is laid out where the code being laid out stands.
    pub calls: Calls,
}

/// How a call that does not fit its line is laid out.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Calls {
    /// An argument a line.
    Free,
    /// On its line still: the code reads the lines under a call as its
    /// arguments, one each, as the body of a `ui` block does, so an
    /// argument a line would be the call's children.
    Lines,
    /// An argument a line again: inside `( … )` or `[ … ]` of such code,
    /// where a line break means nothing.
    Bracketed,
}

/// An item of a block, a list or a record, with the comments around it.
pub(super) struct Item<'a> {
    /// Own-line comments before it.
    pub comments: Vec<Comment<'a>>,
    /// A blank line before it, or before its comments, in the source.
    pub blank: bool,
    /// A blank line between its comments and it.
    pub gap: bool,
    pub doc: Doc<'a>,
    /// The comment ending its line.
    pub trailing: Option<&'a str>,
    /// Its separator from the next item: `(broken, flat)`.
    pub sep: (&'static str, &'static str),
    pub node: &'a Node,
}

impl<'a> Printer<'a> {
    pub fn new(
        a: &'a DocumentArena<'a>,
        text: &'a str,
        comments: Comments<'a>,
        layouts: &'a Layouts,
    ) -> Self {
        Printer {
            a,
            text,
            comments,
            layouts,
            column: 0,
            tail_inline: false,
            inline_body: false,
            calls: Calls::Free,
        }
    }

    pub fn str(&self, text: &str) -> Doc<'a> {
        self.a.text(self.a.alloc_str(text))
    }

    /// A token of the source, with the block comments written just before
    /// it on its line, and those after it that stand before a closer.
    pub fn tok(&mut self, t: Token) -> Doc<'a> {
        let inline = self.comments.inline(t.start);
        self.comments.cursor = t.end;
        let after = self.comments.before_closer(t.end);
        let text = self.a.text(t.text(self.text));
        if inline.is_empty() && after.is_empty() {
            return text;
        }
        let a = self.a;
        let opener = matches!(t.kind, K::LParen | K::LBracket | K::LBrace);
        let before = inline.iter().flat_map(|c| [a.text(c), a.text(" ")]);
        let after = after
            .iter()
            .enumerate()
            .flat_map(|(i, c)| [a.text(if i == 0 && opener { "" } else { " " }), a.text(c)]);
        a.concat(before.chain([text]).chain(after))
    }

    /// The comments on their own lines, each followed by a line break; a
    /// blank line before one is kept unless it is the first.
    pub fn comment_lines(&self, comments: &[Comment<'a>]) -> Doc<'a> {
        docvec![self.a, self.comment_block(comments), self.a.line()].force_break(self.a)
    }

    /// The comments on their own lines, a blank line kept between two.
    pub fn comment_block(&self, comments: &[Comment<'a>]) -> Doc<'a> {
        let a = self.a;
        let lines = comments.iter().enumerate().flat_map(|(i, c)| {
            let separator = if i == 0 { 0 } else { 1 + usize::from(c.blank) };
            [a.lines(separator), a.text(c.text)]
        });
        a.concat(lines).force_break(a)
    }

    /// The own-line comments of an item, and the blank line after them.
    pub fn leading(&self, item: &Item<'a>) -> Doc<'a> {
        if item.comments.is_empty() {
            return self.a.empty();
        }
        let gap = self.a.lines(usize::from(item.gap));
        docvec![self.a, self.comment_lines(&item.comments), gap]
    }

    /// The layout of any node.
    pub fn node(&mut self, n: &'a Node) -> Doc<'a> {
        match n.kind {
            K::AppExpr | K::AppType => self.app(n, &[]),
            K::BinExpr | K::BinaryType => self.binary(n, false, &[]),
            K::ParenExpr => self.paren(n, &[]),
            K::FunExpr | K::FunType => self.fun(n, &[]),
            K::ClauseFunExpr => self.clause_fun(n, &[]),
            K::Guard => self.guard(n),
            K::OrPat => self.or_pat(n),
            K::TuplePat if column_group(n) => self.clause_columns(n),
            K::IfExpr | K::IfType => self.if_(n),
            K::MatchExpr | K::TryExpr | K::MatchType => self.match_(n),
            K::CatchExpr => self.catch_(n),
            K::LetDecl | K::AssignStmt | K::TypeLetDecl | K::TypeLet => self.let_(n),
            K::ProofDecl => self.proof(n),
            K::LawDecl => self.law(n),
            K::BindStmt => self.bind(n),
            K::UseStmt => self.use_(n),
            K::BindGroup => self.bind_group(n),
            K::Block | K::TypeBlock => self.block(n),
            K::LoopExpr
            | K::TaskExpr
            | K::LazyExpr
            | K::MutExpr
            | K::ScopeExpr
            | K::ProvideExpr
            | K::DeferStmt
            | K::ResultExpr
            | K::DoExpr
            | K::RecGroup => self.braced(n, &[]),
            K::ForExpr | K::WhileExpr => self.for_(n),
            K::ListExpr
            | K::TupleExpr
            | K::ListPat
            | K::TuplePat
            | K::TupleType
            | K::ListType
            | K::Exposing
            | K::ImportGroup => self.bracket(n, &[]),
            K::RecordExpr | K::RecordType | K::RecordPat | K::ProjectionExpr => self.record(n, &[]),
            K::RecordField => self.field(n),
            K::RecordTypeField => self.record_type_field(n),
            K::ArrowType => self.arrow(n),
            K::Signature | K::KindSignature => self.signature(n),
            K::TypeDecl | K::ModuleTypeMember | K::KindDecl | K::ErrorDecl => self.type_decl(n),
            K::ModuleTypeDecl
            | K::ModuleParamExpr
            | K::ClassDecl
            | K::InstanceDecl
            | K::ServiceDecl
            | K::InlineModuleDecl => self.class(n),
            K::ForeignDecl | K::NativeOverride => self.foreign(n),
            K::ForeignGroup => self.foreign_group(n),
            K::ForeignEntry => self.foreign_entry(n),
            // the arguments of a derive are its plugin's words
            K::DerivingArgs => self.as_written(n),
            // interpolation holes must stay on the line of the string (S004)
            K::InterpExpr => {
                let doc = self.generic(n);
                let flat = doc.to_pretty_string(usize::MAX / 2);
                if flat.contains('\n') {
                    doc
                } else {
                    self.str(&flat)
                }
            }
            K::PluginExpr | K::PluginDecl => self.plugin_block(n),
            _ => self.generic(n),
        }
    }

    /// `n` as written, without whitespace at line ends: SQL keeps its own
    /// layout.
    fn as_written(&mut self, n: &'a Node) -> Doc<'a> {
        let (start, end) = n.range();
        // its comments are in the text
        self.comments.skip(end);
        let text = &self.text[start as usize..end as usize];
        let lines: Vec<&str> = text.lines().map(str::trim_end).collect();
        self.a.text(self.a.alloc_str(&lines.join("\n")))
    }

    /// The children of `n` on one line.
    pub fn generic(&mut self, n: &'a Node) -> Doc<'a> {
        self.elements(n, &n.children)
    }

    /// Children of `n`, spaced by [`space`]; a block comment before a child
    /// is spaced as a word, so `->{...S /* c */}` keeps its brace tight.
    pub fn elements(&mut self, n: &'a Node, children: &'a [Element]) -> Doc<'a> {
        let mut docs = Vec::with_capacity(children.len() * 2);
        let mut previous = None;
        let word = (K::Ident, n.kind);
        for child in children {
            let Some((first, last)) = edges(n, child) else {
                continue;
            };
            let start = match child {
                Element::Node(c) => c.range().0,
                Element::Token(t) => t.start,
            };
            let comments = self.comments.inline(start);
            if comments.is_empty() {
                if previous.is_some_and(|p| space(p, first)) {
                    docs.push(self.a.text(" "));
                }
            } else {
                if previous.is_some_and(|p| space(p, word)) {
                    docs.push(self.a.text(" "));
                }
                let text = self.a.alloc_str(&comments.join(" "));
                docs.push(self.a.text(text));
                if space(word, first) {
                    docs.push(self.a.text(" "));
                }
            }
            docs.push(match child {
                Element::Node(c) => self.node(c),
                Element::Token(t) => self.tok(*t),
            });
            previous = Some(last);
        }
        self.a.concat(docs)
    }

    /// The items of a block or a list with the comments around them.
    pub fn items(
        &mut self,
        nodes: &[&'a Node],
        end: u32,
        sep: Option<char>,
        build: &mut dyn FnMut(&mut Self, &'a Node) -> Doc<'a>,
    ) -> Vec<Item<'a>> {
        self.collect_items(nodes, end, sep, false, build)
    }

    /// A block whose arms or statements all start on fresh lines.
    pub fn item_lines(
        &mut self,
        nodes: &[&'a Node],
        end: u32,
        sep: Option<char>,
        build: &mut dyn FnMut(&mut Self, &'a Node) -> Doc<'a>,
    ) -> Doc<'a> {
        let items = self.collect_items(nodes, end, sep, true, build);
        self.join_lines(&items)
    }

    fn collect_items(
        &mut self,
        nodes: &[&'a Node],
        end: u32,
        sep: Option<char>,
        starts_line: bool,
        build: &mut dyn FnMut(&mut Self, &'a Node) -> Doc<'a>,
    ) -> Vec<Item<'a>> {
        let mut items = Vec::with_capacity(nodes.len());
        for (i, node) in nodes.iter().enumerate() {
            let start = node.range().0;
            let comments = self.comments.before_item(start, starts_line);
            let first = comments.first().map_or(start, |c| c.start);
            let blank = i > 0 && self.comments.blank_before(first);
            let gap = !comments.is_empty() && self.comments.blank_before(start);
            let doc = build(self, node);
            let next = nodes.get(i + 1).map_or(end, |n| n.range().0);
            let trailing = self.comments.trailing(next, sep);
            items.push(Item {
                comments,
                blank,
                gap,
                doc,
                trailing,
                sep: ("", ""),
                node,
            });
        }
        items
    }

    /// Items one per line, with their comments and the blank lines between
    /// them (at most one). The result holds line breaks and so is broken.
    pub fn join_lines(&self, items: &[Item<'a>]) -> Doc<'a> {
        let a = self.a;
        let mut docs = Vec::with_capacity(items.len() * 4);
        for (i, item) in items.iter().enumerate() {
            if i > 0 {
                docs.push(a.lines(if item.blank { 2 } else { 1 }));
            }
            docs.push(self.leading(item));
            docs.push(item.doc);
            if let Some(comment) = item.trailing {
                docs.push(docvec![a, " ", comment]);
            }
        }
        a.concat(docs).force_break(a)
    }
}

/// The first and last tokens of a child of `parent` with their parents.
fn edges(parent: &Node, child: &Element) -> Option<((K, K), (K, K))> {
    match child {
        Element::Token(t) if t.kind.is_trivia() => None,
        Element::Token(t) => Some(((t.kind, parent.kind), (t.kind, parent.kind))),
        Element::Node(n) => Some((edge(n, false)?, edge(n, true)?)),
    }
}

fn edge(n: &Node, last: bool) -> Option<(K, K)> {
    let pick = |c: &Element| match c {
        Element::Token(t) if t.kind.is_trivia() => None,
        Element::Token(t) => Some((t.kind, n.kind)),
        Element::Node(c) => edge(c, last),
    };
    if last {
        n.children.iter().rev().find_map(pick)
    } else {
        n.children.iter().find_map(pick)
    }
}

/// Whether two tokens on one line are separated by a space; each comes
/// with the kind of the node it belongs to.
fn space((a, a_parent): (K, K), (b, b_parent): (K, K)) -> bool {
    let tight_braces = |parent: K| matches!(parent, K::EffectAnnot | K::RowType | K::ImportGroup);
    let opener = |kind: K| {
        matches!(
            kind,
            K::StringStart
                | K::StringMid
                | K::LParen
                | K::LBracket
                | K::Backslash
                | K::Caret
                | K::Dollar
                | K::At
                | K::DotDotDot
        )
    };
    match (a, b) {
        // an accessor stands apart from what is before it, as an argument
        // does: `List.map .name`; its steps touch each other
        (_, K::Dot)
            if b_parent == K::ProjectionExpr
                || (b_parent == K::AccessorStep && a_parent != K::AccessorStep) =>
        {
            !opener(a)
        }
        (K::Ident, K::LParen) if b_parent == K::Attribute => false,
        // tight indexing `xs[i]` touches its `[` (unlike `f [1]` list application)
        (_, K::LBracket) if b_parent == K::IndexExpr => false,
        // the expression of a hole touches its `\{` and `}`
        _ if opener(a) => false,
        (
            _,
            K::StringMid
            | K::StringEnd
            | K::RParen
            | K::RBracket
            | K::Comma
            | K::Semi
            | K::Caret
            | K::Dot
            | K::Question,
        )
        | (K::LBrace, K::RBrace)
        | (K::Label, K::Colon)
        | (K::LetKw, K::Bang) => false,
        (K::Dot, _) => matches!(a_parent, K::ForallType | K::ExistsType | K::Variant),
        // the `?` of an optional step `.?label` touches its label
        (K::Question, _) if matches!(a_parent, K::FieldExpr | K::AccessorStep) => false,
        (K::DotDot | K::DotDotLt, _) if a_parent == K::RangeExpr => false,
        (_, K::DotDot | K::DotDotLt) if b_parent == K::RangeExpr => false,
        (K::Arrow, K::LBrace) if b_parent == K::EffectAnnot => false,
        (K::LBrace, _) => !tight_braces(a_parent),
        (_, K::RBrace) => !tight_braces(b_parent),
        (K::Bang | K::Minus, _) if a_parent == K::WhenCond => false,
        (_, K::Minus) if b_parent == K::WhenCond => false,
        (K::Minus, _) => !matches!(
            a_parent,
            K::PrefixExpr | K::LitPat | K::LitType | K::RowOmit | K::Attribute
        ),
        (K::Tilde, _) => false,
        (K::Con, K::LParen) => !matches!(
            b_parent,
            K::ExposeItem
                | K::ModuleHeader
                | K::ModuleApplyDecl
                | K::InlineModuleDecl
                | K::ModuleParamGroup
                | K::ModuleApplyExpr
        ),
        _ => true,
    }
}

/// The child nodes of `n`.
pub(super) fn nodes(n: &Node) -> Vec<&Node> {
    n.nodes().collect()
}

/// The statements of the block `n`, and after a `use` the statements its
/// block holds, which stand at its column.
pub(super) fn statements(n: &Node) -> Vec<&Node> {
    let mut out = Vec::new();
    let mut block = Some(n);
    while let Some(b) = block.take() {
        for statement in b.nodes() {
            out.push(statement);
            if statement.kind == K::UseStmt {
                block = statement.nodes().find(|c| c.kind == K::Block);
            }
        }
    }
    out
}

/// The first child token of kind `kind`.
pub(super) fn token(n: &Node, kind: K) -> Option<Token> {
    n.child_tokens().find(|t| t.kind == kind)
}

/// The index of the first child element that is a token of kind `kind`.
pub(super) fn position(n: &Node, kind: K) -> Option<usize> {
    n.children
        .iter()
        .position(|c| matches!(c, Element::Token(t) if t.kind == kind))
}

/// The index of the first child element that is a node of kind `kind`.
pub(super) fn node_position(n: &Node, kind: K) -> Option<usize> {
    n.children
        .iter()
        .position(|c| matches!(c, Element::Node(c) if c.kind == kind))
}
