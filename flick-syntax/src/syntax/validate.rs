//! Checks on the finished tree that need more than one token of context:
//! operators that do not mix, the names a pattern binds, and the words of an
//! attribute. Like Rust, every alternative of an or-pattern binds the same
//! names, and no name is bound twice by one pattern or by the parameters of
//! one function.

use std::mem;

use super::cst::{Node, Token};
use super::kind::SyntaxKind as K;
use super::patterns::{is_part, is_pattern};
use super::when;
use crate::diagnostics::{Diagnostic, codes};
use crate::source::{FileId, Span};

pub fn check(
    tree: &Node,
    src: &str,
    file: FileId,
    allow_trailing_attribute: bool,
) -> Vec<Diagnostic> {
    let mut v = Validator {
        src,
        file,
        allow_trailing_attribute,
        top_level: true,
        errors: Vec::new(),
        names: Vec::new(),
        bound: Vec::new(),
    };
    v.walk(tree, Place::Plain);
    v.errors
}

struct Validator<'a> {
    src: &'a str,
    file: FileId,
    allow_trailing_attribute: bool,
    /// Whether the current container holds top-level module declarations
    /// (`SourceFile`, or `Members` of a top-level `InlineModuleDecl` / `RecGroup`).
    top_level: bool,
    errors: Vec<Diagnostic>,
    /// Reusable buffer of unique bound names in the current pattern group.
    names: Vec<Token>,
    /// Reusable buffer of names extracted from the current pattern.
    bound: Vec<Token>,
}

/// What the statements of a block are.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Place {
    Plain,
    /// The declarations of a `rec { … }` group.
    RecGroup,
    /// The statements of `do { … }`.
    Do,
    /// The clauses of a `for`.
    For,
    /// The value block of a binding, assignment, record field or proof.
    ValueBlock,
}

impl Validator<'_> {
    fn walk(&mut self, node: &Node, place: Place) {
        let mut let_has_params = false;
        match node.kind {
            K::MatchArm | K::BindStmt => {
                if let Some(pattern) = node.nodes().find(|n| is_pattern(n.kind)) {
                    self.group_one(pattern);
                }
            }
            K::FunExpr | K::Params | K::UseStmt => {
                self.group_children(node);
            }
            // `let name params`: the name is not a pattern binding next to its params
            K::LetDecl => {
                let_has_params = node.nodes().any(|n| n.kind == K::Params);
                if !let_has_params && let Some(pattern) = node.nodes().find(|n| is_pattern(n.kind))
                {
                    self.group_one(pattern);
                }
            }
            K::BinExpr => {
                // down a chain of operators in a loop: its nodes, then its operands
                let (spine, left) = node.left_spine();
                for (depth, n) in spine.iter().enumerate() {
                    self.unmixed(n);
                    let place = if depth == 0 { place } else { Place::Plain };
                    if let Some(first) = n.nodes().next() {
                        self.child(n, 0, first, place);
                    }
                }
                self.walk(left, Place::Plain);
                for (depth, n) in spine.iter().enumerate().rev() {
                    let place = if depth == 0 { place } else { Place::Plain };
                    for (index, child) in n.nodes().enumerate().skip(1) {
                        self.child(n, index, child, place);
                        self.walk(child, Place::Plain);
                    }
                }
                return;
            }
            _ => {}
        }
        for (index, child) in node.nodes().enumerate() {
            self.child(node, index, child, place);
            let inner = match (node.kind, child.kind) {
                (K::RecGroup, K::Members) => Place::RecGroup,
                (K::DoExpr, K::Block) => Place::Do,
                (K::ForExpr, K::Block) if index == 0 => Place::For,
                (K::LetDecl, K::Block)
                    if !let_has_params && !super::validate_let_else::is_fallback(node, child) =>
                {
                    Place::ValueBlock
                }
                (K::AssignStmt | K::RecordField | K::ProofDecl, K::Block) => Place::ValueBlock,
                _ => Place::Plain,
            };
            let outer_top = self.top_level;
            self.top_level = outer_top
                && matches!(
                    (node.kind, child.kind),
                    (
                        K::SourceFile | K::Members,
                        K::InlineModuleDecl | K::RecGroup | K::ForeignGroup
                    ) | (
                        K::InlineModuleDecl | K::RecGroup | K::ForeignGroup,
                        K::Members
                    )
                );
            self.walk(child, inner);
            self.top_level = outer_top;
        }
    }

    /// What `child`, at `index` among the children of `node`, is checked for
    /// before the walk goes into it.
    fn child(&mut self, node: &Node, index: usize, child: &Node, place: Place) {
        if child.kind == K::Attribute {
            let next = node
                .nodes()
                .skip(index + 1)
                .find(|n| n.kind != K::Attribute);
            let before_module_header = node.kind == K::SourceFile
                && matches!(
                    next.map(|n| n.kind),
                    Some(K::ModuleHeader | K::ModuleApplyDecl)
                )
                && !node
                    .nodes()
                    .take(index)
                    .any(|n| matches!(n.kind, K::ModuleHeader | K::ModuleApplyDecl));
            let duplicate_when = node
                .nodes()
                .take(index)
                .any(|n| n.kind == K::Attribute && when::is_when(n, self.src));
            let placement = if node.kind == K::ForeignMeta {
                super::validate_attrs::Placement::ForeignMeta
            } else if node.kind == K::RecordTypeField {
                super::validate_attrs::Placement::RecordField
            } else if node.kind == K::Variant {
                super::validate_attrs::Placement::Variant
            } else if self.top_level && place == Place::RecGroup {
                super::validate_attrs::Placement::RecGroup
            } else if self.top_level {
                super::validate_attrs::Placement::TopLevel {
                    before_module_header,
                    duplicate_when,
                }
            } else {
                super::validate_attrs::Placement::Nested
            };
            super::validate_attrs::check(
                self.src,
                self.file,
                self.allow_trailing_attribute,
                placement,
                child,
                next,
                &mut self.errors,
            );
        }
        if child.kind == K::LetDecl {
            if child.has_token(K::ElseKw) {
                super::validate_let_else::check(
                    self.file,
                    child,
                    node.kind == K::Block,
                    place,
                    &mut self.errors,
                );
            } else {
                self.mutable(child, node.kind == K::Block, place);
                self.lazy(child, node.kind == K::Block, place);
            }
            super::validate_native::check(self.file, child, self.top_level, &mut self.errors);
        }
        if child.kind == K::DeferStmt {
            super::validate_defer::check(
                self.src,
                self.file,
                node,
                index,
                child,
                place,
                &mut self.errors,
            );
        }
    }

    /// `x |> f <| y` and `f >> g << h`: operators of opposite directions read
    /// either way, so an operand of one that is the other needs parentheses.
    fn unmixed(&mut self, node: &Node) {
        let operator = |n: &Node| n.child_tokens().find(|t| t.kind.is_binary_op());
        let Some(outer) = operator(node) else {
            return;
        };
        let (opposite, message) = match outer.kind {
            K::LtPipe => (K::PipeGt, "`<|` and `|>` do not mix: add parentheses"),
            K::PipeGt => (K::LtPipe, "`<|` and `|>` do not mix: add parentheses"),
            K::GtGt => (K::LtLt, "`>>` and `<<` do not mix: add parentheses"),
            K::LtLt => (K::GtGt, "`>>` and `<<` do not mix: add parentheses"),
            _ => return,
        };
        let inner = node
            .nodes()
            .filter(|n| n.kind == K::BinExpr)
            .filter_map(operator)
            .find(|t| t.kind == opposite);
        if let Some(inner) = inner {
            self.errors.push(Diagnostic::error(
                codes::S007,
                message.to_owned(),
                Span::new(self.file, inner.start, inner.end),
            ));
        }
    }

    /// `let mut`: a variable of one name, a statement of an ordinary block.
    fn mutable(&mut self, decl: &Node, block: bool, place: Place) {
        let Some(kw) = decl.child_tokens().find(|t| t.kind == K::MutKw) else {
            return;
        };
        let message = if !block {
            "a definition of the module cannot be `mut`: only a local variable of a function can"
        } else if place == Place::Do {
            "a binding of `do` cannot be `mut`: its statements run in the functions `flat_map` takes"
        } else if place == Place::For {
            "a binding of `for` cannot be `mut`: bind it in the body"
        } else if decl.has_token(K::AssertKw) {
            "`let assert` cannot be `mut`: bind the names it matches, then a `let mut` of one"
        } else if decl.nodes().any(|n| n.kind == K::Params) {
            "a function cannot be `mut`: assign a `fun` to a `let mut` variable"
        } else if decl.has_token(K::RecKw) {
            "a recursive binding cannot be `mut`"
        } else if !decl.nodes().any(|n| n.kind == K::VarPat) {
            "only a name can be `mut`: bind the pattern, then a `let mut` of one name"
        } else {
            return;
        };
        self.errors.push(Diagnostic::error(
            codes::S016,
            message.to_owned(),
            Span::new(self.file, kw.start, kw.end),
        ));
    }

    /// `let lazy`: a binding of one name, a statement of an ordinary block,
    /// as `let mut` is.
    fn lazy(&mut self, decl: &Node, block: bool, place: Place) {
        let Some(kw) = decl.child_tokens().find(|t| t.kind == K::LazyKw) else {
            return;
        };
        let message = if !block {
            "a definition of the module cannot be `lazy`: build a `lazy { … }` where it is needed"
        } else if place == Place::Do {
            "a binding of `do` cannot be `lazy`: its statements run in the functions `flat_map` takes"
        } else if place == Place::For {
            "a binding of `for` cannot be `lazy`: bind it in the body"
        } else if decl.has_token(K::AssertKw) {
            "`let assert` cannot be `lazy`: bind the names it matches from a `let lazy` of one name"
        } else if decl.nodes().any(|n| n.kind == K::Params) {
            "a function cannot be `lazy`: it already runs only when it is called"
        } else if decl.has_token(K::RecKw) {
            "a recursive binding cannot be `lazy`"
        } else if !decl.nodes().any(|n| n.kind == K::VarPat) {
            "only a name can be `lazy`: bind the pattern after a `let lazy` of one name"
        } else {
            return;
        };
        self.errors.push(Diagnostic::error(
            codes::S016,
            message.to_owned(),
            Span::new(self.file, kw.start, kw.end),
        ));
    }

    /// Single pattern scope (fast path for `VarPat` which cannot duplicate itself).
    fn group_one(&mut self, pattern: &Node) {
        if pattern.kind == K::VarPat {
            return;
        }
        self.names.clear();
        self.add_pattern_bindings(pattern);
    }

    /// Patterns of a `FunExpr`, `Params` or `UseStmt` node sharing one scope.
    fn group_children(&mut self, parent: &Node) {
        self.names.clear();
        for pattern in parent.nodes() {
            if is_pattern(pattern.kind) {
                self.add_pattern_bindings(pattern);
            }
        }
    }

    fn add_pattern_bindings(&mut self, pattern: &Node) {
        if pattern.kind == K::VarPat {
            if let Some(name) = idents(pattern).next() {
                self.record_binding(name);
            }
            return;
        }
        let mut bound = mem::take(&mut self.bound);
        bound.clear();
        self.collect_bindings(pattern, &mut bound);
        for &name in &bound {
            self.record_binding(name);
        }
        self.bound = bound;
    }

    fn record_binding(&mut self, name: Token) {
        let text = name.text(self.src);
        if self.names.iter().any(|n| n.text(self.src) == text) {
            self.error(
                name.start,
                name.end,
                format!("`{text}` is bound more than once in the same pattern"),
            );
        } else {
            self.names.push(name);
        }
    }

    /// Names bound by a pattern, in source order.
    fn collect_bindings(&mut self, node: &Node, out: &mut Vec<Token>) {
        match node.kind {
            K::VarPat => {
                if let Some(tok) = idents(node).next() {
                    out.push(tok);
                }
            }
            // `{ field }` binds `field`; `{ field = p }` binds what `p` binds
            K::RecordPatField if !node.has_token(K::Eq) => {
                if let Some(tok) = idents(node).next() {
                    out.push(tok);
                }
            }
            K::OrPat => {
                let first = self.alternatives(node);
                out.extend(first);
            }
            _ => {
                for child in node.nodes() {
                    if is_part(child.kind) {
                        self.collect_bindings(child, out);
                    }
                }
            }
        }
    }

    fn alternatives(&mut self, node: &Node) -> Vec<Token> {
        let alternatives: Vec<&Node> = node.nodes().collect();
        let sets: Vec<Vec<Token>> = alternatives
            .iter()
            .map(|a| {
                let mut set = Vec::new();
                self.collect_bindings(a, &mut set);
                set
            })
            .collect();
        let first = sets.first().cloned().unwrap_or_default();
        for (alternative, set) in alternatives.iter().zip(&sets).skip(1) {
            let missing: Vec<&str> = sets
                .iter()
                .flatten()
                .map(|t| t.text(self.src))
                .filter(|name| !set.iter().any(|t| t.text(self.src) == *name))
                .collect();
            let extra = set
                .iter()
                .map(|t| t.text(self.src))
                .find(|name| !first.iter().any(|t| t.text(self.src) == *name));
            if let Some(name) = missing.first().copied().or(extra) {
                let (start, end) = alternative.range();
                self.error(
                    start,
                    end,
                    format!(
                        "every alternative of an or-pattern must bind the same names; \
                         `{name}` is not bound by all of them"
                    ),
                );
            }
        }
        first
    }

    fn error(&mut self, start: u32, end: u32, message: String) {
        self.errors.push(Diagnostic::error(
            codes::S012,
            message,
            Span::new(self.file, start, end),
        ));
    }
}

fn idents(node: &Node) -> impl Iterator<Item = Token> + '_ {
    node.child_tokens().filter(|t| t.kind == K::Ident)
}
