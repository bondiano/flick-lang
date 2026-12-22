//! References to top-level names in declarations: every name that is not
//! bound locally by a parameter, pattern, `let` or `scope`; and the local
//! names nothing refers to.

use super::{Module, Namespace};
use crate::source::{FileId, Span};
use crate::syntax::attr::attr_parts;
use crate::syntax::cst::{Node, Token};
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::patterns::{binders, is_part, is_pattern};

#[derive(Debug)]
pub(crate) struct Reference {
    pub namespace: Namespace,
    /// `M` of `M.name`, `M.N` of `M.N.name`.
    pub qualifier: Option<String>,
    pub name: String,
    pub span: Span,
    /// Index of the top-level declaration it is in.
    pub top: usize,
}

/// A local name bound and never used, or a `let mut` never assigned.
#[derive(Debug)]
pub(super) struct Unused {
    pub name: String,
    pub span: Span,
    /// The first binder of the enclosing pattern. Equal names in that
    /// pattern are the same binding across alternatives.
    pub pattern: u32,
    /// Bound by a record pattern field without `=`: `{ name }`.
    pub punned: bool,
    /// For a `let mut` never assigned, the `mut ` to remove; `span` is its
    /// keyword.
    pub needless_mut: Option<Span>,
    pub mut_fix: bool,
    pub written: bool,
}

mod modules;
mod proofs;

pub(super) fn references(module: &Module) -> (Vec<Reference>, Vec<Unused>) {
    let mut walker = Walker {
        text: module.text,
        file: module.file,
        generated: module.generated,
        locals: Vec::new(),
        module_locals: Vec::new(),
        out: Vec::new(),
        unused: Vec::new(),
        used: Vec::new(),
        top: 0,
        proof: (false, Vec::new()),
    };
    for (i, decl) in module.tree.nodes().enumerate() {
        walker.top = i;
        walker.walk(decl);
    }
    // a pattern a block repeats binds its names once a copy: used if any copy is
    let Walker {
        out,
        mut unused,
        used,
        ..
    } = walker;
    let mut seen = Vec::new();
    unused.retain(|u| {
        let first = !seen.contains(&u.span);
        seen.push(u.span);
        first && !used.contains(&u.span.start)
    });
    (out, unused)
}

struct Local<'a> {
    name: &'a str,
    /// Whether a plugin generated it: only generated names see it.
    generated: bool,
    /// `None` for a name whose uses are not counted: a top-level `let`, a
    /// region of `scope`.
    /// Its token, whether it is punned, and its pattern’s first binder offset.
    binder: Option<(Token, bool, u32)>,
    used: bool,
    /// The `mut` of a `let mut`, and whether a statement assigns it.
    mutable: Option<(Token, bool)>,
    mut_fix: bool,
}

struct Walker<'a> {
    text: &'a str,
    file: FileId,
    generated: u32,
    locals: Vec<Local<'a>>,
    module_locals: Vec<&'a str>,
    out: Vec<Reference>,
    unused: Vec<Unused>,
    /// Where each binder that was used is written.
    used: Vec<u32>,
    top: usize,
    /// In a proof, and the proofs before it: rules and lemmas.
    proof: (bool, Vec<String>),
}

impl Walker<'_> {
    fn unpack(&mut self, node: &Node) {
        let mark = self.locals.len();
        let mut children = node.nodes();
        if let Some(source) = children.next() {
            self.walk(source);
        }
        let mut tokens = node.child_tokens();
        let payload = tokens
            .find(|t| t.kind == K::Comma)
            .and_then(|_| tokens.find(|t| t.kind == K::Ident));
        if let Some(payload) = payload {
            self.locals.push(Local {
                name: payload.text(self.text),
                generated: payload.start >= self.generated,
                binder: Some((payload, false, payload.start)),
                mutable: None,
                mut_fix: false,
                used: false,
            });
        }
        for child in children {
            self.walk(child);
        }
        self.release(mark);
    }

    /// The names of a `for`'s clauses scope over the clauses after them and
    /// the element.
    fn for_expr(&mut self, node: &Node) {
        let mut parts = node.nodes();
        for clause in parts.next().into_iter().flat_map(Node::nodes) {
            if clause.kind == K::LetDecl {
                self.let_decl(clause);
                continue;
            }
            for child in clause.nodes() {
                self.walk(child);
            }
            if clause.kind == K::BindStmt {
                self.bind_patterns(clause);
            }
        }
        for rest in parts {
            self.walk(rest);
        }
    }

    fn walk_attribute(&mut self, node: &Node) {
        if let Some(parts) = attr_parts(node, self.text)
            && !parts.namespaced
            && parts.name == "pure_impl"
            && let Some(tok) = node
                .child_tokens()
                .find(|t| t.start >= parts.name_end && t.kind == K::Ident)
        {
            self.out.push(Reference {
                namespace: Namespace::Value,
                qualifier: None,
                name: tok.text(self.text).to_owned(),
                span: Span::new(self.file, tok.start, tok.end),
                top: self.top,
            });
        }
    }

    fn walk(&mut self, node: &Node) {
        let mark = self.locals.len();
        match node.kind {
            K::ModuleSignatureArrow => {
                self.module_signature(node);
                return;
            }
            K::ModuleParamExpr | K::InlineModuleDecl
                if node.kind == K::ModuleParamExpr
                    || node.nodes().any(|n| n.kind == K::ModuleParamGroup) =>
            {
                self.module_parameterized(node);
                return;
            }
            K::ImportDecl => return,
            K::Attribute => {
                self.walk_attribute(node);
                return;
            }
            K::ForeignMeta => return self.foreign_meta(node),
            K::NativeOverride => return self.native_override(node),
            K::BinExpr => {
                // down a chain of operators in a loop: its left operand, then the others
                let (spine, left) = node.left_spine();
                self.walk(left);
                for child in spine.iter().rev().flat_map(|n| n.nodes().skip(1)) {
                    self.walk(child);
                }
                return;
            }
            K::ModuleHeader => {
                for child in node
                    .nodes()
                    .filter(|n| matches!(n.kind, K::ModuleParamGroup | K::ModuleResult))
                {
                    self.walk(child);
                }
                return;
            }
            K::NameExpr | K::ConPat => self.reference(node, Namespace::Constructor),
            K::NameType => self.reference(node, Namespace::Type),
            K::DerivingClause => return self.deriving(node),
            K::ProofDecl | K::LawDecl => return self.proof_decl(node),
            K::LetDecl => {
                // a top-level or member `let`: its names are not locals
                self.let_decl(node);
                self.locals.truncate(mark);
                return;
            }
            K::Block => {
                self.statements(node);
                self.release(mark);
                return;
            }
            K::UnpackExpr => {
                self.unpack(node);
                return;
            }
            K::ForExpr => {
                self.for_expr(node);
                self.release(mark);
                return;
            }
            K::FunExpr | K::MatchArm => self.bind_patterns(node),
            K::UseStmt => return self.use_stmt(node),
            K::TypeLetDecl | K::FunType | K::TypeArm | K::TypeLet => return self.type_level(node),
            K::AssignStmt => {
                // the target is not a use: a variable only assigned is unused
                if let Some(target) = node.nodes().next() {
                    if matches!(target.kind, K::FieldExpr | K::IndexExpr) {
                        self.walk(target);
                    } else if let Some(token) = target.child_tokens().find(|t| t.kind == K::Ident) {
                        self.assigned(token);
                    }
                }
                for value in node.nodes().skip(1) {
                    self.walk(value);
                }
                return;
            }
            K::ScopeExpr => {
                let name = node.child_tokens().find(|t| t.kind == K::Ident);
                self.locals.extend(name.map(|t| Local {
                    name: t.text(self.text),
                    generated: t.start >= self.generated,
                    binder: None,
                    mutable: None,
                    mut_fix: false,
                    used: false,
                }));
            }
            _ => {}
        }
        for child in node.nodes() {
            self.walk(child);
        }
        self.release(mark);
    }

    /// `use p <- e; rest` is `e (fun p -> rest)`: `e` cannot see `p`.
    fn use_stmt(&mut self, node: &Node) {
        let mark = self.locals.len();
        for part in node.nodes().filter(|n| n.kind != K::Block) {
            self.walk(part);
        }
        self.bind_patterns(node);
        for rest in node.nodes().filter(|n| n.kind == K::Block) {
            self.walk(rest);
        }
        self.release(mark);
    }

    fn foreign_meta(&mut self, meta: &Node) {
        for item in meta.nodes().filter(|n| n.kind == K::MetaItem) {
            if item
                .child_tokens()
                .find(|t| t.kind == K::Ident)
                .is_some_and(|t| t.text(self.text) == "catch")
            {
                for arg in item.nodes() {
                    self.walk(arg);
                }
            }
        }
    }

    fn native_override(&mut self, node: &Node) {
        // Only `catch <fn>` inside metadata carries a Flick value expression;
        // `when` tags and adapter keyword arguments (such as `signal`) are not names.
        for meta in node.nodes().filter(|n| n.kind == K::ForeignMeta) {
            self.foreign_meta(meta);
        }
    }

    /// The statements of a block: a `let` scopes over those after it.
    fn statements(&mut self, node: &Node) {
        for child in node.nodes() {
            if child.kind == K::LetDecl {
                self.let_decl(child);
            } else if child.kind == K::BindStmt {
                // `p <- e` of a `do` block: `e` cannot see `p`
                for part in child.nodes() {
                    self.walk(part);
                }
                self.bind_patterns(child);
            } else if child.kind == K::BindGroup {
                // `p <- a and q <- b`: neither value sees `p` or `q`
                for part in child.nodes().flat_map(Node::nodes) {
                    self.walk(part);
                }
                for bind in child.nodes() {
                    self.bind_patterns(bind);
                }
            } else {
                self.walk(child);
            }
        }
    }

    /// Leaves the scope of the locals above `mark`, noting those never used
    /// and the `let mut` never assigned.
    fn release(&mut self, mark: usize) {
        for local in self.locals.drain(mark..) {
            if let (Some((token, _, _)), true) = (local.binder, local.used) {
                self.used.push(token.start);
            }
            if let (Some((token, punned, pattern)), false) = (local.binder, local.used)
                && !local.name.starts_with('_')
                && !self.proof.0
            {
                self.unused.push(Unused {
                    name: local.name.to_owned(),
                    span: Span::new(self.file, token.start, token.end),
                    pattern,
                    punned,
                    needless_mut: None,
                    mut_fix: false,
                    written: local.mutable.is_some_and(|(_, assigned)| assigned),
                });
            }
            if let Some((kw, false)) = local.mutable {
                let after = &self.text[kw.end as usize..];
                let space = after.len() - after.trim_start_matches(' ').len();
                let end = kw.end + u32::try_from(space).expect("source fits in u32");
                self.unused.push(Unused {
                    name: local.name.to_owned(),
                    span: Span::new(self.file, kw.start, kw.end),
                    pattern: kw.start,
                    punned: false,
                    needless_mut: Some(Span::new(self.file, kw.start, end)),
                    mut_fix: local.mut_fix,
                    written: false,
                });
            }
        }
    }

    /// `name = …`: the innermost local `name` is assigned.
    fn assigned(&mut self, token: Token) {
        let name = token.text(self.text);
        let generated = token.start >= self.generated;
        let local =
            (self.locals.iter_mut().rev()).find(|l| l.name == name && l.generated == generated);
        if let Some(Local {
            mutable: Some((_, assigned)),
            ..
        }) = local
        {
            *assigned = true;
        }
    }

    fn bind(&mut self, pattern: &Node) {
        let mut names = Vec::new();
        binders(pattern, &mut names);
        let Some(first) = names.first().map(|t| t.start) else {
            return;
        };
        let mut puns = Vec::new();
        punned(pattern, &mut puns);
        self.locals.extend(names.into_iter().map(|t| Local {
            name: t.text(self.text),
            generated: t.start >= self.generated,
            binder: Some((t, puns.contains(&t.start), first)),
            used: false,
            mutable: None,
            mut_fix: false,
        }));
    }

    /// Walks a `let`, then leaves the names it binds in scope.
    fn let_decl(&mut self, node: &Node) {
        let pattern = node.nodes().find(|n| is_pattern(n.kind));
        let mark = self.locals.len();
        if node.has_token(K::RecKw)
            && let Some(pattern) = pattern
        {
            // a recursive function's own calls do not count as uses
            let mut names = Vec::new();
            binders(pattern, &mut names);
            self.locals.extend(names.into_iter().map(|t| Local {
                name: t.text(self.text),
                generated: t.start >= self.generated,
                binder: None,
                used: false,
                mutable: None,
                mut_fix: false,
            }));
        }
        for params in node.nodes().filter(|n| n.kind == K::Params) {
            self.bind_patterns(params);
        }
        for child in node.nodes() {
            self.walk(child);
        }
        self.release(mark);
        if let Some(pattern) = pattern {
            let mark = self.locals.len();
            self.bind(pattern);
            let mutable = node.child_tokens().find(|t| t.kind == K::MutKw);
            if let (Some(kw), [local]) = (mutable, &mut self.locals[mark..]) {
                local.mutable = Some((kw, false));
                local.mut_fix = !node.has_token(K::Colon);
            }
        }
    }

    /// A type-level binder: the constructors of its patterns are
    /// type-level names.
    fn type_level(&mut self, node: &Node) {
        for child in node.nodes() {
            if is_pattern(child.kind) || child.kind == K::Params {
                self.type_pattern(child);
            } else {
                self.walk(child);
            }
        }
    }

    fn type_pattern(&mut self, pattern: &Node) {
        if pattern.kind == K::ConPat {
            self.reference(pattern, Namespace::Type);
        }
        for child in pattern.nodes() {
            self.type_pattern(child);
        }
    }

    fn bind_patterns(&mut self, node: &Node) {
        for pattern in node.nodes().filter(|n| is_pattern(n.kind)) {
            self.bind(pattern);
        }
    }

    /// `name`, `Con`, `M.name`, `M.N.Con`; a lowercase type name is a type
    /// variable and refers to nothing.
    /// The classes a `deriving` clause names, each a path between commas,
    /// plus the strategy type after `via` when present.
    fn deriving(&mut self, clause: &Node) {
        let tokens: Vec<_> = (clause.child_tokens())
            .take_while(|t| t.kind != K::ViaKw)
            .filter(|t| matches!(t.kind, K::Con | K::Comma))
            .collect();
        for path in tokens.split(|t| t.kind == K::Comma) {
            let (Some(first), Some(last)) = (path.first(), path.last()) else {
                continue;
            };
            let parts: Vec<&str> = path.iter().map(|t| t.text(self.text)).collect();
            let Some((&name, qualifier)) = parts.split_last() else {
                continue;
            };
            self.out.push(Reference {
                namespace: Namespace::Type,
                qualifier: (!qualifier.is_empty()).then(|| qualifier.join(".")),
                name: name.to_owned(),
                span: Span::new(self.file, first.start, last.end),
                top: self.top,
            });
        }
        if clause.has_token(K::ViaKw) {
            for child in clause.nodes() {
                if child.kind != K::DerivingArgs {
                    self.walk(child);
                }
            }
        }
    }

    fn reference(&mut self, node: &Node, con_namespace: Namespace) {
        let tokens: Vec<_> = node
            .child_tokens()
            .take_while(|t| matches!(t.kind, K::Con | K::Ident | K::Dot))
            .filter(|t| t.kind != K::Dot)
            .collect();
        let (Some(first), Some(last)) = (tokens.first(), tokens.last()) else {
            return;
        };
        let span = Span::new(self.file, first.start, last.end);
        let parts: Vec<&str> = tokens.iter().map(|t| t.text(self.text)).collect();
        let Some((&name, qualifier)) = parts.split_last() else {
            return;
        };
        if qualifier
            .first()
            .is_some_and(|name| self.module_locals.contains(name))
        {
            return;
        }
        // a companion `T$schema` of generated code is a value, its token one
        let namespace = if last.kind == K::Con {
            con_namespace
        } else if con_namespace == Namespace::Type {
            return;
        } else {
            Namespace::Value
        };
        if qualifier.is_empty() {
            if self.is_rule(name, first.start >= self.generated) {
                return;
            }
            // every binder of the name in scope counts as used: the branches
            // of an or-pattern bind it once each
            let mut found = false;
            let generated = first.start >= self.generated;
            let seen = |l: &&mut Local| l.name == name && l.generated == generated;
            for local in self.locals.iter_mut().filter(seen) {
                local.used = true;
                found = true;
            }
            if found {
                return;
            }
        }
        self.out.push(Reference {
            namespace,
            qualifier: (!qualifier.is_empty()).then(|| qualifier.join(".")),
            name: name.to_owned(),
            span,
            top: self.top,
        });
    }
}

/// Starts of the names bound by record pattern fields without `=`.
fn punned(pattern: &Node, out: &mut Vec<u32>) {
    if pattern.kind == K::RecordPatField && !pattern.has_token(K::Eq) {
        out.extend(
            pattern
                .child_tokens()
                .find(|t| t.kind == K::Ident)
                .map(|t| t.start),
        );
    }
    for child in pattern.nodes().filter(|n| is_part(n.kind)) {
        punned(child, out);
    }
}
