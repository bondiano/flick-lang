//! Admission of a `type let rec`: every call of the function in its own
//! body passes, at one parameter chosen for all the calls, a part that a
//! `match` took apart from that same parameter, or the rest of a symbol
//! `Symbol.Uncons` gave. Index data are finite trees, so each call works on
//! a strictly smaller value and reduction ends.
//!
//! An explicit measure, checked by evidence that it decreases, is the place
//! to extend this; until then nothing else is admitted.

use flick_ir::Lang;

use super::{Checker, K, Node};
use crate::diagnostics::codes;
use crate::source::Span;
use crate::types::lang;
use crate::types::ty::{Body, Builtin, Ctor, Fun, Index, Pat, Term, Type};

/// What a name bound in the body is, for the recursion check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Size {
    /// The value of parameter `p`.
    Param(usize),
    /// A part taken apart from parameter `p`: strictly smaller than it.
    Below(usize),
    /// The function itself, bound by a `let` at its `n`th mention.
    Itself(usize),
    Unknown,
}

/// Why a recursive body is refused, with the mention of the function, in
/// source order, that the refusal is about.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Refusal {
    /// No parameter is smaller at every call; this call fails the parameter
    /// that most calls before it pass.
    NotSmaller(usize),
    /// The function is a value here: passed on, kept, or applied to fewer
    /// arguments than it takes.
    Escapes(usize),
}

/// The parameter each call of the function `module.name` in its own body
/// passes a smaller part of, `None` when it never calls itself, or why the
/// body is refused.
pub(crate) fn admits(body: &Body, module: &str, name: &str) -> Result<Option<usize>, Refusal> {
    let mut walk = Walk {
        module,
        name,
        arity: body.params.len(),
        env: Vec::new(),
        mentions: 0,
        calls: Vec::new(),
        escape: None,
    };
    for (p, pat) in body.params.iter().enumerate() {
        walk.bind(pat, Size::Param(p));
    }
    walk.term(&body.term);
    if let Some(at) = walk.escape {
        return Err(Refusal::Escapes(at));
    }
    let Some(&(first, _)) = walk.calls.first() else {
        return Ok(None);
    };
    let mut refused = (0, first);
    for p in 0..walk.arity.min(64) {
        let failing = walk
            .calls
            .iter()
            .position(|(_, smaller)| smaller >> p & 1 == 0);
        match failing {
            None => return Ok(Some(p)),
            Some(passed) if passed > refused.0 => refused = (passed, walk.calls[passed].0),
            Some(_) => {}
        }
    }
    Err(Refusal::NotSmaller(refused.1))
}

struct Walk<'a> {
    module: &'a str,
    name: &'a str,
    arity: usize,
    /// What each name bound around the term is, innermost last.
    env: Vec<Size>,
    /// How many times the body has named the function so far.
    mentions: usize,
    /// Each call with all its parameters: its mention, and a bit for each
    /// parameter it passes a smaller part of.
    // shortcut: only the first 64 parameters can decrease; a function with more never recurses
    calls: Vec<(usize, u64)>,
    /// The first mention of the function as a value.
    escape: Option<usize>,
}

impl Walk<'_> {
    fn local(&self, i: u32) -> Size {
        let at = self.env.len().checked_sub(1 + i as usize);
        at.map_or(Size::Unknown, |k| self.env[k])
    }

    fn named(&self, var: &str, names: &[(String, u32)]) -> Size {
        let bound = names.iter().find(|(n, _)| n == var);
        bound.map_or(Size::Unknown, |(_, i)| self.local(*i))
    }

    fn is_itself(&self, module: &str, name: &str) -> bool {
        module == self.module && name == self.name
    }

    fn mention(&mut self) -> usize {
        self.mentions += 1;
        self.mentions - 1
    }

    /// What an argument is: a name bound around it, or a value it computes.
    fn size(&self, term: &Term) -> Size {
        match term {
            Term::Var(i) => self.local(*i),
            Term::Ty(Type::Var(var), names) => self.named(var, names),
            _ => Size::Unknown,
        }
    }

    /// The function itself at `mention`, called with `count` arguments, of
    /// which those of the bits of `smaller` are smaller than their
    /// parameters, or used as a value.
    fn used(&mut self, mention: usize, count: usize, smaller: u64) {
        if count < self.arity {
            self.escape = Some(self.escape.map_or(mention, |first| first.min(mention)));
        } else {
            self.calls.push((mention, smaller));
        }
    }

    /// The bit of parameter `p` when `size` is smaller than it.
    fn bit(p: usize, size: Size) -> u64 {
        if size == Size::Below(p) && p < 64 {
            1 << p
        } else {
            0
        }
    }

    /// Binds the names of `pat`, matched against a value that is `size`.
    fn bind(&mut self, pat: &Pat, size: Size) {
        match pat {
            Pat::Var => self.env.push(size),
            Pat::Any | Pat::Or(_) => {}
            Pat::Con(_, fields) => {
                let inner = match size {
                    Size::Param(p) | Size::Below(p) => Size::Below(p),
                    _ => Size::Unknown,
                };
                for field in fields {
                    self.bind(field, inner);
                }
            }
        }
    }

    /// Binds the names of an arm of `match Symbol.Uncons s`, `s` parameter
    /// `p` or a part of it: the rest of `Some (c, rest)` is smaller.
    fn bind_uncons(&mut self, pat: &Pat, p: usize) {
        if let Pat::Con(Ctor::Member { module, name }, fields) = pat
            && lang::is(Lang::RowSome, module, name)
            && let [Pat::Con(Ctor::Tuple(2), parts)] = fields.as_slice()
        {
            self.bind(&parts[0], Size::Unknown);
            self.bind(&parts[1], Size::Below(p));
        } else {
            self.bind(pat, Size::Unknown);
        }
    }

    /// The parameter `subject` takes the first scalar of, when it is the
    /// primitive `Symbol.Uncons` applied to a parameter or a part of one.
    fn uncons(&self, subject: &Term) -> Option<usize> {
        let Term::App(f, arg) = subject else {
            return None;
        };
        match (&**f, self.size(arg)) {
            (Term::Builtin(Builtin::Row(Lang::SymbolUncons)), Size::Param(p) | Size::Below(p)) => {
                Some(p)
            }
            _ => None,
        }
    }

    /// The function itself, when `term` names it or a `let` bound to it.
    fn itself(&mut self, term: &Term) -> Option<usize> {
        match term {
            Term::Let { module, name } if self.is_itself(module, name) => Some(self.mention()),
            Term::Var(i) => match self.local(*i) {
                Size::Itself(at) => Some(at),
                _ => None,
            },
            _ => None,
        }
    }

    fn term(&mut self, term: &Term) {
        match term {
            Term::App(..) => self.spine(term),
            Term::Let { .. } | Term::Var(_) => {
                if let Some(at) = self.itself(term) {
                    self.used(at, 0, 0);
                }
            }
            Term::Builtin(_) | Term::Lit(_) => {}
            Term::Ty(ty, names) => self.ty(ty, names),
            Term::List(items) | Term::Tuple(items) => items.iter().for_each(|t| self.term(t)),
            Term::Lam(lam) => {
                let mark = self.env.len();
                self.bind(&lam.pat, Size::Unknown);
                self.term(&lam.body);
                self.env.truncate(mark);
            }
            Term::If(condition, yes, no) => {
                self.term(condition);
                self.term(yes);
                self.term(no);
            }
            Term::Match(subject, arms) => {
                self.term(subject);
                let size = self.size(subject);
                let uncons = self.uncons(subject);
                for (pat, arm) in arms {
                    let mark = self.env.len();
                    match uncons {
                        Some(p) => self.bind_uncons(pat, p),
                        None => self.bind(pat, size),
                    }
                    self.term(arm);
                    self.env.truncate(mark);
                }
            }
            Term::Local(pat, value, rest) => {
                // `let again = F` is followed to the calls of `again`
                let size = if let Some(at) = self.itself(value) {
                    Size::Itself(at)
                } else {
                    self.term(value);
                    self.size(value)
                };
                let mark = self.env.len();
                self.bind(pat, size);
                self.term(rest);
                self.env.truncate(mark);
            }
            Term::Op(_, a, b, _) => {
                self.term(a);
                self.term(b);
            }
        }
    }

    /// `f a b`: a call of the function itself, or of anything else.
    fn spine(&mut self, term: &Term) {
        let mut args = Vec::new();
        let mut head = term;
        while let Term::App(f, arg) = head {
            args.push(&**arg);
            head = f;
        }
        args.reverse();
        let itself = self.itself(head);
        if itself.is_none() {
            self.term(head);
        }
        for arg in &args {
            self.term(arg);
        }
        if let Some(at) = itself {
            let mut smaller = 0;
            for (p, arg) in args.iter().enumerate() {
                smaller |= Self::bit(p, self.size(arg));
            }
            self.used(at, args.len(), smaller);
        }
    }

    /// The calls a type written in the body holds.
    fn ty(&mut self, ty: &Type, names: &[(String, u32)]) {
        let (itself, args) = match ty {
            Type::Index(index) => match &**index {
                Index::Apply {
                    fun: Fun::Let { module, name },
                    args,
                } if self.is_itself(module, name) => (Some(self.mention()), args.iter().collect()),
                _ => (None, Vec::new()),
            },
            Type::App { .. } | Type::Var(_) => match ty.spine() {
                (Type::Var(var), args) => match self.named(var, names) {
                    Size::Itself(at) => (Some(at), args),
                    _ => (None, Vec::new()),
                },
                _ => (None, Vec::new()),
            },
            _ => (None, Vec::new()),
        };
        let Some(at) = itself else {
            ty.for_each_child(&mut |child| self.ty(child, names));
            return;
        };
        for arg in &args {
            self.ty(arg, names);
        }
        let mut smaller = 0;
        for (p, arg) in args.iter().enumerate() {
            if let Type::Var(var) = arg {
                smaller |= Self::bit(p, self.named(var, names));
            }
        }
        self.used(at, args.len(), smaller);
    }
}

impl Checker<'_> {
    /// Whether the body of the `type let rec` `name` may be kept to reduce;
    /// a refusal is reported at the mention of `name` it is about.
    pub(super) fn admits_recursion(&mut self, decl: &Node, name: &str, body: &Body) -> bool {
        let module = self.env.module.clone();
        let (code, at, message) = match admits(body, &module, name) {
            Ok(_) => return true,
            Err(Refusal::NotSmaller(at)) => (
                codes::T103,
                at,
                format!(
                    "`{name}` calls itself here without a smaller argument: pass a part a `match` takes from the same parameter at every call"
                ),
            ),
            Err(Refusal::Escapes(at)) => (
                codes::T104,
                at,
                format!(
                    "`{name}` is a value here, in its own definition: a `type let rec` only calls itself with all its parameters"
                ),
            ),
        };
        let mut found = Vec::new();
        for body in decl.nodes().filter(|n| n.kind == K::TypeBlock) {
            self.mentions(body, name, &mut found);
        }
        let span = found
            .get(at)
            .copied()
            .unwrap_or_else(|| self.signature_name_span(decl));
        self.error(code, span, message);
        false
    }

    /// Where `node` names `name`, in source order: the order in which
    /// [`admits`] counts the mentions of the checked body.
    fn mentions(&self, node: &Node, name: &str, found: &mut Vec<Span>) {
        if node.kind == K::NameType && !node.has_token(K::Dot) {
            for token in node.child_tokens() {
                if token.kind == K::Con && token.text(self.text) == name {
                    found.push(Span::new(self.file, token.start, token.end));
                }
            }
        }
        for child in node.nodes() {
            self.mentions(child, name, found);
        }
    }
}

#[cfg(test)]
#[path = "termination_tests.rs"]
mod tests;
