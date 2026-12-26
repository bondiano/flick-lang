//! Type-level data and computation. A `Type` holds an index of a kind of
//! data (`Nat`, `Char`, a list) or a type-level function applied to fewer
//! arguments than it takes, as `Type::Index`. A member of a `kind` stays a
//! `Con` or an `App`, as constructors do. The checked body of a `type let`
//! is a [`Term`]: its names are de Bruijn indices, so equal terms are equal
//! up to the names their binders had.

use std::fmt;
use std::hash::{Hash, Hasher};
#[cfg(not(target_arch = "wasm32"))]
use std::ptr;
use std::sync::Arc;

use flick_ir::Lang;

use super::Type;

/// An index, or a function at the type level. An interface writes it as a
/// `Type` (see `index_serde`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Index {
    /// A number of kind `Nat` or `Int`.
    Int(i128),
    Char(char),
    List(Vec<Type>),
    /// `Cons head tail` whose tail is not a list yet.
    Cons(Box<Type>, Box<Type>),
    /// `Succ n` of a `Nat` that is not a number yet.
    Succ(Box<Type>),
    /// A function applied to `args`. With fewer than it takes it is a value;
    /// with as many it reduces, or waits for what it needs to be known.
    Apply {
        fun: Fun,
        args: Vec<Type>,
    },
}

/// What a type-level application applies.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Fun {
    /// A `type let` by its module and name.
    Let {
        module: String,
        name: String,
    },
    /// A `fun` with the values of the names around it.
    Closure {
        lam: Arc<Lam>,
        /// Shared, so that a closure kept in another's values is not copied.
        env: Arc<[Type]>,
    },
    /// An expression evaluated when it is needed: the argument of a call
    /// until the call's body selects it.
    Thunk {
        term: Arc<Term>,
        /// Shared, so that a thunk kept in another's values is not copied.
        env: Arc<[Type]>,
    },
    Builtin(Builtin),
}

/// The constructors of the built-in index kinds, and the operations of the
/// core library on records and symbols, as functions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Builtin {
    Succ,
    Cons,
    /// `Row.Labels`, `Row.MapTypes`, `Symbol.Append` and the others, by
    /// their lang item.
    Row(Lang),
}

/// `fun pat -> body`, one parameter.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Lam {
    pub pat: Pat,
    pub body: Term,
}

/// A checked type-level expression.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Term {
    /// A name bound around the expression: 0 is the innermost.
    Var(u32),
    Let {
        module: String,
        name: String,
    },
    Builtin(Builtin),
    /// A type written in the expression; each `Type::Var` it names that is
    /// bound around the expression stands for that binding's value.
    Ty(Type, Vec<(String, u32)>),
    Lit(Lit),
    List(Vec<Term>),
    Tuple(Vec<Term>),
    Lam(Arc<Lam>),
    App(Arc<Term>, Arc<Term>),
    If(Arc<Term>, Arc<Term>, Arc<Term>),
    /// The arms are tried in order.
    Match(Arc<Term>, Vec<(Pat, Term)>),
    /// `let pat = value`, then the rest of the block.
    Local(Pat, Arc<Term>, Arc<Term>),
    /// An operator; a comparison gives a member of `Truth` of the module
    /// named last, and arithmetic names `Nat` there when its result is
    /// one, whose subtraction stops at 0.
    Op(Op, Arc<Term>, Arc<Term>, String),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Lit {
    Int(i128),
    Char(char),
    Symbol(String),
}

impl fmt::Display for Lit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Lit::Int(n) => write!(f, "{n}"),
            Lit::Char(c) => write!(f, "{c:?}"),
            Lit::Symbol(s) => write!(f, "{s:?}"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
    And,
    Or,
}

/// A checked pattern: what coverage reads and what evaluation matches.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Pat {
    /// `_`.
    Any,
    /// A name, bound to what it matches.
    Var,
    Con(Ctor, Vec<Pat>),
    /// Alternatives, which bind no names.
    Or(Vec<Pat>),
}

/// The identity of a type-level constructor a pattern can match.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Ctor {
    /// A member of a `kind`.
    Member {
        module: String,
        name: String,
    },
    Zero,
    Succ,
    Nil,
    Cons,
    Tuple(usize),
    /// A literal of a kind with infinitely many values.
    Lit(Lit),
    /// A rigid type constructor, matched on a type.
    Type {
        module: String,
        name: String,
    },
    /// A `type let`, which no pattern can match.
    Let {
        module: String,
        name: String,
    },
}

impl Pat {
    /// How many names the pattern binds.
    pub fn binds(&self) -> usize {
        match self {
            Pat::Var => 1,
            Pat::Con(_, fields) => fields.iter().map(Pat::binds).sum(),
            Pat::Any | Pat::Or(_) => 0,
        }
    }
}

impl Index {
    /// The index with each type it holds rebuilt by `f`: its items, its
    /// arguments and the values a closure or a thunk keeps.
    #[must_use]
    pub fn map_types(&self, f: &mut dyn FnMut(&Type) -> Type) -> Index {
        let mut all = |ts: &[Type]| ts.iter().map(&mut *f).collect::<Vec<_>>();
        match self {
            Index::Int(_) | Index::Char(_) => self.clone(),
            Index::List(items) => Index::List(all(items)),
            Index::Cons(head, tail) => {
                let mut parts = all(&[(**head).clone(), (**tail).clone()]).into_iter();
                let (head, tail) = (parts.next().expect("head"), parts.next().expect("tail"));
                Index::Cons(Box::new(head), Box::new(tail))
            }
            Index::Succ(inner) => Index::Succ(Box::new(f(inner))),
            Index::Apply { fun, args } => {
                let fun = match fun {
                    Fun::Closure { lam, env } => Fun::Closure {
                        lam: lam.clone(),
                        env: all(env).into(),
                    },
                    Fun::Thunk { term, env } => Fun::Thunk {
                        term: term.clone(),
                        env: all(env).into(),
                    },
                    other => other.clone(),
                };
                Index::Apply {
                    fun,
                    args: all(args),
                }
            }
        }
    }

    /// Calls `f` on each type the index holds.
    pub fn for_each_type(&self, f: &mut dyn FnMut(&Type)) {
        match self {
            Index::Int(_) | Index::Char(_) => {}
            Index::List(items) => items.iter().for_each(f),
            Index::Cons(head, tail) => {
                f(head);
                f(tail);
            }
            Index::Succ(inner) => f(inner),
            Index::Apply { fun, args } => {
                if let Fun::Closure { env, .. } | Fun::Thunk { env, .. } = fun {
                    env.iter().for_each(&mut *f);
                }
                args.iter().for_each(f);
            }
        }
    }
}

/// The checked body of a `type let`: a pattern for each parameter, then
/// the expression, its names the parameters' bindings.
#[derive(Debug, Clone)]
pub struct Body {
    pub params: Vec<Pat>,
    pub term: Term,
    /// Byte span `[start, end]` of the `type let` name in its defining file.
    pub at: Option<[u32; 2]>,
    /// Pre-order branch/arm byte spans `[start, end]` of `If` and `Match` nodes in `term`.
    #[cfg(not(target_arch = "wasm32"))]
    pub branches: Vec<[u32; 2]>,
    /// Pre-order byte spans of the `App` nodes in `term`, one for each argument.
    /// An interface does not keep them.
    pub calls: Vec<[u32; 2]>,
}

impl PartialEq for Body {
    fn eq(&self, other: &Self) -> bool {
        self.params == other.params && self.term == other.term
    }
}

impl Eq for Body {}

impl Hash for Body {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.params.hash(state);
        self.term.hash(state);
    }
}

impl Body {
    /// Clears source spans so interface fingerprints ignore formatting edits.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn strip_spans(&mut self) {
        self.at = None;
        self.branches.clear();
        self.calls.clear();
    }

    /// Finds the byte span of the `index`-th branch/arm of `target` inside `self.term`.
    #[cfg(not(target_arch = "wasm32"))]
    #[must_use]
    pub fn branch_span(&self, target: &Term, index: usize) -> Option<[u32; 2]> {
        fn walk(
            node: &Term,
            cursor: &mut usize,
            branches: &[[u32; 2]],
            target: &Term,
            index: usize,
        ) -> Option<[u32; 2]> {
            let here = *cursor;
            let count = match node {
                Term::If(..) => 2,
                Term::Match(_, arms) => arms.len(),
                _ => 0,
            };
            *cursor += count;
            if count > 0 && (ptr::eq(node, target) || node == target) {
                return branches.get(here + index).copied();
            }
            match node {
                Term::List(items) | Term::Tuple(items) => items
                    .iter()
                    .find_map(|t| walk(t, cursor, branches, target, index)),
                Term::Lam(lam) => walk(&lam.body, cursor, branches, target, index),
                Term::App(f, a) | Term::Local(_, f, a) | Term::Op(_, f, a, _) => {
                    walk(f, cursor, branches, target, index)
                        .or_else(|| walk(a, cursor, branches, target, index))
                }
                Term::If(c, y, n) => walk(c, cursor, branches, target, index)
                    .or_else(|| walk(y, cursor, branches, target, index))
                    .or_else(|| walk(n, cursor, branches, target, index)),
                Term::Match(s, arms) => walk(s, cursor, branches, target, index).or_else(|| {
                    arms.iter()
                        .find_map(|(_, b)| walk(b, cursor, branches, target, index))
                }),
                Term::Var(_)
                | Term::Let { .. }
                | Term::Builtin(_)
                | Term::Ty(..)
                | Term::Lit(_) => None,
            }
        }
        let mut cursor = 0;
        walk(&self.term, &mut cursor, &self.branches, target, index)
    }
}
