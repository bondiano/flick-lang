//! The evidence of an index lemma as data: what a prover exports and a
//! reader replays. A term is a number, a parameter `"x0"` by its slot, or a
//! name applied to terms, `["Add", "x0", 0]`. Serde refuses a rule or a shape
//! this file does not name.

use std::collections::BTreeMap;

use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use serde_json::{Value, json};

use super::super::values::{applied, cons, index, succ};
use super::Definitions;
use crate::types::{Fun, Index, Type};

/// An index term. `Succ` of a number is a number, so equal terms are equal
/// values.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Term {
    Var(usize),
    /// The place a congruence fills.
    Hole,
    Nat(u64),
    App(String, Vec<Term>),
}

/// What a parameter of a lemma ranges over.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub(super) enum Dom {
    Nat,
    /// Lists of any terms.
    List,
    /// Any term. It has no induction rule, and no lemma about a natural or a
    /// list takes it.
    Any,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Statement {
    pub(super) params: Vec<Dom>,
    pub(super) left: Term,
    pub(super) right: Term,
}

/// A step of a reduction: a call of a definition, or the arm a `match` takes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub(super) enum Event {
    Call(String),
    Arm(usize),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase", deny_unknown_fields)]
pub(super) enum Proof {
    /// The sides convert: their reductions, step by step.
    Conv(Vec<Event>, Vec<Event>),
    Symm(Box<Proof>),
    /// `left = mid` and `mid = right`.
    Trans(Term, Box<Proof>, Box<Proof>),
    /// `left = right` under `context`.
    Cong {
        context: Term,
        left: Term,
        right: Term,
        proof: Box<Proof>,
    },
    /// The hypothesis of an induction, at the index it is used at.
    Hyp(Term),
    /// A lemma before this one, at these arguments.
    Use(usize, Vec<Term>),
    /// Induction on a parameter, one branch for each constructor.
    Ind(usize, Vec<(String, Proof)>),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Lemma {
    pub(super) statement: Statement,
    pub(super) proof: Proof,
}

/// The definitions a proof reduces, each with its digest, and the lemmas in
/// the order they are proved.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Evidence {
    pub(super) definitions: BTreeMap<String, String>,
    pub(super) lemmas: Vec<Lemma>,
}

impl Term {
    pub(super) fn app(name: &str, args: impl IntoIterator<Item = Term>) -> Self {
        Term::App(name.to_owned(), args.into_iter().collect())
    }

    pub(super) fn succ(self) -> Self {
        match self {
            Term::Nat(n) => Term::Nat(n + 1),
            other => Term::app("Succ", [other]),
        }
    }

    /// `self` with what `leaf` gives for each variable and hole.
    fn replace(&self, leaf: &dyn Fn(&Term) -> Option<Term>) -> Term {
        match self {
            Term::App(name, args) => {
                let mut args: Vec<Term> = args.iter().map(|a| a.replace(leaf)).collect();
                match args.pop() {
                    Some(n) if name == "Succ" && args.is_empty() => n.succ(),
                    last => {
                        args.extend(last);
                        Term::App(name.clone(), args)
                    }
                }
            }
            _ => leaf(self).unwrap_or_else(|| self.clone()),
        }
    }

    /// `self` with `value` for the parameter `slot`.
    pub(super) fn put(&self, slot: usize, value: &Term) -> Term {
        self.replace(&|t| (*t == Term::Var(slot)).then(|| value.clone()))
    }

    /// A side of a lemma at `args`.
    pub(super) fn instance(&self, args: &[Term]) -> Term {
        self.replace(&|t| match t {
            Term::Var(slot) => args.get(*slot).cloned(),
            _ => None,
        })
    }

    pub(super) fn fill(&self, value: &Term) -> Term {
        self.replace(&|t| (*t == Term::Hole).then(|| value.clone()))
    }

    /// Whether every variable is one of the first `n` parameters.
    pub(super) fn scoped(&self, n: usize) -> bool {
        match self {
            Term::Var(slot) => *slot < n,
            Term::Hole => false,
            Term::Nat(_) => true,
            Term::App(_, args) => args.iter().all(|a| a.scoped(n)),
        }
    }

    /// The type the kernel reduces for `self`.
    pub(super) fn ty(&self, definitions: &Definitions) -> Option<Type> {
        Some(match self {
            Term::Var(slot) => Type::Var(format!("x{slot}")),
            Term::Hole => return None,
            Term::Nat(n) => index(Index::Int(i128::from(*n))),
            Term::App(name, args) => {
                let mut args = (args.iter())
                    .map(|a| a.ty(definitions))
                    .collect::<Option<Vec<_>>>()?;
                match (name.as_str(), args.len()) {
                    ("Succ", 1) => succ(args.pop()?).ok()?,
                    ("Nil", 0) => index(Index::List(Vec::new())),
                    ("Cons", 2) => {
                        let tail = args.pop()?;
                        cons(args.pop()?, tail)
                    }
                    ("Succ" | "Nil" | "Cons", _) => return None,
                    _ => {
                        let module = definitions.module.clone();
                        let is_let = definitions.equations.iter().any(|e| e.name == *name);
                        let head = if is_let {
                            applied(Fun::Let {
                                module,
                                name: name.clone(),
                            })
                        } else {
                            Type::con(&module, name)
                        };
                        Type::apps(head, args)
                    }
                }
            }
        })
    }

    fn read(value: &Value) -> Option<Term> {
        Some(match value {
            Value::Number(n) => Term::Nat(n.as_u64()?),
            Value::String(s) if s == "_" => Term::Hole,
            Value::String(s) => Term::Var(s.strip_prefix('x')?.parse().ok()?),
            Value::Array(items) => {
                let (name, args) = items.split_first()?;
                let args = args.iter().map(Term::read).collect::<Option<Vec<_>>>()?;
                Term::App(name.as_str()?.to_owned(), args).replace(&|_| None)
            }
            _ => return None,
        })
    }

    fn write(&self) -> Value {
        match self {
            Term::Var(slot) => json!(format!("x{slot}")),
            Term::Hole => json!("_"),
            Term::Nat(n) => json!(n),
            Term::App(name, args) => {
                let args = args.iter().map(Term::write);
                Value::Array([json!(name)].into_iter().chain(args).collect())
            }
        }
    }
}

impl Serialize for Term {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.write().serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for Term {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let value = Value::deserialize(deserializer)?;
        Term::read(&value).ok_or_else(|| D::Error::custom(format!("{value} is no index term")))
    }
}
