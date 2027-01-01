//! The project written as Lean source, in the terms of `Formal/Contract/`.

use std::cell::RefCell;
use std::fmt::Write as _;

use flick_ir::Dict;

use super::{Answer, Project, Value, lang_types};
use crate::logic::contract::lean::{int, is_operator, leaf, list, range};
use crate::logic::contract::{
    ContractFailure, ContractSpec, IntBinOp, IntCmpOp, Pat, PathCert, Term, TermKind,
};
use crate::logic::{Ctor, Data, Def, TUPLES, Ty};
use crate::source::Span;
use crate::types::lang::{self, Lang};

/// How the kernel begins to name a missing part of a certificate, and its name
/// in the model.
const OBLIGATIONS: [(&str, &str); 26] = [
    (
        "expected a `Range` certificate for `Int` arithmetic",
        ".range",
    ),
    (
        "expected a `Range` certificate for `Int` argument",
        ".argument",
    ),
    ("invalid lower `Int` range certificate", ".lowerBound"),
    ("invalid upper `Int` range certificate", ".upperBound"),
    ("expected `Dead(Trivial)`", ".contradiction"),
    (
        "expected a `Branch` certificate for conditional split",
        ".ifBranches",
    ),
    (
        "expected a `Branch` certificate for `Bool` match",
        ".boolBranches",
    ),
    (
        "expected a `Branch` certificate for pattern",
        ".patternBranches",
    ),
    (
        "expected a `Branch` certificate for disjunction",
        ".orBranches",
    ),
    (
        "expected a `Branch` certificate for negated conj",
        ".andBranches",
    ),
    ("expected a `Branch` certificate for `!=`", ".neBranches"),
    ("expected a `MatchData` certificate", ".constructors"),
    (
        "expected a `Dead` certificate for an unreach",
        ".fallthrough",
    ),
    ("invalid `Dead` certificate for match", ".fallthroughLive"),
    ("expected a `Call` certificate", ".call"),
    (
        "expected `Leaf(Trivial)` certificate for tautology",
        ".tautology",
    ),
    ("invalid linear inequality refutation", ".fact"),
    ("invalid `!=` refutation certificate", ".ne"),
    ("invalid refutation certificate for unsat", ".impossible"),
    ("expected a `Leaf` certificate", ".leaf"),
    (
        "expected an `And` certificate of two bounds",
        ".conjunction",
    ),
    (
        "expected an `And` certificate for conjunction",
        ".conjunction",
    ),
    (
        "expected an `And` certificate for multiple callee",
        ".preconditions",
    ),
    (
        "expected an `And` certificate for multiple post",
        ".postconditions",
    ),
    (
        "expected `Leaf(Trivial)` certificate for empty pre",
        ".preconditions",
    ),
    (
        "expected `Leaf(Trivial)` certificate for empty post",
        ".postconditions",
    ),
];

/// The number of each name, in the order the replay meets them.
#[derive(Default)]
pub(crate) struct Names(RefCell<Vec<String>>);

impl Names {
    pub(crate) fn id(&self, name: &str) -> usize {
        let mut names = self.0.borrow_mut();
        if let Some(i) = names.iter().position(|n| n == name) {
            return i;
        }
        names.push(name.to_owned());
        names.len() - 1
    }

    /// A name of a project's module; the changed projects have those of the
    /// unchanged one.
    pub(crate) fn global(&self, module: &str, name: &str) -> usize {
        let module = match module.split_once('.') {
            Some((project, file)) if project.starts_with("Shop") => format!("Shop.{file}"),
            _ => module.to_owned(),
        };
        self.id(&format!("{module}.{name}"))
    }

    pub(super) fn table(&self) -> String {
        let mut out = String::new();
        for (i, name) in self.0.borrow().iter().enumerate() {
            let _ = writeln!(out, "- {i}: `{name}`");
        }
        out
    }

    /// The table as a Lean list, which Lean can then check.
    #[cfg(feature = "native-project")]
    pub(crate) fn list(&self) -> String {
        let numbered: Vec<_> = self.0.borrow().iter().cloned().enumerate().collect();
        lines(&numbered, |(i, name)| format!("/- {i} -/ {name:?}"))
    }

    pub(crate) fn ty(&self, ty: &Ty) -> String {
        match ty {
            Ty::Int => ".int".to_owned(),
            Ty::Bool => ".bool".to_owned(),
            Ty::Rigid(a) => format!("(.rigid {})", self.id(a)),
            Ty::Fun(a, b) => format!("(.fn {} {})", self.ty(a), self.ty(b)),
            Ty::Refused(_) => ".refused".to_owned(),
            Ty::Data { module, args, .. } if module == TUPLES => {
                format!("(.tuple {})", list(args, |t| self.ty(t)))
            }
            Ty::Data { module, name, args } => {
                let unit = lang::item(Lang::Unit);
                if (module, name) == (&unit.module, &unit.name) {
                    return ".unit".to_owned();
                }
                let id = self.global(module, name);
                format!("(.data {id} {})", list(args, |t| self.ty(t)))
            }
        }
    }

    pub(crate) fn ctor(&self, c: &Ctor) -> String {
        if c.module == TUPLES {
            return format!("(.tuple {})", c.arity);
        }
        let ty = self.global(&c.module, &c.ty);
        format!("(.data {ty} {} {})", self.id(&c.name), c.arity)
    }

    fn pat(&self, pat: &Pat) -> String {
        match pat {
            Pat::Wild => ".wild".to_owned(),
            Pat::Bind(x) => format!("(.bind {})", self.id(x)),
            Pat::Int(n) => format!("(.int {})", int(*n)),
            Pat::Bool(b) => format!("(.bool {b})"),
            Pat::Unit => ".unit".to_owned(),
            Pat::Con(c, args) => {
                format!("(.con {} {})", self.ctor(c), list(args, |p| self.pat(p)))
            }
        }
    }

    pub(crate) fn def(&self, def: &Def) -> String {
        match def {
            Def::Value { module, name } => format!("(.value {})", self.global(module, name)),
            Def::Method { dict, name } => {
                let Dict::Instance {
                    module, name: of, ..
                } = dict
                else {
                    panic!("no name for the instance `{dict:?}`");
                };
                let kind = if is_operator(def, &lang_types()) {
                    "operator"
                } else {
                    "method"
                };
                format!("(.{kind} {})", self.global(module, &format!("{of}.{name}")))
            }
        }
    }

    pub(crate) fn term(&self, term: &Term) -> String {
        let two =
            |name: &str, a: &Term, b: &Term| format!("(.{name} {} {})", self.term(a), self.term(b));
        match &term.kind {
            TermKind::Var(x) => format!("(.var {})", self.id(x)),
            TermKind::IntLit(n) => format!("(.int {})", int(*n)),
            TermKind::BoolLit(b) => format!("(.bool {b})"),
            TermKind::UnitLit => ".unit".to_owned(),
            TermKind::IntBin(IntBinOp::Add, a, b) => two("add", a, b),
            TermKind::IntBin(IntBinOp::Sub, a, b) => two("sub", a, b),
            TermKind::IntNeg(a) => format!("(.neg {})", self.term(a)),
            TermKind::IntCmp(op, a, b) => {
                let op = match op {
                    IntCmpOp::Eq => "eq",
                    IntCmpOp::Ne => "ne",
                    IntCmpOp::Lt => "lt",
                    IntCmpOp::Le => "le",
                    IntCmpOp::Gt => "gt",
                    IntCmpOp::Ge => "ge",
                };
                two(&format!("cmp .{op}"), a, b)
            }
            TermKind::BoolEq { eq, lhs, rhs } => two(&format!("boolEq {eq}"), lhs, rhs),
            TermKind::TagEq { eq, lhs, rhs } => two(&format!("tagEq {eq}"), lhs, rhs),
            TermKind::And(a, b) => two("and", a, b),
            TermKind::Or(a, b) => two("or", a, b),
            TermKind::Not(a) => format!("(.not {})", self.term(a)),
            TermKind::If(c, t, e) => {
                format!("(.ite {} {} {})", self.term(c), self.term(t), self.term(e))
            }
            TermKind::Lam(x, t) => format!("(.lam {} {})", self.id(x), self.term(t)),
            TermKind::App {
                func,
                arg,
                arg_first,
            } => format!("(.app {} {} {arg_first})", self.term(func), self.term(arg)),
            TermKind::Con(c) => format!("(.con {})", self.ctor(c)),
            TermKind::Match(s, arms) => format!(
                "(.case {} {})",
                self.term(s),
                list(arms, |a| format!(
                    "({}, {})",
                    self.pat(&a.pat),
                    self.term(&a.body)
                ))
            ),
            TermKind::Let(x, v, b) => {
                format!("(.bind {} {} {})", self.id(x), self.term(v), self.term(b))
            }
            TermKind::Def(d) => format!("(.ref {})", self.def(d)),
        }
    }

    pub(crate) fn function(&self, spec: &ContractSpec, body: &Term) -> String {
        let clauses = |clauses: &[(Term, Span)]| lines(clauses, |(t, _)| self.term(t));
        format!(
            "  params := {}\n  result := {}\n  requires := {}\n  ensures := {}\n  body :=\n    {}\n",
            list(&spec.params, |(x, t)| format!(
                "({}, {})",
                self.id(x),
                self.ty(t)
            )),
            self.ty(&spec.result_ty),
            clauses(&spec.requires),
            clauses(&spec.ensures),
            self.term(body),
        )
    }

    pub(crate) fn function_id(&self, spec: &ContractSpec) -> usize {
        self.global(&spec.module, &spec.name)
    }

    pub(crate) fn data(&self, data: &Data) -> String {
        lines(
            &data.iter().collect::<Vec<_>>(),
            |((module, name), decl)| {
                format!(
                    "({}, {{ params := {}, ctors := {}, recursive := {} }})",
                    self.global(module, name),
                    list(&decl.params, |a| self.id(a).to_string()),
                    list(&decl.constructors, |(k, ts)| format!(
                        "({}, {})",
                        self.id(k),
                        list(ts, |t| self.ty(t))
                    )),
                    decl.recursive
                )
            },
        )
    }

    /// A certificate names a function without its module: `known` has its
    /// number.
    pub(crate) fn cert(&self, known: &dyn Fn(&str) -> usize, cert: &PathCert) -> String {
        let sub = |c: &PathCert| self.cert(known, c);
        match cert {
            PathCert::Dead(l) => format!("(.dead {})", leaf(l)),
            PathCert::Range { cert, next } => format!("(.range {} {})", range(cert), sub(next)),
            PathCert::Call { callee, pre, post } => {
                format!("(.call {} {} {})", known(callee), sub(pre), sub(post))
            }
            PathCert::Branch {
                then_branch,
                else_branch,
            } => format!("(.branch {} {})", sub(then_branch), sub(else_branch)),
            PathCert::MatchData { branches } => format!(
                "(.cases {})",
                list(branches, |(name, c)| format!(
                    "({}, {})",
                    self.id(name),
                    sub(c)
                ))
            ),
            PathCert::And(parts) => format!("(.all {})", list(parts, sub)),
            PathCert::Leaf(l) => format!("(.leaf {})", leaf(l)),
        }
    }

    pub(super) fn value(&self, shop: &Project, value: &Value) -> String {
        match value {
            Value::Bool(b) => format!("(.bool {b})"),
            Value::Int(n) => format!("(.int {})", int((*n).into())),
            Value::Con(name, args) => {
                let data = shop.data();
                let ((module, ty), _) = (data.iter())
                    .find(|(_, decl)| decl.constructors.iter().any(|(k, _)| k == name))
                    .expect("a constructor of the project");
                format!(
                    "(.con (.data {} {} {}) {})",
                    self.global(module, ty),
                    self.id(name),
                    args.len(),
                    list(args, |v| self.value(shop, v))
                )
            }
        }
    }

    /// What `Formal/Contract/State.lean` calls the answer of the kernel.
    pub(crate) fn answer(&self, known: &dyn Fn(&str) -> usize, answer: Answer) -> String {
        match answer {
            Ok(()) => ".ok .reached".to_owned(),
            Err(ContractFailure::Refused(r)) => {
                let name = quoted(&r.why).next();
                match name {
                    Some(name) if r.why.ends_with("so it cannot be assumed") => {
                        let id = known(name);
                        format!(".error (.refused (.unverified {id}))")
                    }
                    _ if r
                        .why
                        .starts_with("arithmetic inside an uncontracted helper") =>
                    {
                        ".error (.refused .helperArithmetic)".to_owned()
                    }
                    _ => panic!("no name for the refusal `{}`", r.why),
                }
            }
            Err(ContractFailure::Invalid { why, .. }) => {
                format!(".error (.invalid {})", self.obligation(known, &why))
            }
            Err(ContractFailure::Exhausted { .. }) => ".error .exhausted".to_owned(),
            Err(other) => panic!("the kernel searches for nothing: {other:?}"),
        }
    }

    fn obligation(&self, known: &dyn Fn(&str) -> usize, why: &str) -> String {
        let listed = OBLIGATIONS.iter().find(|(text, _)| why.starts_with(text));
        if let Some((_, name)) = listed {
            return (*name).to_owned();
        }
        let numbers: Vec<&str> = (why.split(|c: char| !c.is_ascii_digit()))
            .filter(|n| !n.is_empty())
            .collect();
        let names: Vec<&str> = quoted(why).collect();
        match (names.as_slice(), numbers.as_slice()) {
            ([found, expected], _) if why.starts_with("call certificate names") => {
                format!("(.callee {} {})", known(found), known(expected))
            }
            (_, [expected, found]) if why.contains(" postcondition sub-certificates") => {
                format!("(.postconditionCount {found} {expected})")
            }
            (_, [expected, found]) if why.contains(" precondition sub-certificates") => {
                format!("(.preconditionCount {found} {expected})")
            }
            (_, [found, expected]) if why.starts_with("`MatchData` certificate for") => {
                format!("(.constructorCount {found} {expected})")
            }
            ([_, found, expected, _], _) if why.starts_with("`MatchData` certificate branch") => {
                format!(
                    "(.constructorName {} {})",
                    self.id(found),
                    self.id(expected)
                )
            }
            _ => panic!("no name for the obligation `{why}`"),
        }
    }
}

/// A list with a line for each item.
pub(crate) fn lines<T>(items: &[T], show: impl Fn(&T) -> String) -> String {
    let each: Vec<String> = items.iter().map(|x| format!("\n    {}", show(x))).collect();
    format!("[{}]", each.join(","))
}

/// What `text` has between backticks.
fn quoted(text: &str) -> impl Iterator<Item = &str> {
    text.split('`').skip(1).step_by(2)
}
