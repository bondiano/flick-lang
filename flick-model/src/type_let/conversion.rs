//! Checked conversion certificates for `same_type` goals in the model
//! (`docs/formal/proofs.md` §2, `docs/formal/type-level.md`).
//!
//! A [`ConvCert`] carries both sides as written, the self-contained equation
//! table with digests, any transparent aliases, and the step-by-step reduction
//! trace of each side. [`check_conv`] replays reduction solely over those
//! equations, verifies digests, recursive admission, and exact step traces, and
//! rejects domain stops (`Verdict::OutsideDomain`) and budget exhaustion
//! (`Verdict::BudgetExhausted`) prior to any reflexivity check.

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::rc::Rc;

use flick_core::types::{self as fc, lang::Lang};

use super::admit::admits;
use super::reduce::{DEPTH, Reducer, STEPS};
use super::{Body, Stop, substitute};
use crate::check::map_type_children;
use crate::decls::Decls;
use crate::syntax::{Name, Path};
use crate::translate::types::index::GAP;
use crate::types::{Stage, Type};

/// Checked conversion certificate replayed independently of ambient `Decls`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConvCert {
    pub sides: [Type; 2],
    pub equations: Vec<Equation>,
    pub aliases: Vec<Alias>,
    pub trace: [Vec<Step>; 2],
}

/// An equation carried by a [`ConvCert`], pinned by [`digest`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Equation {
    pub path: Path,
    pub body: Rc<Body>,
    pub digest: String,
    pub recursive: bool,
}

impl Equation {
    pub fn new(path: Path, body: Rc<Body>, recursive: bool) -> Self {
        let digest = digest(&body);
        Self {
            path,
            body,
            digest,
            recursive,
        }
    }
}

/// A transparent alias carried by a [`ConvCert`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Alias {
    pub path: Path,
    pub params: Vec<Name>,
    pub body: Type,
}

/// One traced reduction event recorded in evaluation order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Call(Path),
    Arm(usize),
    Branch(bool),
    Op(fc::Op, Type),
    Prim(Lang, Type),
}

impl fmt::Display for Step {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Call(p) => write!(f, "call `{p}`"),
            Self::Arm(i) => write!(f, "match arm {}", i + 1),
            Self::Branch(yes) => write!(f, "if `{}` branch", if *yes { "then" } else { "else" }),
            Self::Op(op, val) => write!(f, "op `{op:?}` => `{val}`"),
            Self::Prim(lang, val) => write!(f, "prim `{lang:?}` => `{val}`"),
        }
    }
}

/// Outcome of independent conversion-certificate verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Proved,
    Disproved,
    Unproved,
    OutsideDomain(String),
    BudgetExhausted,
    InvalidCertificate(String),
}

/// 64-bit FNV-1a hex digest of a checked [`Body`].
#[must_use]
pub fn digest(body: &Body) -> String {
    let text = format!("{body:?}");
    let hash = text.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |h, b| {
        (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
    });
    format!("{hash:016x}")
}

/// Builds an honest [`ConvCert`] by tracing reduction of `lhs` and `rhs` over `decls`.
#[must_use]
pub fn honest_cert(decls: &Decls, lhs: Type, rhs: Type) -> ConvCert {
    let mut equations: Vec<Equation> = decls
        .type_lets
        .iter()
        .map(|(path, body)| {
            let recursive = decls.recursive_type_lets.contains(path);
            Equation::new(path.clone(), Rc::new(body.clone()), recursive)
        })
        .collect();
    equations.sort_by(|a, b| a.path.cmp(&b.path));
    let mut aliases: Vec<Alias> = decls
        .transparent_aliases
        .iter()
        .map(|(path, (params, body))| Alias {
            path: path.clone(),
            params: params.clone(),
            body: body.clone(),
        })
        .collect();
    aliases.sort_by(|a, b| a.path.cmp(&b.path));
    let alias_map: HashMap<Path, (&[Name], &Type)> = aliases
        .iter()
        .map(|a| (a.path.clone(), (a.params.as_slice(), &a.body)))
        .collect();
    let resolve = |t: &Type| unalias_head(t, &alias_map);
    let mut trace = [Vec::new(), Vec::new()];
    for (side, out) in [&lhs, &rhs].into_iter().zip(&mut trace) {
        let reducer = Reducer::with_budget(&decls.type_lets, &resolve, STEPS, DEPTH, true);
        let _ = reducer.normal(side);
        *out = reducer.take_trace();
    }
    ConvCert {
        sides: [lhs, rhs],
        equations,
        aliases,
        trace,
    }
}

/// Verifies `cert` under the default step and depth budgets.
#[must_use]
pub fn check_conv(cert: &ConvCert) -> Verdict {
    check_conv_with_budget(cert, STEPS, DEPTH)
}

/// Verifies `cert` under explicit `steps` and `depth` budgets.
#[must_use]
pub fn check_conv_with_budget(cert: &ConvCert, steps: u32, depth: u32) -> Verdict {
    let mut seen_eqs = HashSet::with_capacity(cert.equations.len());
    let mut bodies = HashMap::with_capacity(cert.equations.len());
    for eq in &cert.equations {
        if !seen_eqs.insert(eq.path.clone()) {
            return Verdict::InvalidCertificate(format!("duplicate equation for `{}`", eq.path));
        }
        if digest(&eq.body) != eq.digest {
            return Verdict::InvalidCertificate(format!(
                "the equation of `{}` is not the one its digest names",
                eq.path
            ));
        }
        if eq.recursive && !admits(&eq.body, &eq.path) {
            return Verdict::InvalidCertificate(format!(
                "recursive equation `{}` fails structural descent",
                eq.path
            ));
        }
        bodies.insert(eq.path.clone(), (*eq.body).clone());
    }
    let alias_map: HashMap<Path, (&[Name], &Type)> = cert
        .aliases
        .iter()
        .map(|a| (a.path.clone(), (a.params.as_slice(), &a.body)))
        .collect();
    let resolve = |t: &Type| unalias_head(t, &alias_map);

    let mut normals = Vec::with_capacity(2);
    for (side, expected) in cert.sides.iter().zip(&cert.trace) {
        let reducer = Reducer::with_budget(&bodies, &resolve, steps, depth, true);
        let nf = match reducer.normal(side) {
            Ok(nf) => nf,
            Err(Stop::Stuck) => side.clone(),
            Err(Stop::Budget | Stop::Limit(_)) => return Verdict::BudgetExhausted,
            Err(Stop::Domain(why)) => return Verdict::OutsideDomain(why),
        };
        let actual = reducer.take_trace();
        if let Some(at) =
            (0..actual.len().max(expected.len())).find(|&i| actual.get(i) != expected.get(i))
        {
            let show =
                |s: Option<&Step>| s.map_or_else(|| "no step".to_owned(), ToString::to_string);
            return Verdict::InvalidCertificate(format!(
                "conversion evidence disagrees with kernel at step {}: kernel took {}, evidence {}",
                at + 1,
                show(actual.get(at)),
                show(expected.get(at))
            ));
        }
        normals.push(canonical(&nf, &alias_map));
    }
    if normals[0] == normals[1] {
        return Verdict::Proved;
    }
    if both_data(&normals[0], &normals[1]) {
        Verdict::Disproved
    } else {
        Verdict::Unproved
    }
}

fn unalias_head(t: &Type, aliases: &HashMap<Path, (&[Name], &Type)>) -> Type {
    if aliases.is_empty() {
        return t.clone();
    }
    let mut current = t.clone();
    for _ in 0..64 {
        let mut args = Vec::new();
        let mut head = &current;
        while let Type::App(h, a) = head {
            args.push((**a).clone());
            head = h;
        }
        let Type::Con(path) = head else {
            return current;
        };
        let Some((params, body)) = aliases.get(path) else {
            return current;
        };
        if args.len() < params.len() {
            return current;
        }
        args.reverse();
        let subst: Vec<(Name, Type)> = params
            .iter()
            .cloned()
            .zip(args[..params.len()].iter().cloned())
            .collect();
        let expanded = substitute(body, &subst);
        current = args[params.len()..]
            .iter()
            .cloned()
            .fold(expanded, Type::app);
    }
    current
}

fn canonical(t: &Type, aliases: &HashMap<Path, (&[Name], &Type)>) -> Type {
    let head = unalias_head(t, aliases);
    map_type_children(&head, &|c| canonical(c, aliases), &Path::clone)
}

fn both_data(a: &Type, b: &Type) -> bool {
    is_closed_data(a) && is_closed_data(b)
}

fn is_closed_data(t: &Type) -> bool {
    match t {
        Type::Con(p) => {
            &*p.module != GAP
                && ![Lang::Errors, Lang::ServiceImpl, Lang::Field]
                    .iter()
                    .any(|&l| fc::lang::is(l, &p.module, &p.name))
        }
        Type::App(h, a) => is_closed_data(h) && is_closed_data(a),
        Type::Fun(p, Stage::Pure, r) => is_closed_data(p) && is_closed_data(r),
        Type::Tuple(items) => items.iter().all(is_closed_data),
        Type::Record(f) => f.tail.is_none() && f.fields.values().all(is_closed_data),
        _ => false,
    }
}
