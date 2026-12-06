//! Index kinds, matchability subkinding (`Arrow <= Fun`), and strict positivity
//! of `kind` declarations (`docs/formal/type-level.md`).
//!
//! A type constructor's arrow (`IndexKind::Arrow`) is matchable: applications
//! of it can be decomposed by patterns and constructor injectivity. A
//! `type let` or `fun` arrow (`IndexKind::Fun`) is applicable only: a
//! matchable constructor may stand where a function is expected
//! (`Arrow <= Fun`), never the reverse (`Fun </= Arrow`) except when the arrow
//! builds a `Constraint`, which nothing decomposes.

use std::collections::HashMap;
use std::collections::hash_map::RandomState;
use std::fmt;
use std::hash::BuildHasher;
use std::mem;

use flick_core::types as fc;

use crate::syntax::{Name, Path};

/// A kind of the type-level index calculus, keeping matchable constructor
/// arrows (`Arrow`) distinct from applicable function arrows (`Fun`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum IndexKind {
    Type,
    Nat,
    Int,
    Char,
    Symbol,
    ServiceRow,
    ErrorRow,
    CaptureRow,
    Region,
    Constraint,
    Service,
    Module,
    Row(Box<IndexKind>),
    List(Box<IndexKind>),
    Tuple(Vec<IndexKind>),
    Named(Path),
    App(Box<IndexKind>, Box<IndexKind>),
    Var(Name),
    /// Matchable constructor arrow `k -> l`.
    Arrow(Box<IndexKind>, Box<IndexKind>),
    /// Applicable (unmatchable) function arrow `k ~> l`.
    Fun(Box<IndexKind>, Box<IndexKind>),
}

impl IndexKind {
    pub fn arrow(param: IndexKind, result: IndexKind) -> Self {
        Self::Arrow(Box::new(param), Box::new(result))
    }

    pub fn fun(param: IndexKind, result: IndexKind) -> Self {
        Self::Fun(Box::new(param), Box::new(result))
    }

    /// Translates a resolved compiler kind; returns `None` if an inference meta remains.
    pub fn from_fc(kind: &fc::Kind) -> Option<Self> {
        Some(match kind {
            fc::Kind::Type => Self::Type,
            fc::Kind::Nat => Self::Nat,
            fc::Kind::Int => Self::Int,
            fc::Kind::Char => Self::Char,
            fc::Kind::Symbol => Self::Symbol,
            fc::Kind::ServiceRow => Self::ServiceRow,
            fc::Kind::ErrorRow => Self::ErrorRow,
            fc::Kind::CaptureRow => Self::CaptureRow,
            fc::Kind::Region => Self::Region,
            fc::Kind::Constraint => Self::Constraint,
            fc::Kind::Service => Self::Service,
            fc::Kind::Module => Self::Module,
            fc::Kind::Row(k) => Self::Row(Box::new(Self::from_fc(k)?)),
            fc::Kind::List(k) => Self::List(Box::new(Self::from_fc(k)?)),
            fc::Kind::Tuple(ks) => {
                Self::Tuple(ks.iter().map(Self::from_fc).collect::<Option<_>>()?)
            }
            fc::Kind::Named { module, name } => Self::Named(Path::new(module, name)),
            fc::Kind::App(a, b) => {
                Self::App(Box::new(Self::from_fc(a)?), Box::new(Self::from_fc(b)?))
            }
            fc::Kind::Var(v) => Self::Var(Name::from(v.as_str())),
            fc::Kind::Arrow(a, b) => {
                Self::Arrow(Box::new(Self::from_fc(a)?), Box::new(Self::from_fc(b)?))
            }
            fc::Kind::Fun(a, b) => {
                Self::Fun(Box::new(Self::from_fc(a)?), Box::new(Self::from_fc(b)?))
            }
            fc::Kind::Meta(_) => return None,
        })
    }

    /// Rewrites every arrow to `IndexKind::Fun`, as `type let` signatures do.
    #[must_use]
    pub fn as_functions(&self) -> Self {
        match self {
            Self::Arrow(a, b) | Self::Fun(a, b) => {
                Self::Fun(Box::new(a.as_functions()), Box::new(b.as_functions()))
            }
            Self::Row(k) => Self::Row(Box::new(k.as_functions())),
            Self::List(k) => Self::List(Box::new(k.as_functions())),
            Self::Tuple(ks) => Self::Tuple(ks.iter().map(Self::as_functions).collect()),
            Self::App(a, b) => Self::App(Box::new(a.as_functions()), Box::new(b.as_functions())),
            other => other.clone(),
        }
    }

    /// Direct component kinds.
    pub fn parts(&self) -> Vec<&IndexKind> {
        match self {
            Self::Row(k) | Self::List(k) => vec![k],
            Self::Arrow(a, b) | Self::Fun(a, b) | Self::App(a, b) => vec![a, b],
            Self::Tuple(ks) => ks.iter().collect(),
            _ => Vec::new(),
        }
    }

    /// Decomposes an `App` spine `K k1 ... kn` into `(K, [k1, ..., kn])`.
    pub fn spine(&self) -> (&IndexKind, Vec<&IndexKind>) {
        match self {
            Self::App(head, arg) => {
                let (head, mut args) = head.spine();
                args.push(arg);
                (head, args)
            }
            other => (other, Vec::new()),
        }
    }

    /// Peels leading `Arrow`/`Fun` domains from a constructor or member kind.
    pub fn peel_arrows(&self) -> (Vec<IndexKind>, &IndexKind) {
        let mut params = Vec::new();
        let mut rest = self;
        while let Self::Arrow(p, r) | Self::Fun(p, r) = rest {
            params.push((**p).clone());
            rest = r;
        }
        (params, rest)
    }

    /// Whether the arrow chain ends in `Constraint`.
    pub fn into_constraint(&self) -> bool {
        match self {
            Self::Arrow(_, r) | Self::Fun(_, r) => r.into_constraint(),
            other => *other == Self::Constraint,
        }
    }
}

impl fmt::Display for IndexKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Type => f.write_str("Type"),
            Self::Nat => f.write_str("Nat"),
            Self::Int => f.write_str("Int"),
            Self::Char => f.write_str("Char"),
            Self::Symbol => f.write_str("Symbol"),
            Self::ServiceRow => f.write_str("ServiceRow"),
            Self::ErrorRow => f.write_str("ErrorRow"),
            Self::CaptureRow => f.write_str("CaptureRow"),
            Self::Region => f.write_str("Region"),
            Self::Constraint => f.write_str("Constraint"),
            Self::Service => f.write_str("Service"),
            Self::Module => f.write_str("Module"),
            Self::Row(k) => write!(f, "Row {k}"),
            Self::List(k) => write!(f, "List {k}"),
            Self::Tuple(ks) => {
                let items: Vec<String> = ks.iter().map(ToString::to_string).collect();
                write!(f, "({})", items.join(", "))
            }
            Self::Named(p) => write!(f, "{}", p.name),
            Self::Var(v) => write!(f, "{v}"),
            Self::App(a, b) => write!(f, "{a} ({b})"),
            Self::Arrow(a, b) => write!(f, "({a}) -> {b}"),
            Self::Fun(a, b) => write!(f, "({a}) ~> {b}"),
        }
    }
}

/// Whether `found` is a subkind of `expected`: `Arrow <= Fun`, contravariant in
/// arrow domains and covariant in codomains; `Fun <= Arrow` holds only when the
/// target arrow builds a `Constraint`.
#[must_use]
pub fn subkind(found: &IndexKind, expected: &IndexKind) -> bool {
    match (found, expected) {
        (IndexKind::Fun(..), IndexKind::Arrow(..)) if !expected.into_constraint() => false,
        (
            IndexKind::Arrow(a, b) | IndexKind::Fun(a, b),
            IndexKind::Arrow(c, d) | IndexKind::Fun(c, d),
        ) => subkind(c, a) && subkind(b, d),
        _ => found == expected,
    }
}

/// A `kind` declaration in the model, with its parameter names and the field
/// kinds of each member constructor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KindDecl {
    pub path: Path,
    pub params: Vec<Name>,
    pub members: Vec<(Name, Vec<IndexKind>)>,
}

/// Why a `kind` declaration fails strict positivity (`FLICK-T098`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PositivityError {
    /// A recursive kind occurs to the left of an arrow (`Arrow` or `Fun`).
    NegativeArrow { kind: Path, culprit: Path },
    /// A recursive kind is passed to a parameter that is not strictly positive.
    NonPositiveParam {
        kind: Path,
        culprit: Path,
        container: Path,
        param: Name,
    },
    /// A recursive kind occurs inside an argument of a kind in its own recursion group.
    NestedRecursion { kind: Path, culprit: Path },
}

enum Bad {
    Arrow,
    Param { container: Path, param: Name },
    Nested,
}

/// Parameter positivity flags `(param_name, is_strictly_positive)` for a `kind`.
pub type ParamPositivity = Vec<(Name, bool)>;

/// Map from kind paths to their inferred parameter positivity flags.
pub type PositivityMap<S = RandomState> = HashMap<Path, ParamPositivity, S>;

/// Checks strict positivity of `declared` kinds against `imported` parameter
/// positivity flags (`(param_name, is_strictly_positive)`), returning the
/// inferred parameter positivity flags of `declared` on success.
pub fn check_positivity<S: BuildHasher>(
    declared: &[KindDecl],
    imported: &PositivityMap<S>,
) -> Result<PositivityMap, Vec<PositivityError>> {
    let flags = strict_params(declared, imported);
    let named = |j: usize| {
        let target = declared[j].path.clone();
        move |k: &IndexKind| matches!(k, IndexKind::Named(p) if *p == target)
    };
    let refs: Vec<Vec<usize>> = declared
        .iter()
        .map(|d| {
            (0..declared.len())
                .filter(|&j| {
                    let check = named(j);
                    d.members
                        .iter()
                        .flat_map(|(_, fs)| fs)
                        .any(|f| mentions(f, &check))
                })
                .collect()
        })
        .collect();
    let mut errors = Vec::new();
    for (i, d) in declared.iter().enumerate() {
        let group: Vec<usize> = (0..declared.len())
            .filter(|&j| reaches(&refs, i, j) && reaches(&refs, j, i))
            .collect();
        if group.is_empty() {
            continue;
        }
        let target = |k: &IndexKind| {
            group
                .iter()
                .any(|&j| matches!(k, IndexKind::Named(p) if *p == declared[j].path))
        };
        for (_, fields) in &d.members {
            for field in fields {
                let Err(bad) = strictly(field, &target, declared, &flags, imported) else {
                    continue;
                };
                let culprit = group
                    .iter()
                    .map(|&j| &declared[j].path)
                    .find(|path| {
                        mentions(field, &|k| matches!(k, IndexKind::Named(p) if p == *path))
                    })
                    .unwrap_or(&d.path)
                    .clone();
                let kind = d.path.clone();
                errors.push(match bad {
                    Bad::Arrow => PositivityError::NegativeArrow { kind, culprit },
                    Bad::Param { container, param } => PositivityError::NonPositiveParam {
                        kind,
                        culprit,
                        container,
                        param,
                    },
                    Bad::Nested => PositivityError::NestedRecursion { kind, culprit },
                });
            }
        }
    }
    if errors.is_empty() {
        let out = declared
            .iter()
            .zip(flags)
            .map(|(d, fs)| {
                let pairs = d.params.iter().cloned().zip(fs).collect();
                (d.path.clone(), pairs)
            })
            .collect();
        Ok(out)
    } else {
        Err(errors)
    }
}

fn strict_params<S: BuildHasher>(
    declared: &[KindDecl],
    imported: &PositivityMap<S>,
) -> Vec<Vec<bool>> {
    let mut flags: Vec<Vec<bool>> = declared
        .iter()
        .map(|d| vec![true; d.params.len()])
        .collect();
    loop {
        let mut changed = false;
        for (i, d) in declared.iter().enumerate() {
            for (j, param) in d.params.iter().enumerate() {
                if !flags[i][j] {
                    continue;
                }
                let var = IndexKind::Var(param.clone());
                let target = |k: &IndexKind| *k == var;
                let bad = d
                    .members
                    .iter()
                    .flat_map(|(_, fs)| fs)
                    .any(|f| strictly(f, &target, declared, &flags, imported).is_err());
                if bad {
                    flags[i][j] = false;
                    changed = true;
                }
            }
        }
        if !changed {
            return flags;
        }
    }
}

fn strictly<S: BuildHasher>(
    kind: &IndexKind,
    target: &dyn Fn(&IndexKind) -> bool,
    declared: &[KindDecl],
    flags: &[Vec<bool>],
    imported: &PositivityMap<S>,
) -> Result<(), Bad> {
    if !mentions(kind, target) {
        return Ok(());
    }
    match kind {
        IndexKind::Arrow(param, _) | IndexKind::Fun(param, _) if mentions(param, target) => {
            Err(Bad::Arrow)
        }
        IndexKind::App(..) => {
            let (head, args) = kind.spine();
            if target(head) {
                let nested = args.iter().any(|a| mentions(a, target));
                return if nested { Err(Bad::Nested) } else { Ok(()) };
            }
            for (i, arg) in args.into_iter().enumerate() {
                if !mentions(arg, target) {
                    continue;
                }
                let (strict, container, param) = param_flag(head, i, declared, flags, imported);
                if !strict {
                    return Err(Bad::Param { container, param });
                }
                strictly(arg, target, declared, flags, imported)?;
            }
            Ok(())
        }
        other => other
            .parts()
            .into_iter()
            .try_for_each(|k| strictly(k, target, declared, flags, imported)),
    }
}

fn param_flag<S: BuildHasher>(
    head: &IndexKind,
    i: usize,
    declared: &[KindDecl],
    flags: &[Vec<bool>],
    imported: &PositivityMap<S>,
) -> (bool, Path, Name) {
    let IndexKind::Named(path) = head else {
        return (false, Path::new("", "_"), Name::from("_"));
    };
    if let Some(at) = declared.iter().position(|d| d.path == *path) {
        let param = declared[at]
            .params
            .get(i)
            .cloned()
            .unwrap_or_else(|| Name::from("_"));
        let strict = flags[at].get(i).copied().unwrap_or(false);
        return (strict, path.clone(), param);
    }
    match imported.get(path).and_then(|ps| ps.get(i)) {
        Some((param, strict)) => (*strict, path.clone(), param.clone()),
        None => (false, path.clone(), Name::from("_")),
    }
}

fn mentions(kind: &IndexKind, target: &dyn Fn(&IndexKind) -> bool) -> bool {
    target(kind) || kind.parts().into_iter().any(|k| mentions(k, target))
}

fn reaches(refs: &[Vec<usize>], from: usize, to: usize) -> bool {
    let mut seen = vec![false; refs.len()];
    let mut stack = refs[from].clone();
    while let Some(next) = stack.pop() {
        if next == to {
            return true;
        }
        if !mem::replace(&mut seen[next], true) {
            stack.extend(&refs[next]);
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    fn p(name: &str) -> Path {
        Path::new("App.Test", name)
    }

    #[test]
    fn matchable_arrow_subkinds_into_function_arrow_not_conversely() {
        let ctor = IndexKind::arrow(IndexKind::Type, IndexKind::Type);
        let fun = IndexKind::fun(IndexKind::Type, IndexKind::Type);
        assert!(subkind(&ctor, &fun));
        assert!(!subkind(&fun, &ctor));
        assert!(subkind(&ctor, &ctor));
        assert!(subkind(&fun, &fun));

        // Contravariant domain: `(k ~> Type) -> Type <= (k -> Type) ~> Type`,
        // while `(k -> Type) -> Type </= (k ~> Type) ~> Type`.
        let takes_fun = IndexKind::arrow(fun.clone(), IndexKind::Type);
        let expects_ctor = IndexKind::fun(ctor.clone(), IndexKind::Type);
        assert!(subkind(&takes_fun, &expects_ctor));
        assert!(!subkind(
            &IndexKind::arrow(ctor, IndexKind::Type),
            &IndexKind::fun(fun, IndexKind::Type),
        ));

        // Constraint-ending arrows accept `Fun` too.
        let pred_fun = IndexKind::fun(IndexKind::Type, IndexKind::Constraint);
        let pred_ctor = IndexKind::arrow(IndexKind::Type, IndexKind::Constraint);
        assert!(subkind(&pred_fun, &pred_ctor));
    }

    #[test]
    fn positivity_rejects_direct_indirect_and_nested_negative_occurrences() {
        let truth = IndexKind::Named(p("Truth"));

        // `kind Bad = Roll (Bad -> Truth)`
        let bad = KindDecl {
            path: p("Bad"),
            params: Vec::new(),
            members: vec![(
                Name::from("Roll"),
                vec![IndexKind::arrow(IndexKind::Named(p("Bad")), truth.clone())],
            )],
        };
        assert_eq!(
            check_positivity(&[bad], &HashMap::new()),
            Err(vec![PositivityError::NegativeArrow {
                kind: p("Bad"),
                culprit: p("Bad"),
            }])
        );

        // `kind Contra k = Contra (k -> Truth)` and `kind Bad2 = Roll (Contra Bad2)`
        let contra = KindDecl {
            path: p("Contra"),
            params: vec![Name::from("k")],
            members: vec![(
                Name::from("Contra"),
                vec![IndexKind::arrow(IndexKind::Var(Name::from("k")), truth)],
            )],
        };
        let bad2 = KindDecl {
            path: p("Bad2"),
            params: Vec::new(),
            members: vec![(
                Name::from("Roll"),
                vec![IndexKind::App(
                    Box::new(IndexKind::Named(p("Contra"))),
                    Box::new(IndexKind::Named(p("Bad2"))),
                )],
            )],
        };
        assert_eq!(
            check_positivity(&[contra, bad2], &HashMap::new()),
            Err(vec![PositivityError::NonPositiveParam {
                kind: p("Bad2"),
                culprit: p("Bad2"),
                container: p("Contra"),
                param: Name::from("k"),
            }])
        );

        // `kind Nest a = Roll (Nest (Nest a))`
        let nest_self = IndexKind::App(
            Box::new(IndexKind::Named(p("Nest"))),
            Box::new(IndexKind::Var(Name::from("a"))),
        );
        let nest = KindDecl {
            path: p("Nest"),
            params: vec![Name::from("a")],
            members: vec![(
                Name::from("Roll"),
                vec![IndexKind::App(
                    Box::new(IndexKind::Named(p("Nest"))),
                    Box::new(nest_self),
                )],
            )],
        };
        assert_eq!(
            check_positivity(&[nest], &HashMap::new()),
            Err(vec![PositivityError::NestedRecursion {
                kind: p("Nest"),
                culprit: p("Nest"),
            }])
        );

        // `kind Pos k = Pos k` and `kind Good = Roll (Pos Good)`
        let pos = KindDecl {
            path: p("Pos"),
            params: vec![Name::from("k")],
            members: vec![(Name::from("Pos"), vec![IndexKind::Var(Name::from("k"))])],
        };
        let good = KindDecl {
            path: p("Good"),
            params: Vec::new(),
            members: vec![(
                Name::from("Roll"),
                vec![IndexKind::App(
                    Box::new(IndexKind::Named(p("Pos"))),
                    Box::new(IndexKind::Named(p("Good"))),
                )],
            )],
        };
        let checked = check_positivity(&[pos, good], &HashMap::new()).expect("strictly positive");
        assert_eq!(checked[&p("Pos")], vec![(Name::from("k"), true)]);
    }
}
