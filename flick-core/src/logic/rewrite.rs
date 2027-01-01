//! Which replacements of a part of a program the kernel is asked about, and
//! what its answer then says: `docs/formal/rewrites.md`. Whether two terms are
//! equal is the kernel's work ([`super::prove`]). This is what stands before
//! it: what the part is, what its place gives it, and which theorems speak of
//! every run. Nothing the proposer says is taken for a fact.

use std::rc::Rc;
use std::{fmt, iter};

use flick_ir::{Expr, Pat as IrPat};

pub use decide::{
    Asked, Assignment, Basis, Evidence, Reach, Rulebook, Undecided, Verdict, Witness,
};
pub use premise::{Premise, Theorem};
pub use rules::Rules;

use super::contract::LangTypes;
use super::term::{Pat, Refused, Term, pat, term};
use super::{
    Data, Equation, Goal, Lemma, Program, Statement, TUPLES, Ty, admit as admit_definitions,
};
use crate::source::Span;

mod certify;
mod decide;
pub mod numbers;
mod premise;
pub mod proof;
pub mod registry;
mod rules;
#[cfg(test)]
mod tests;
mod typed;
mod written;

/// The runs a theorem speaks of.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Runs {
    /// Both sides give the same value in every run, and have no other end.
    Every,
    /// What a run of one side may give, a run of the other may give too. A run
    /// of one may still fail or go on where no run of the other does.
    May,
}

/// What an accepted replacement keeps, by a name and a version. A change of
/// what it keeps is a new version: evidence for one is none for another.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Profile {
    pub name: &'static str,
    pub version: u32,
    /// The runs a theorem has to speak of to be used.
    pub runs: Runs,
}

/// The value of a pure, total region of the domain `PureTotalV1`, the same in
/// every run.
pub const PURE_VALUE: Profile = Profile {
    name: "pure-value",
    version: 1,
    runs: Runs::Every,
};

/// The value of a region of operators on numbers, the same in every run. All
/// `NaN`s are one value.
pub const NUMBERS: Profile = Profile {
    name: "numbers",
    version: 1,
    runs: Runs::Every,
};

/// The decision of a state machine in each state that it can reach, or another
/// value of such states: the same in every run. The region may compute with
/// numbers and records, as long as there are few states and inputs to try.
pub const MACHINE_STEP: Profile = Profile {
    name: "machine-step",
    version: 1,
    runs: Runs::Every,
};

const PROFILES: [&Profile; 3] = [&PURE_VALUE, &NUMBERS, &MACHINE_STEP];

impl Profile {
    pub fn find(name: &str, version: u32) -> Option<&'static Self> {
        PROFILES
            .into_iter()
            .find(|p| p.name == name && p.version == version)
    }
}

/// A part of checked IR with what the source around it gives: read from the
/// program, and never from a plan.
#[derive(Debug, Clone)]
pub struct Region<'a> {
    pub body: &'a Expr,
    pub ty: Ty,
    /// The locals bound around it.
    pub locals: Vec<(Rc<str>, Ty)>,
    /// What the branches around it have found out, each under a name.
    pub facts: Vec<(Rc<str>, Equation)>,
}

/// A theorem a plan uses.
#[derive(Debug, Clone)]
pub struct Law {
    pub lemma: Lemma,
    pub runs: Runs,
}

/// What a proposer asks for.
#[derive(Debug, Clone, Copy)]
pub struct Plan<'a> {
    /// The name and the version of the profile.
    pub profile: (&'a str, u32),
    pub laws: &'a [Law],
    /// The names of the facts it relies on.
    pub assumes: &'a [&'a str],
}

/// Why nothing may be replaced here.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refusal {
    /// There is no such profile.
    Profile { name: String, version: u32 },
    /// The theorem speaks of fewer runs than the profile keeps.
    Runs { law: String },
    /// The region or what it calls is outside the domain.
    Outside(Refused),
    /// The place does not bind this local.
    Unbound { local: String },
    /// The local may hold a function of the program, which may not end.
    Unknown { local: String },
    /// The program may give a value of this type a function, which may not end.
    Takes { ty: String },
    /// The place does not establish this fact.
    Assumption { name: String },
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Profile { name, version } => {
                write!(f, "there is no profile `{name}` of version {version}")
            }
            Self::Runs { law } => write!(
                f,
                "`{law}` says what a run may give, and the profile keeps what every run does"
            ),
            Self::Outside(refused) => write!(f, "{}", refused.why),
            Self::Unbound { local } => write!(f, "`{local}` is not bound around this region"),
            Self::Unknown { local } => write!(
                f,
                "`{local}` may hold a function, and nothing shows that it ends"
            ),
            Self::Takes { ty } => write!(
                f,
                "the program may give a value of `{ty}` a function, and nothing shows that it ends"
            ),
            Self::Assumption { name } => {
                write!(f, "nothing around this region establishes `{name}`")
            }
        }
    }
}

/// A region the kernel may be asked about. Only [`admit`] makes one.
#[derive(Debug, Clone)]
pub struct Admission {
    profile: &'static Profile,
    span: Span,
    ty: Ty,
    region: Term,
    locals: Vec<(Rc<str>, Ty)>,
    facts: Vec<(Rc<str>, Equation)>,
    lemmas: Vec<Lemma>,
    data: Data,
}

/// Whether `plan` may be tried on `region`. Everything about the region is
/// found out here, whatever the plan names.
pub fn admit(
    plan: Plan,
    region: &Region,
    data: &Data,
    (program, lang): (&dyn Program, &LangTypes),
) -> Result<Admission, Refusal> {
    let (name, version) = plan.profile;
    let profile = Profile::find(name, version).ok_or_else(|| Refusal::Profile {
        name: name.to_owned(),
        version,
    })?;
    if let Some(law) = plan
        .laws
        .iter()
        .find(|law| profile.runs == Runs::Every && law.runs != Runs::Every)
    {
        return Err(Refusal::Runs {
            law: law.lemma.statement.name.clone(),
        });
    }
    if may_take_function(&region.ty, data, &mut Vec::new()) {
        return Err(Refusal::Takes {
            ty: region.ty.to_string(),
        });
    }
    let facts = plan
        .assumes
        .iter()
        .map(|name| {
            let fact = region.facts.iter().find(|(n, _)| &**n == *name);
            fact.cloned().ok_or_else(|| Refusal::Assumption {
                name: (*name).to_owned(),
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut admission = Admission {
        profile,
        span: region.body.span,
        ty: region.ty.clone(),
        region: term(region.body).map_err(Refusal::Outside)?,
        locals: region.locals.clone(),
        facts,
        lemmas: plan.laws.iter().map(|law| law.lemma.clone()).collect(),
        data: data.clone(),
    };
    let facts = (admission.facts.iter()).flat_map(|(_, f)| [(&f.left, &f.ty), (&f.right, &f.ty)]);
    let mut data = data.clone();
    for side in iter::once((&admission.region, &admission.ty)).chain(facts) {
        admission.total(side, &mut data, (program, lang))?;
    }
    admission.data = data;
    Ok(admission)
}

/// The one value that `pattern` matches, over the names it binds. `None` when it
/// leaves a part of the value open.
pub fn matched(pattern: &IrPat, span: Span) -> Option<Term> {
    fn value(pattern: &Pat) -> Option<Term> {
        Some(match pattern {
            Pat::Wild => return None,
            Pat::Bind(name) => Term::Var(name.clone()),
            Pat::Lit(literal) => Term::Lit(literal.clone()),
            Pat::Con(constructor, fields) => {
                let constructor = Term::Con(constructor.clone());
                (fields.iter()).try_fold(constructor, |built, field| {
                    Some(Term::App(Rc::new(built), Rc::new(value(field)?)))
                })?
            }
        })
    }
    value(&pat(pattern, span).ok()?)
}

/// Whether `t` reads the local `name`.
pub fn reads(t: &Term, name: &str) -> bool {
    let mut used = Vec::new();
    free(t, &mut Vec::new(), &mut used);
    used.iter().any(|local| &**local == name)
}

impl Admission {
    pub fn profile(&self) -> &'static Profile {
        self.profile
    }

    /// The theorems the certificate may use.
    pub fn lemmas(&self) -> &[Lemma] {
        &self.lemmas
    }

    /// What a certificate has to prove for `candidate` to stand for the region,
    /// and the data types that it may speak of.
    ///
    /// # Errors
    ///
    /// When `candidate` is not held to what the region is, has another type or
    /// may end without a value.
    pub fn statement(
        &self,
        candidate: Term,
        names: (&dyn Program, &LangTypes),
    ) -> Result<(Statement, Data), Refusal> {
        let mut data = self.data.clone();
        self.total((&candidate, &self.ty), &mut data, names)?;
        let mut used = Vec::new();
        for side in [&self.region, &candidate]
            .into_iter()
            .chain(self.facts.iter().flat_map(|(_, f)| [&f.left, &f.right]))
        {
            free(side, &mut Vec::new(), &mut used);
        }
        let statement = Statement {
            name: format!("{}-v{}", self.profile.name, self.profile.version),
            span: self.span,
            params: (self.locals.iter())
                .filter(|(local, _)| used.contains(local))
                .cloned()
                .collect(),
            premises: self.facts.clone(),
            goal: Goal::Equal(Equation {
                ty: self.ty.clone(),
                left: self.region.clone(),
                right: candidate,
            }),
        };
        Ok((statement, data))
    }

    /// Whether `t` ends with a value of `ty` in every run: its definitions are
    /// of the domain, its locals are bound here and hold nothing that may not
    /// end, it has the type and covers every case of its matches. The data types
    /// that it names are added to `data`.
    fn total(
        &self,
        (t, ty): (&Term, &Ty),
        data: &mut Data,
        (program, lang): (&dyn Program, &LangTypes),
    ) -> Result<(), Refusal> {
        let defs = admit_definitions(&[t], program, self.span).map_err(Refusal::Outside)?;
        let mut used = Vec::new();
        free(t, &mut Vec::new(), &mut used);
        for local in used {
            // the innermost binding of a name is the one in force
            let Some((_, ty)) = self.locals.iter().rfind(|(name, _)| *name == local) else {
                return Err(Refusal::Unbound {
                    local: local.to_string(),
                });
            };
            if may_hold_function(ty, &self.data, &mut Vec::new()) {
                return Err(Refusal::Unknown {
                    local: local.to_string(),
                });
            }
        }
        typed::check(
            (t, ty),
            &self.locals,
            &defs,
            data,
            (program, lang),
            self.span,
        )
        .map_err(Refusal::Outside)
    }
}

/// The data types that a walk has been in.
type Seen = Vec<(String, String)>;

/// Whether a value of `ty` may hold a function. The domain gives every function
/// it names an end. A function that the program passes around has no such proof.
fn may_hold_function(ty: &Ty, data: &Data, seen: &mut Seen) -> bool {
    match ty {
        Ty::Fun(..) | Ty::Refused(_) => true,
        // its value is only passed on: nothing of the domain calls it
        Ty::Rigid(_) | Ty::Bool | Ty::Int => false,
        Ty::Data { args, .. } => {
            args.iter().any(|arg| may_hold_function(arg, data, seen))
                || any_field(ty, data, seen, may_hold_function)
        }
    }
}

/// Whether the program may give a function to a value of `ty`.
fn may_take_function(ty: &Ty, data: &Data, seen: &mut Seen) -> bool {
    match ty {
        Ty::Refused(_) => true,
        Ty::Rigid(_) | Ty::Bool | Ty::Int => false,
        Ty::Fun(a, b) => {
            may_hold_function(a, data, &mut Vec::new()) || may_take_function(b, data, seen)
        }
        Ty::Data { module, args, .. } if module == TUPLES => {
            args.iter().any(|arg| may_take_function(arg, data, seen))
        }
        // a field may be a function that takes what an argument stands for
        Ty::Data { args, .. } => {
            (args.iter()).any(|arg| may_hold_function(arg, data, &mut Vec::new()))
                || any_field(ty, data, seen, may_take_function)
        }
    }
}

/// Whether `found` holds of a field of the data type `ty`, as it is declared. A
/// type inside itself adds nothing.
fn any_field(
    ty: &Ty,
    data: &Data,
    seen: &mut Seen,
    found: impl Fn(&Ty, &Data, &mut Seen) -> bool,
) -> bool {
    let Ty::Data { module, name, .. } = ty else {
        return false;
    };
    let key = (module.clone(), name.clone());
    if module == TUPLES || seen.contains(&key) {
        return false;
    }
    let Some(decl) = data.get(&key) else {
        return true;
    };
    seen.push(key);
    (decl.constructors.iter().flat_map(|(_, fields)| fields)).any(|field| found(field, data, seen))
}

/// The locals `t` reads that `bound` and its own binders do not give.
fn free(t: &Term, bound: &mut Vec<Rc<str>>, out: &mut Vec<Rc<str>>) {
    match t {
        Term::Var(x) => {
            if !bound.contains(x) && !out.contains(x) {
                out.push(x.clone());
            }
        }
        Term::Lit(_) | Term::Con(_) | Term::Def(_) => {}
        Term::Lam(x, body) => under([x.clone()], body, bound, out),
        Term::App(f, a) => {
            free(f, bound, out);
            free(a, bound, out);
        }
        Term::Let(x, value, body) => {
            free(value, bound, out);
            under([x.clone()], body, bound, out);
        }
        Term::Match(scrutinee, arms) => {
            free(scrutinee, bound, out);
            for arm in arms.iter() {
                under(binders(&arm.pat), &arm.body, bound, out);
            }
        }
    }
}

fn binders(p: &Pat) -> Vec<Rc<str>> {
    match p {
        Pat::Wild | Pat::Lit(_) => Vec::new(),
        Pat::Bind(x) => vec![x.clone()],
        Pat::Con(_, fields) => fields.iter().flat_map(binders).collect(),
    }
}

fn under(
    names: impl IntoIterator<Item = Rc<str>>,
    body: &Term,
    bound: &mut Vec<Rc<str>>,
    out: &mut Vec<Rc<str>>,
) {
    let depth = bound.len();
    bound.extend(names);
    free(body, bound, out);
    bound.truncate(depth);
}
