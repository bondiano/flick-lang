//! Kinds, types and rows of λFlick (`docs/formal/core.md` §1.1, §1.2,
//! §1.6), with the regions and captures of `docs/formal/regions.md` §1.
//! A row is kept in its normal form: elements by name, then variables, so
//! `≡` on rows is equality of the two sets; a set of captures likewise.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write};
use std::rc::Rc;

use crate::syntax::{Name, Path};
use crate::type_let::Fun;

impl Row {
    /// `{S}`.
    pub fn one(s: Path) -> Row {
        Row {
            elems: BTreeMap::from([(s, Rc::from([]))]),
            ..Row::default()
        }
    }
}

/// A variable of a type or a row: one a `∀` or a signature binds, or one
/// inference has yet to solve.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Var {
    Named(Name),
    Meta(u32),
}

/// `κ ::= Type | SRow | ERow | Row Type | κ → κ | Region | CRow`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    Type,
    Services,
    Errors,
    Fields,
    Arrow(Rc<Kind>, Rc<Kind>),
    Region,
    /// A set of captures (`regions.md` §1.1).
    Captures,
}

/// `C ::= ∅ | {k₁, …, kₙ} | c | C ∪ C` in normal form: the atoms `k`, regions
/// and type variables, the variables `c` of kind `CRow`, and the owner atom
/// `o`, storage only its owner may use (`regions.md` §2.1). `o` is no
/// lifetime: it is never live and outlives nothing, so the rules that read
/// `atoms` leave it out.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Caps {
    pub atoms: BTreeSet<Var>,
    pub vars: BTreeSet<Var>,
    pub owner: bool,
}

impl Caps {
    pub fn atom(v: Var) -> Caps {
        Caps {
            atoms: BTreeSet::from([v]),
            ..Caps::default()
        }
    }

    pub fn var(v: Var) -> Caps {
        Caps {
            vars: BTreeSet::from([v]),
            ..Caps::default()
        }
    }

    /// `{o}`.
    pub fn owner() -> Caps {
        Caps {
            owner: true,
            ..Caps::default()
        }
    }

    pub fn is_empty(&self) -> bool {
        self.atoms.is_empty() && self.vars.is_empty() && !self.owner
    }

    /// `C ∪ C'`.
    #[must_use]
    pub fn union(&self, other: &Caps) -> Caps {
        let mut out = self.clone();
        out.atoms.extend(other.atoms.iter().cloned());
        out.vars.extend(other.vars.iter().cloned());
        out.owner |= other.owner;
        out
    }
}

/// `φ`: the stage of an arrow.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stage {
    Pure,
    Runtime(Row, Row),
}

/// A row of services or errors in normal form: `{a₁, …, aₙ | ρ₁ + … }`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Row {
    /// Each element by its name `Module.Name`, with its arguments.
    pub elems: BTreeMap<Path, Rc<[Type]>>,
    pub vars: BTreeSet<Var>,
    /// `(ρ, S)`: the variable `ρ` stands here without `S`, as `{-S | ρ}`
    /// writes it. A parameterized name may also be removed when the whole
    /// row explicitly fixes its unique instance's arguments.
    pub less: BTreeSet<(Var, Path)>,
}

/// The fields of a record and the variable of its tail, if open.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fields {
    pub fields: BTreeMap<Name, Type>,
    pub tail: Option<Var>,
    /// Labels removed from the open tail, before the explicit fields are added.
    pub excluded: BTreeSet<Name>,
}

/// Module prefix for abstract type members inside a translated module contract.
pub const CONTRACT_SCOPE: &str = "$contract";
/// Module prefix for existential binder references (`$exists:K`) from flick-core.
pub const EXISTS_PREFIX: &str = "$exists:";
/// Module prefix for freshly opened witness identities (`$witness:N`).
pub const WITNESS_PREFIX: &str = "$witness:";
/// Module prefix for partially applied manifest contract aliases (`$manifest:Mod.Sig`).
pub const MANIFEST_PREFIX: &str = "$manifest:";

/// The rigid nominal type standing for abstract member `member` of opened witness `id`.
pub fn witness_type(id: u32, member: &str) -> Type {
    Type::Con(Path::new(&format!("{WITNESS_PREFIX}{id}"), member))
}

/// The witness id of a `$witness:N` module path, if it is one.
pub fn witness_id(module: &str) -> Option<u32> {
    module.strip_prefix(WITNESS_PREFIX)?.parse().ok()
}

/// The module path for references to existential binder `binder`.
pub fn exists_module(binder: &str) -> String {
    format!("{EXISTS_PREFIX}{binder}")
}

/// The module path for partially applied manifest members of contract `sig`.
pub fn manifest_module(sig: &Path) -> String {
    format!("{MANIFEST_PREFIX}{sig}")
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Type {
    Var(Var),
    /// A nominal type: an ADT, an error, `Int`, `List` …
    Con(Path),
    /// `T τ`, and `α τ` for a variable of an arrow kind.
    App(Rc<Type>, Rc<Type>),
    Fun(Rc<Type>, Stage, Rc<Type>),
    Eff(Row, Row, Rc<Type>),
    /// `Eff ρ ρ'` before its result, of kind `Type → Type`: what `f` is in
    /// an instance like `Functor (Eff r e)` (§1.6). `EffOf ρ ρ' τ ≡ Eff ρ ρ' τ`.
    EffOf(Row, Row),
    Ref(Rc<Type>),
    Layer(Row, Row, Row),
    Record(Fields),
    Tuple(Rc<[Type]>),
    Errors(Row),
    /// A capture row used as an argument of a nominal or higher-kinded type.
    Caps(Caps),
    /// `ServiceImplIn ri r`: the record of a service's operations whose bodies
    /// may use ambient effects `ri` (`ServiceImpl r` is `ServiceImplIn none r`).
    Impl(Row, Row),
    /// `ServiceTag ρ`: a service named as a value, at `ρ = {S}`.
    Tag(Row),
    /// `C.Dict τ̄`, the dictionary of a class (§1.6).
    Dict(Path, Rc<[Type]>),
    /// `F τ̄`: a type-level application (named `type let`, builtin, closure, or
    /// suspended thunk) waiting for unknowns or remaining arguments.
    Stuck(Fun, Rc<[Type]>),
    /// `Module Sig`: a packed first-class module value of contract `Sig`.
    Module(Path),
    /// An opened `Module Sig` inside `unpack`, carrying a unique witness id.
    OpenedModule(Path, u32),
    /// `exists K : Sig. T`: a packed module witness and payload value.
    Exists(Name, Path, Rc<Type>),
    /// An opened `exists K : Sig. T` inside `unpack`, carrying its witness id
    /// and opened payload type.
    OpenedExists(Path, u32, Rc<Type>),
    /// `Env ρ`, only at run time (§3.6).
    Env(Row),
    /// A `∀` of a higher-rank parameter: checking against it is (Let-Sig).
    Forall(Rc<Scheme>),
    /// `τ^C` with a hidden qualifier: `C` adds to what `τ` shows
    /// (`regions.md` §1.2).
    Captured(Rc<Type>, Caps),
    /// `τ^C` as the bound of a whole value: of a variable, or of data that
    /// stores only its parameters.
    Bounded(Rc<Type>, Caps),
}

/// `σ ::= τ | ∀κ̄. Θ ⇒ τ`; class constraints are already dictionary
/// parameters, `Θ` holds the facts `Outlives C ϱ` (`regions.md` §1.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Scheme {
    pub vars: Vec<(Name, Kind)>,
    pub body: Type,
    pub outlives: Vec<(Caps, Type)>,
    /// Logical, erased right-biased record union premises.
    pub overlays: Vec<[Type; 3]>,
}

impl Scheme {
    pub(crate) fn map_overlays(&self, f: impl Fn(&Type) -> Type) -> Vec<[Type; 3]> {
        self.overlays
            .iter()
            .map(|[a, b, out]| [f(a), f(b), f(out)])
            .collect()
    }

    /// `∀ᾱ. τ` without facts.
    pub fn new(vars: Vec<(Name, Kind)>, body: Type) -> Scheme {
        Scheme {
            overlays: Vec::new(),
            vars,
            body,
            outlives: Vec::new(),
        }
    }
}

impl Row {
    pub fn none() -> Row {
        Row::default()
    }

    pub fn var(v: Var) -> Row {
        Row {
            vars: BTreeSet::from([v]),
            ..Row::default()
        }
    }

    /// The names the variable `v` is taken without.
    pub fn less_of<'a>(&'a self, v: &'a Var) -> impl Iterator<Item = &'a Path> {
        (self.less.iter()).filter_map(move |(w, n)| (w == v).then_some(n))
    }

    /// The variable `v` of this row alone, without what it is taken without.
    #[must_use]
    pub fn only(&self, v: &Var) -> Row {
        Row {
            elems: BTreeMap::new(),
            vars: BTreeSet::from([v.clone()]),
            less: self.less.iter().filter(|(w, _)| w == v).cloned().collect(),
        }
    }

    /// `self + (ρ − gone)`: a row with `ρ` twice holds what either gives,
    /// so `ρ` is without the names both are without.
    pub fn add_var(&mut self, v: &Var, gone: &BTreeSet<Path>) {
        if self.vars.insert(v.clone()) {
            self.less
                .extend(gone.iter().map(|n| (v.clone(), n.clone())));
        } else {
            self.less.retain(|(w, n)| w != v || gone.contains(n));
        }
    }

    /// `self + (inner − gone)`: what a variable taken without `gone` gives
    /// once it stands for `inner`. An element this row has keeps its
    /// arguments.
    pub fn add_less(&mut self, inner: &Row, gone: &BTreeSet<Path>) {
        for (n, args) in &inner.elems {
            if !gone.contains(n) {
                self.elems.entry(n.clone()).or_insert_with(|| args.clone());
            }
        }
        for v in &inner.vars {
            let gone = inner.less_of(v).chain(gone).cloned().collect();
            self.add_var(v, &gone);
        }
    }

    pub fn is_none(&self) -> bool {
        self.elems.is_empty() && self.vars.is_empty()
    }

    /// `ρ + ρ'`; `None` when one name has two lists of arguments.
    pub fn sum(&self, other: &Row) -> Option<Row> {
        let mut out = self.clone();
        for (name, args) in &other.elems {
            match out.elems.get(name) {
                Some(mine) if mine != args => return None,
                _ => {
                    out.elems.insert(name.clone(), args.clone());
                }
            }
        }
        for v in &other.vars {
            out.add_var(v, &other.less_of(v).cloned().collect());
        }
        Some(out)
    }

    /// The names `other` takes out of `v` that this row keeps in it and
    /// `other` does not name itself: what `v` may hold that `other` lacks.
    /// `ρ ⊆ {S | ρ − S}`, whatever `ρ` is.
    pub fn owed<'a>(&'a self, v: &'a Var, other: &'a Row) -> impl Iterator<Item = &'a Path> {
        // only a name without arguments is given back: `{S a | ρ - S}` does
        // not hold `ρ`, which may hold `S b`
        (other.less_of(v)).filter(move |n| {
            !self.less.contains(&(v.clone(), (*n).clone()))
                && !other.elems.get(*n).is_some_and(|args| args.is_empty())
        })
    }

    /// `ρ ⊆ ρ'` on normal forms (respecting sealed `Alloc ⊆ State ⊆ IO`).
    pub fn within(&self, other: &Row) -> bool {
        self.within_unified(other)
    }
}

impl Stage {
    /// `φ ⊔ φ'`; `None` when the rows do not sum.
    pub fn join(&self, other: &Stage) -> Option<Stage> {
        Some(match (self, other) {
            (Stage::Pure, s) | (s, Stage::Pure) => s.clone(),
            (Stage::Runtime(r, e), Stage::Runtime(r2, e2)) => {
                Stage::Runtime(r.sum(r2)?.normalize_unified(), e.sum(e2)?)
            }
        })
    }

    /// `φ ⊑ φ'` under unified effects (`Runtime(none, none) ≡ Pure`, `Alloc ⊆ State ⊆ IO`).
    pub fn within(&self, other: &Stage) -> bool {
        self.within_unified(other)
    }
}

/// The element `{Provided R ϱ}` of a row of services before the call
/// splits it by service (`regions.md` §2.7): a scheme's `Fiber.Provided R
/// ϱ` stands in the row of its last runtime arrow, which is where the call
/// is, `R` held in a tag.
pub fn provided() -> Path {
    Path::new("Fiber", "Provided")
}

/// The module of the elements `{Provided {S} ϱ}`, named by the service.
pub const PROVIDED: &str = "Fiber.Provided";

impl Type {
    /// `t` with `Provided r s` in the row of its last runtime arrow, the
    /// one its call performs, or of the task it is; unchanged without one.
    #[must_use]
    pub fn with_provided(&self, r: &Row, s: &Type) -> Type {
        match self {
            Type::Fun(p, stage, res) => {
                let inner = res.with_provided(r, s);
                if inner != **res {
                    return Type::Fun(p.clone(), stage.clone(), Rc::new(inner));
                }
                let Stage::Runtime(sr, e) = stage else {
                    return self.clone();
                };
                let mut sr = sr.clone();
                sr.elems
                    .insert(provided(), Rc::from([Type::Tag(r.clone()), s.clone()]));
                Type::Fun(p.clone(), Stage::Runtime(sr, e.clone()), res.clone())
            }
            Type::Eff(row, e, a) => {
                let mut row = row.clone();
                row.elems
                    .insert(provided(), Rc::from([Type::Tag(r.clone()), s.clone()]));
                Type::Eff(row, e.clone(), a.clone())
            }
            Type::Captured(t, c) => Type::Captured(Rc::new(t.with_provided(r, s)), c.clone()),
            other => other.clone(),
        }
    }

    pub fn con(module: &str, name: &str) -> Type {
        Type::Con(Path::new(module, name))
    }

    pub fn fun(param: Type, stage: Stage, result: Type) -> Type {
        Type::Fun(Rc::new(param), stage, Rc::new(result))
    }

    pub fn app(head: Type, arg: Type) -> Type {
        match head {
            Type::Stuck(fun, args) => Type::Stuck(fun, args.iter().cloned().chain([arg]).collect()),
            head => Type::App(Rc::new(head), Rc::new(arg)),
        }
    }
}

impl fmt::Display for Var {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Var::Named(n) => write!(f, "{n}"),
            Var::Meta(m) => write!(f, "?{m}"),
        }
    }
}

impl fmt::Display for Row {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut parts: Vec<String> = self
            .elems
            .iter()
            .map(|(n, args)| {
                let mut s = n.name.to_string();
                for a in args.iter() {
                    let _ = write!(s, " {}", Atom(a));
                }
                s
            })
            .collect();
        parts.extend(self.vars.iter().map(|v| {
            let mut s = v.to_string();
            for n in self.less_of(v) {
                let _ = write!(s, " - {}", n.name);
            }
            s
        }));
        if parts.is_empty() {
            write!(f, "none")
        } else {
            write!(f, "{{{}}}", parts.join(", "))
        }
    }
}

impl fmt::Display for Caps {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut parts: Vec<String> = self
            .atoms
            .iter()
            .chain(&self.vars)
            .map(ToString::to_string)
            .collect();
        if self.owner {
            parts.push("owner".into());
        }
        write!(f, "{{{}}}", parts.join(", "))
    }
}

impl fmt::Display for Stage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Stage::Pure => write!(f, "->"),
            Stage::Runtime(r, e) => write!(f, "->{{{r}; {e}}}"),
        }
    }
}

/// A type in argument position: parenthesized unless atomic.
struct Atom<'a>(&'a Type);

impl fmt::Display for Atom<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Type::Var(_)
            | Type::Con(_)
            | Type::Record(_)
            | Type::Tuple(_)
            | Type::Impl(..)
            | Type::Tag(_) => {
                write!(f, "{}", self.0)
            }
            Type::Dict(_, args) | Type::Stuck(_, args) if args.is_empty() => {
                write!(f, "{}", self.0)
            }
            t => write!(f, "({t})"),
        }
    }
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Type::Var(v) => write!(f, "{v}"),
            Type::Con(p) => match witness_id(&p.module) {
                Some(id) => write!(f, "{}#{id}", p.name),
                None => write!(f, "{}", p.name),
            },
            Type::App(h, a) => write!(f, "{h} {}", Atom(a)),
            Type::Fun(p, s, r) => write!(f, "{} {s} {r}", Atom(p)),
            Type::Eff(r, e, t) => write!(f, "Eff {r} {e} {}", Atom(t)),
            Type::EffOf(r, e) => write!(f, "Eff {r} {e}"),
            Type::Ref(t) => write!(f, "Ref {}", Atom(t)),
            Type::Layer(i, e, o) => write!(f, "Layer {i} {e} {o}"),
            Type::Record(fs) => {
                let fields: Vec<String> = fs
                    .fields
                    .iter()
                    .map(|(l, t)| format!("{l} : {t}"))
                    .collect();
                match &fs.tail {
                    Some(v) => write!(f, "{{{} | {v}}}", fields.join(", ")),
                    None => write!(f, "{{{}}}", fields.join(", ")),
                }
            }
            Type::Tuple(ts) => {
                let parts: Vec<String> = ts.iter().map(ToString::to_string).collect();
                write!(f, "({})", parts.join(", "))
            }
            Type::Errors(r) => write!(f, "Errors {r}"),
            Type::Caps(c) => write!(f, "Captures {c}"),
            Type::Impl(ri, r) if ri.is_none() => match r.elems.keys().next() {
                Some(s) if r.elems.len() == 1 && r.vars.is_empty() => write!(f, "{}.Impl", s.name),
                _ => write!(f, "ServiceImpl {r}"),
            },
            Type::Impl(ri, r) => write!(f, "ServiceImplIn {ri} {r}"),
            Type::Tag(r) => write!(f, "ServiceTag {r}"),
            Type::Dict(c, args) => {
                write!(f, "{}.Dict", c.name)?;
                for a in args.iter() {
                    write!(f, " {}", Atom(a))?;
                }
                Ok(())
            }
            Type::Stuck(fun, args) => {
                write!(f, "{fun}")?;
                args.iter().try_for_each(|a| write!(f, " {}", Atom(a)))
            }
            Type::Module(sig) | Type::OpenedModule(sig, _) => write!(f, "Module {}", sig.name),
            Type::Exists(k, sig, body) => write!(f, "exists {k} : {}. {body}", sig.name),
            Type::OpenedExists(sig, _, body) => write!(f, "exists _ : {}. {body}", sig.name),
            Type::Env(r) => write!(f, "Env {r}"),
            Type::Forall(s) => {
                let vars: Vec<&str> = s.vars.iter().map(|(n, _)| &**n).collect();
                write!(f, "forall {}. {}", vars.join(" "), s.body)
            }
            Type::Captured(t, c) => write!(f, "{}^{c}", Atom(t)),
            Type::Bounded(t, c) => write!(f, "{}^<={c}", Atom(t)),
        }
    }
}

pub mod unified;

#[cfg(test)]
mod tests;
