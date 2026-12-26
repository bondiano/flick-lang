//! The sealed capabilities `Send`, `Share` and `DeepImmutable`, derived from
//! everything a value reaches (`docs/formal/capabilities.md` §2) on the types
//! of the checker. `ownership/capabilities.rs` states the same derivation on
//! storage shapes, with what each class means of a value.
//!
//! A derivation also tells what a value *reaches*: there the variables of
//! the type and the qualifiers inside it count where they occur, and only
//! what is not `Send` in the type itself is storage only its owner may use.

mod named;

use std::cell::RefCell;
use std::collections::HashMap;
use std::mem;
use std::rc::Rc;

use super::exclusive::slot;
use super::regions::is_hidden_row;
use super::{Check, Checker, PremiseNeed, error};
pub(super) use crate::ownership::capabilities::Class;
use crate::ownership::capabilities::{Given, implied};
use crate::syntax::{Name, Path};
use crate::types::{Caps, Fields, Premise, Row, Scheme, Type, Var};

const MAX_DEPTH: usize = 128;

/// How one part of a value fares, the worst last.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Verdict {
    Holds,
    /// It waits on a type that is not known.
    Open,
    Fails,
}

/// Which variables of a type count where they occur.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reach {
    /// None: the class is asked of what they stand for.
    Asked,
    /// All but the ones a constructor hides in its value.
    Free,
    /// Regions and capture rows.
    Captures,
}

/// The suffix of a variable that a constructor hides in its value.
const HIDDEN: &str = "'hidden";
/// The suffix of a region that stands for a parameter of a type.
const REGION: &str = "'region";

/// A derivation in progress.
struct Walk {
    class: Class,
    givens: Vec<(Given, Type)>,
    reach: Reach,
    /// Inside a qualifier that rules out storage only its owner may use.
    bounded: bool,
    /// The named types being unfolded, each assumed to hold: values are
    /// finite, so a recursive occurrence reaches only smaller ones.
    seen: Vec<(Type, Class)>,
    unfolds: usize,
    /// How many parts those types have together.
    parts: usize,
}

impl Walk {
    fn new(class: Class, reach: Reach, bounded: bool, premises: &[Premise]) -> Self {
        Self {
            class,
            givens: held(premises).collect(),
            reach,
            bounded,
            seen: Vec::new(),
            unfolds: 0,
            parts: 0,
        }
    }

    /// Code a value runs: a qualifier around it says what it captures.
    fn code(&self) -> Verdict {
        holds(self.bounded && self.class != Class::Frozen)
    }
}

/// The class every argument of a named type needs; `None` when none is enough.
type Needs<K> = RefCell<HashMap<(Path, K), Option<Class>>>;

/// What named types derive, each read once.
#[derive(Clone, Default)]
pub(super) struct Facts {
    /// The class every argument of an opaque type needs for a class.
    contracts: Rc<Needs<Class>>,
    /// The class every argument needs for the fields to be `Send`, inside a
    /// qualifier or not.
    needs: Needs<bool>,
}

/// What `premises` give of capabilities.
fn held(premises: &[Premise]) -> impl Iterator<Item = (Given, Type)> {
    premises.iter().filter_map(|p| match p {
        Premise::Holds(given, t) | Premise::ErrorsHold(given, t) => Some((*given, t.clone())),
        Premise::Overlay(_) => None,
    })
}

/// That a value of the variable `name` has every capability.
pub(super) fn all_capabilities(name: &Name) -> [Premise; 2] {
    let v = Type::Var(Var::Named(name.clone()));
    [Given::Class(Class::Frozen), Given::Dup].map(|given| Premise::Holds(given, v.clone()))
}

const fn holds(yes: bool) -> Verdict {
    if yes { Verdict::Holds } else { Verdict::Fails }
}

fn all(parts: impl IntoIterator<Item = Verdict>) -> Verdict {
    let mut worst = Verdict::Holds;
    for verdict in parts {
        worst = worst.max(verdict);
        if worst == Verdict::Fails {
            break;
        }
    }
    worst
}

/// The variable `t` is, as a type, an error row or a capture row.
fn variable(t: &Type) -> Option<&Var> {
    match t {
        Type::Var(v) => Some(v),
        Type::Errors(r) if r.elems.is_empty() && r.vars.len() == 1 => r.vars.first(),
        Type::Caps(c) if c.atoms.is_empty() && c.vars.len() == 1 && !c.owner => c.vars.first(),
        _ => None,
    }
}

impl Checker<'_> {
    /// The capabilities instances need, once every type and qualifier is
    /// inferred.
    pub(super) fn settle_capabilities(&mut self) -> Check<()> {
        for need in mem::take(&mut self.premises) {
            let PremiseNeed {
                premise,
                givens,
                learned,
            } = need;
            let (class, t, proven) = match premise {
                Premise::Holds(Given::Class(class), t) => {
                    let has = |this: &mut Self| this.has(class, &t, &givens);
                    let proven = self.under_givens(&learned, has);
                    (class, t, proven)
                }
                Premise::ErrorsHold(Given::Class(class), t) => {
                    let has = |this: &mut Self| {
                        let mut walk = Walk::new(class, Reach::Asked, false, &givens);
                        this.argument_holds(&this.zonk(&t), &mut walk, 0) == Verdict::Holds
                    };
                    let proven = self.under_givens(&learned, has);
                    (class, t, proven)
                }
                _ => continue,
            };
            if !proven {
                return error(
                    "Capability",
                    format!("`{}` is not `{class:?}`", self.zonk(&t)),
                );
            }
        }
        Ok(())
    }

    /// Whether `class` holds of a value of `t` under `givens`.
    pub(super) fn has(&self, class: Class, t: &Type, givens: &[Premise]) -> bool {
        let mut walk = Walk::new(class, Reach::Asked, false, givens);
        self.derive(&self.zonk(t), &mut walk, 0) == Verdict::Holds
    }

    /// Whether a value of `t` reaches no storage only its owner may use
    /// through its own parts; `bounded` inside a qualifier that says what its
    /// code captures.
    pub(super) fn reach_holds(&self, t: &Type, bounded: bool) -> bool {
        let mut walk = Walk::new(Class::Send, Reach::Free, bounded, &[]);
        self.derive(&self.zonk(t), &mut walk, 0) != Verdict::Fails
    }

    /// Whether several owners may hold the payload of an `atomic` slot.
    pub(super) fn shares_slot(&self, payload: &Type) -> bool {
        let mut walk = Walk::new(Class::Share, Reach::Free, true, &[]);
        self.derive(&self.zonk(payload), &mut walk, 0) == Verdict::Holds
    }

    /// Whether code that captures a value of `t` may leave its owner under
    /// `givens`. A region, a capture row and a qualifier count where they
    /// occur.
    pub(super) fn sends_captured(&self, t: &Type, givens: &[Premise]) -> bool {
        let mut walk = Walk::new(Class::Send, Reach::Captures, false, givens);
        self.derive(&self.without_bounded_code(&self.zonk(t)), &mut walk, 0) != Verdict::Fails
    }

    /// `t` without the code whose qualifier says what it captures. A qualifier
    /// around data or a variable says nothing of the storage its type shows.
    fn without_bounded_code(&self, t: &Type) -> Type {
        let rc = |x: &Rc<Type>| Rc::new(self.without_bounded_code(x));
        match t {
            Type::Captured(x, _) | Type::Bounded(x, _) if self.is_callable(x) => {
                Type::con("Prelude", "Unit")
            }
            Type::Captured(x, c) => Type::Captured(rc(x), c.clone()),
            Type::Bounded(x, c) => Type::Bounded(rc(x), c.clone()),
            Type::Caps(_) => Type::con("Prelude", "Unit"),
            Type::Forall(s) => Type::Forall(Rc::new(Scheme {
                body: self.without_bounded_code(&s.body),
                ..(**s).clone()
            })),
            Type::App(h, a) => Type::App(rc(h), rc(a)),
            Type::Ref(x) => Type::Ref(rc(x)),
            Type::Tuple(ts) => {
                Type::Tuple(ts.iter().map(|t| self.without_bounded_code(t)).collect())
            }
            Type::Record(f) => Type::Record(Fields {
                fields: (f.fields.iter())
                    .map(|(l, t)| (l.clone(), self.without_bounded_code(t)))
                    .collect(),
                ..f.clone()
            }),
            _ => t.clone(),
        }
    }

    fn given(&self, t: &Type, walk: &Walk) -> bool {
        if walk.givens.is_empty() {
            return false;
        }
        let same = |given: &Type| {
            let given = self.zonk(given);
            match (variable(&given), variable(t)) {
                (Some(a), Some(b)) => a == b,
                _ => given == *t,
            }
        };
        let of: Vec<Given> = (walk.givens.iter())
            .filter(|(_, given)| same(given))
            .map(|(given, _)| *given)
            .collect();
        implied(&of, walk.class)
    }

    fn lifetime(&self, v: &Var) -> bool {
        self.is_region(v) || matches!(v, Var::Named(n) if n.ends_with(REGION))
    }

    fn variable_holds(&self, v: &Var, walk: &Walk) -> Verdict {
        if self.given(&Type::Var(v.clone()), walk) {
            return Verdict::Holds;
        }
        if self.lifetime(v) {
            return Verdict::Holds;
        }
        let counted = match walk.reach {
            Reach::Free => match v {
                Var::Named(n) => !n.ends_with(HIDDEN),
                Var::Meta(_) => true,
            },
            Reach::Asked | Reach::Captures => false,
        };
        if counted && walk.class == Class::Send {
            return Verdict::Holds;
        }
        match v {
            // a type nothing fixed stands for any type, so for one that holds
            Var::Meta(_) if walk.reach == Reach::Asked => Verdict::Holds,
            Var::Meta(_) => Verdict::Open,
            Var::Named(_) => Verdict::Fails,
        }
    }

    /// Whether `walk.class` holds of a value of `t`, a zonked type.
    fn derive(&self, t: &Type, walk: &mut Walk, depth: usize) -> Verdict {
        if depth > MAX_DEPTH {
            return Verdict::Fails;
        }
        // `Errors e`, which publishes nothing, whatever its row is given
        if matches!(t, Type::Errors(_)) {
            return Verdict::Fails;
        }
        if self.given(t, walk) {
            return Verdict::Holds;
        }
        let next = depth + 1;
        match self.follow(t) {
            Type::Var(v) => self.variable_holds(&v, walk),
            Type::Fun(..)
            | Type::Module(_)
            | Type::OpenedModule(..)
            | Type::Exists(..)
            | Type::OpenedExists(..) => walk.code(),
            Type::Eff(_, errors, result) => self.outcome(&errors, &result, false, walk, next),
            // a cell stays with its owner; the rest publish no contract
            Type::Ref(_)
            | Type::Errors(_)
            | Type::Env(_)
            | Type::EffOf(..)
            | Type::Layer(..)
            | Type::Impl(..) => Verdict::Fails,
            Type::Stuck(..) if walk.reach != Reach::Asked && walk.class == Class::Send => {
                Verdict::Holds
            }
            Type::Stuck(..) => Verdict::Open,
            // a service named as a value, and evidence, hold no storage
            Type::Tag(_) | Type::Dict(..) => Verdict::Holds,
            Type::Forall(s) => {
                let outer = walk.givens.len();
                // each use picks what the variables stand for
                let class = Given::Class(walk.class);
                let bound = |(n, _): &(Name, _)| (class, Type::Var(Var::Named(n.clone())));
                walk.givens.extend(s.vars.iter().map(bound));
                walk.givens.extend(held(&s.premises));
                let verdict = self.derive(&s.body, walk, next);
                walk.givens.truncate(outer);
                verdict
            }
            Type::Tuple(ts) => all(ts.iter().map(|t| self.derive(t, walk, next))),
            Type::Record(f) => self.fields_hold(&f, false, walk, next),
            // a capture row as an argument: what the code under it holds
            Type::Caps(c) => holds(!c.owner).max(self.captures_hold(&c, walk)),
            // a value bound is on lifetimes: the code under it says by its own
            // type whether it admits storage only its owner may use
            Type::Bounded(inner, c) => {
                let row = match walk.reach {
                    Reach::Asked => self.captures_hold(&self.zonk_caps(&c), walk),
                    Reach::Free | Reach::Captures => Verdict::Holds,
                };
                row.max(self.derive(&inner, walk, next))
            }
            Type::Captured(inner, c) => {
                let c = self.zonk_caps(&c);
                if walk.reach == Reach::Asked {
                    let verdict = self.captures_hold(&c, walk);
                    if verdict != Verdict::Holds {
                        return verdict;
                    }
                }
                // the hidden row of bare data admits what a bare type admits
                let bounded = !c.owner && !c.vars.iter().any(is_hidden_row);
                let outer = mem::replace(&mut walk.bounded, bounded);
                let verdict = self.derive(&inner, walk, next);
                walk.bounded = outer;
                verdict
            }
            t @ (Type::Con(_) | Type::App(..)) => self.named(&t, walk, next),
        }
    }

    /// The argument `t` of a type: a type, or what a row stands for.
    fn argument_holds(&self, t: &Type, walk: &mut Walk, depth: usize) -> Verdict {
        match t {
            Type::Errors(r) => self.errors_hold(r, walk, depth),
            t => self.derive(t, walk, depth),
        }
    }

    fn errors_hold(&self, r: &Row, walk: &mut Walk, depth: usize) -> Verdict {
        let known = all(r.elems.iter().map(|(p, args)| {
            let error = args.iter().cloned().fold(Type::Con(p.clone()), Type::app);
            self.derive(&error, walk, depth + 1)
        }));
        known.max(all(r.vars.iter().map(|v| self.variable_holds(v, walk))))
    }

    /// What a capture row names but the owner element: a region is a
    /// lifetime and no obstacle, a type or row variable needs the class.
    fn captures_hold(&self, c: &Caps, walk: &Walk) -> Verdict {
        let vars = c.atoms.iter().filter(|v| !self.lifetime(v)).chain(&c.vars);
        all(vars.map(|v| self.variable_holds(v, walk)))
    }

    /// A computation: its qualifier says what it captures, and it gives its
    /// result and its errors. A `lazy` one keeps its outcome for everyone who
    /// awaits it, so that outcome is shared.
    fn outcome(
        &self,
        errors: &Row,
        result: &Type,
        lazy: bool,
        walk: &mut Walk,
        depth: usize,
    ) -> Verdict {
        if walk.code() != Verdict::Holds {
            return Verdict::Fails;
        }
        if walk.reach != Reach::Asked && !lazy {
            return Verdict::Holds;
        }
        let class = if lazy { Class::Share } else { walk.class };
        let outer = mem::replace(&mut walk.class, class);
        let verdict = (self.derive(result, walk, depth)).max(self.errors_hold(errors, walk, depth));
        walk.class = outer;
        verdict
    }

    /// The fields of a record; in the payload of an `Owned` (`owned`) a
    /// mutable slot moves with its owner.
    fn fields_hold(&self, f: &Fields, owned: bool, walk: &mut Walk, depth: usize) -> Verdict {
        let class = walk.class;
        let slots = all(f.fields.values().map(|value| {
            let (mode, field) = slot(value);
            let need = match (mode, class) {
                (None, _) => class,
                (Some(_), Class::Send) if owned => Class::Send,
                (Some("Atomic"), Class::Send | Class::Share) => Class::Share,
                _ => return Verdict::Fails,
            };
            walk.class = need;
            let verdict = self.derive(field, walk, depth);
            walk.class = class;
            verdict
        }));
        slots.max(all(f.tail.iter().map(|v| self.variable_holds(v, walk))))
    }
}
