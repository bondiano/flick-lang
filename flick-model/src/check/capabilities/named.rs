//! Capabilities of named types: the language's own, those derived from
//! constructors or an alias body, and the contracts of types whose
//! representation a module does not see.

use std::collections::HashMap;
use std::mem::{Discriminant, discriminant};

use flick_core::types::lang::{self, Lang};

use super::super::dicts::arg;
use super::super::generalize::{Inst, rigid_inst, substitute};
use super::super::{Checker, exclusive};
use super::{HIDDEN, REGION, Reach, Verdict, Walk, all, held, holds};
use crate::ownership::capabilities::{Class, Given};
use crate::syntax::{Name, Path};
use crate::translate::types::index::INDEX;
use crate::types::{Caps, Kind, Row, Scheme, Type, Var};

/// How many named types one derivation may unfold: an argument that grows on
/// each level makes a new type each time.
const MAX_UNFOLDS: usize = 1024;

/// How many parts the named types of one derivation may have together, as in
/// flick-core: an argument that doubles on each level outgrows the memory long
/// before `MAX_UNFOLDS` levels.
const MAX_PARTS: usize = 1 << 16;

/// The language's types whose values hold no storage at all.
const PLAIN: [Lang; 17] = [
    Lang::Unit,
    Lang::Never,
    Lang::Bool,
    Lang::Int,
    Lang::Float,
    Lang::BigInt,
    Lang::Int8,
    Lang::Int16,
    Lang::Int64,
    Lang::UInt8,
    Lang::UInt16,
    Lang::UInt32,
    Lang::UInt64,
    Lang::Float32,
    Lang::String,
    // a function without captures
    Lang::FuncRef,
    Lang::ServiceTag,
];

fn is(items: &[Lang], p: &Path) -> bool {
    items.iter().any(|&l| lang::is(l, &p.module, &p.name))
}

/// Whether values of `p` hold no storage: a plain type, an index of a type,
/// or the evidence the compiler passes, which no source names.
fn is_plain(p: &Path) -> bool {
    is(&PLAIN, p) || &*p.module == INDEX || &*p.module == "$internal"
}

/// The head of `t` and its arguments.
fn spine(t: &Type) -> (&Type, Vec<&Type>) {
    let mut args = Vec::new();
    let mut head = t;
    while let Type::App(h, a) = head {
        args.push(&**a);
        head = h;
    }
    args.reverse();
    (head, args)
}

/// Counts the parts of `t` and tells whether there are more than `MAX_PARTS`.
fn outgrows(t: &Type, parts: &mut usize) -> bool {
    *parts += 1;
    if *parts > MAX_PARTS {
        return true;
    }
    match t {
        Type::App(a, b) | Type::Fun(a, _, b) => outgrows(a, parts) || outgrows(b, parts),
        Type::Tuple(ts) | Type::Dict(_, ts) | Type::Stuck(_, ts) => {
            ts.iter().any(|t| outgrows(t, parts))
        }
        Type::Record(f) => f.fields.values().any(|t| outgrows(t, parts)),
        Type::Eff(_, _, t)
        | Type::Ref(t)
        | Type::Exists(_, _, t)
        | Type::OpenedExists(_, _, t)
        | Type::Captured(t, _)
        | Type::Bounded(t, _) => outgrows(t, parts),
        Type::Forall(s) => outgrows(&s.body, parts),
        _ => false,
    }
}

/// Whether values of a type of `kind` can reach storage.
fn stores(kind: &Kind) -> bool {
    match kind {
        Kind::Type | Kind::Errors | Kind::Fields => true,
        Kind::Arrow(_, result) => stores(result),
        Kind::Services | Kind::Region | Kind::Captures => false,
    }
}

/// The variable `name` of `kind` as an argument.
fn argument(name: &str, kind: &Kind) -> Type {
    let v = Var::Named(name.into());
    match kind {
        Kind::Services | Kind::Errors => Type::Errors(Row::var(v)),
        Kind::Captures => Type::Caps(Caps::var(v)),
        _ => Type::Var(v),
    }
}

/// The constructor of types `t` is built with, when it has one.
fn shape(t: &Type) -> Option<Discriminant<Type>> {
    let known = match t {
        Type::App(..) => matches!(spine(t).0, Type::Con(_)),
        _ => matches!(
            t,
            Type::Con(_)
                | Type::Ref(_)
                | Type::Tuple(_)
                | Type::Record(_)
                | Type::Fun(..)
                | Type::Eff(..)
        ),
    };
    known.then(|| discriminant(t))
}

/// Binds the variables of `pattern` in `map` so that it is `t`: `Open` when
/// `t` may still become it.
fn matches(
    pattern: &Type,
    t: &Type,
    vars: &[(Name, Kind)],
    map: &mut HashMap<Name, Type>,
) -> Verdict {
    if let Some(Var::Named(n)) = super::variable(pattern)
        && vars.iter().any(|(v, _)| v == n)
    {
        return match map.get(n) {
            Some(bound) if bound != t => Verdict::Open,
            Some(_) => Verdict::Holds,
            None => {
                map.insert(n.clone(), t.clone());
                Verdict::Holds
            }
        };
    }
    match (pattern, t) {
        (Type::App(h, a), Type::App(h2, a2)) => {
            matches(h, h2, vars, map).max(matches(a, a2, vars, map))
        }
        (Type::Con(_), Type::Con(_)) => holds(pattern == t),
        (Type::Ref(a), Type::Ref(b)) => matches(a, b, vars, map),
        (Type::Tuple(a), Type::Tuple(b)) if a.len() == b.len() => all(a
            .iter()
            .zip(b.iter())
            .map(|(a, b)| matches(a, b, vars, map))),
        _ if pattern == t => Verdict::Holds,
        // two constructors of types never meet
        _ if shape(pattern).is_some() && shape(t).is_some() && shape(pattern) != shape(t) => {
            Verdict::Fails
        }
        _ => Verdict::Open,
    }
}

impl Checker<'_> {
    /// [`Self::derive`] of a named type, or of a variable applied to
    /// arguments.
    pub(super) fn named(&self, t: &Type, walk: &mut Walk, depth: usize) -> Verdict {
        let (head, args) = spine(t);
        let class = walk.class;
        let every = |walk: &mut Walk| all(args.iter().map(|a| self.derive(a, walk, depth)));
        let p = match head {
            Type::Con(p) => p,
            // a given of the variable covers each of its applications
            Type::Var(_) if self.given(head, walk) => return every(walk),
            Type::Var(v) => return self.variable_holds(v, walk),
            _ => return Verdict::Fails,
        };
        if is_plain(p) {
            return Verdict::Holds;
        }
        if is(&[Lang::List, Lang::Redacted], p) {
            return every(walk);
        }
        if is(&[Lang::LocalStorage], p) {
            return Verdict::Fails;
        }
        if *p == exclusive::owned() {
            let Some(payload) = args.first().filter(|_| class == Class::Send) else {
                return holds(class == Class::Send);
            };
            return match self.follow(payload) {
                Type::Record(f) => self.fields_hold(&self.zonk_fields(&f), true, walk, depth),
                _ => self.derive(payload, walk, depth),
            };
        }
        if is(&[Lang::Lazy, Lang::Seq], p) {
            let none = Row::none();
            let (errors, result) = match args[..] {
                [_, Type::Errors(errors), result] => (errors, result),
                [.., result] => (&none, result),
                [] => return walk.code(),
            };
            return self.outcome(errors, result, is(&[Lang::Lazy], p), walk, depth);
        }
        if is(&[Lang::Once], p) {
            return holds(class != Class::Share).max(every(walk));
        }
        let storage = self.decls.storage.get(p);
        if class == Class::Share && storage.is_some_and(|s| s.restricted) {
            return Verdict::Fails;
        }
        if walk.seen.iter().any(|(s, c)| s == t && *c == class) {
            return Verdict::Holds;
        }
        walk.unfolds += 1;
        if outgrows(t, &mut walk.parts) || walk.unfolds > MAX_UNFOLDS {
            return Verdict::Fails;
        }
        walk.seen.push((t.clone(), class));
        // a configuration of the machine holds the code of every module
        let own = self.config || p.module == self.module;
        let sealed = storage.is_some_and(|s| s.native || (s.opaque && !own));
        let verdict = if sealed || !self.represented(p) {
            // its values keep functions, which a qualifier around it bounds
            if storage.is_some_and(|s| s.hidden) && walk.code() != Verdict::Holds {
                Verdict::Fails
            } else {
                self.contract_holds(p, &args, walk, depth)
            }
        } else if let Some((params, body)) = self.decls.opaque.get(p) {
            // the parameters a partial application leaves out are assumed
            let outer = walk.givens.len();
            let map = (params.iter().enumerate())
                .map(|(i, n)| {
                    let inst = args.get(i).map_or_else(
                        || {
                            let v = Type::Var(Var::Named(n.clone()));
                            walk.givens.push((Given::Class(class), v.clone()));
                            Inst::Type(v)
                        },
                        |a| arg(a),
                    );
                    (n.clone(), inst)
                })
                .collect();
            let verdict = self.derive(&substitute(body, &map), walk, depth);
            walk.givens.truncate(outer);
            verdict
        } else {
            self.constructors_hold(p, t, walk, depth)
        };
        walk.seen.pop();
        verdict
    }

    /// Whether the checker knows what values of `p` are made of.
    fn represented(&self, p: &Path) -> bool {
        self.decls.variants.contains_key(p) || self.decls.opaque.contains_key(p)
    }

    /// Each constructor that can build `t`, through every field.
    fn constructors_hold(&self, p: &Path, t: &Type, walk: &mut Walk, depth: usize) -> Verdict {
        all(self.decls.variants[p].iter().map(|(name, _)| {
            let path = Path::new(&p.module, name);
            (self.decls.constructors.get(&path)).map_or(Verdict::Fails, |s| {
                self.constructor_holds(s, t, walk, depth)
            })
        }))
    }

    fn constructor_holds(&self, s: &Scheme, t: &Type, walk: &mut Walk, depth: usize) -> Verdict {
        let mut fields = Vec::new();
        let mut built = &s.body;
        while let Type::Fun(field, _, rest) = built {
            fields.push(&**field);
            built = rest;
        }
        while let Type::Captured(inner, _) | Type::Bounded(inner, _) = built {
            built = inner;
        }
        let mut bound = HashMap::new();
        match matches(built, t, &s.vars, &mut bound) {
            Verdict::Fails => return Verdict::Holds,
            Verdict::Open => return Verdict::Open,
            Verdict::Holds => {}
        }
        let map = (s.vars.iter())
            .map(|(n, k)| {
                let inst = bound.get(n).map_or_else(
                    || {
                        // what the fields capture is the row of the value: a bare
                        // one may capture storage only its owner may use
                        if *k == Kind::Captures {
                            return Inst::Caps(Caps {
                                owner: !walk.bounded,
                                ..Caps::default()
                            });
                        }
                        let kept = if *k == Kind::Region { REGION } else { HIDDEN };
                        rigid_inst(&format!("{n}{kept}"), k)
                    },
                    arg,
                );
                (n.clone(), inst)
            })
            .collect();
        let outer = walk.givens.len();
        walk.givens
            .extend(held(&s.map_premises(|t| substitute(t, &map))));
        let verdict = all(fields
            .iter()
            .map(|field| self.derive(&substitute(field, &map), walk, depth)));
        walk.givens.truncate(outer);
        verdict
    }

    /// A type without a visible body holds a class its module published,
    /// when its arguments have what the contract asks of them.
    fn contract_holds(&self, p: &Path, args: &[&Type], walk: &mut Walk, depth: usize) -> Verdict {
        let class = walk.class;
        let kinds = self.decls.params.get(p).map_or(&[][..], Vec::as_slice);
        let needs = match self.decls.storage.get(p) {
            // a claim: no representation to derive it from
            Some(s) if s.native || !self.represented(p) => {
                // a stronger class of the type gives a weaker one
                let implying: &[Class] = match class {
                    Class::Send => &[Class::Send, Class::Share, Class::Frozen],
                    Class::Share => &[Class::Share, Class::Frozen],
                    Class::Frozen => &[Class::Frozen],
                };
                let claim = |c: &Class| s.claims.iter().find(|claim| claim.0 == *c);
                implying.iter().find_map(claim).map(|c| c.1.clone())
            }
            None if !self.represented(p) => None,
            _ => self.published(p, class).map(|need| {
                let held = |(_, kind): &(usize, &Kind)| stores(kind);
                (kinds.iter().enumerate().filter(held))
                    .map(|(i, _)| (i, need))
                    .collect()
            }),
        };
        let Some(needs) = needs else {
            return Verdict::Fails;
        };
        let verdict = all(needs.iter().filter_map(|(i, need)| {
            walk.class = *need;
            let arg = args.get(*i)?;
            let row = kinds.get(*i) == Some(&Kind::Errors);
            Some(if row {
                self.argument_holds(arg, walk, depth)
            } else {
                self.derive(arg, walk, depth)
            })
        }));
        walk.class = class;
        verdict
    }

    /// The class the module of the opaque type `p` publishes it to need of
    /// each argument for `class`: the weakest under which its representation
    /// has `class`.
    fn published(&self, p: &Path, class: Class) -> Option<Class> {
        let key = (p.clone(), class);
        if let Some(need) = self.capability_facts.contracts.borrow().get(&key) {
            return *need;
        }
        let mut module = Checker::new(self.decls);
        module.module = p.module.clone();
        module.capability_facts.contracts = self.capability_facts.contracts.clone();
        let need = module.weakest(p, class, Reach::Asked, false).0;
        let mut contracts = self.capability_facts.contracts.borrow_mut();
        contracts.insert(key, need);
        need
    }

    /// The weakest class of every argument under which `p` has `class`, and
    /// whether a field waits on what an argument is.
    fn weakest(
        &self,
        p: &Path,
        class: Class,
        reach: Reach,
        bounded: bool,
    ) -> (Option<Class>, bool) {
        let mut waits = false;
        let kinds = self.decls.params.get(p).map_or(&[][..], Vec::as_slice);
        let params: Vec<Type> = (kinds.iter().enumerate())
            .map(|(i, k)| {
                let kept = if *k == Kind::Region { REGION } else { "" };
                argument(&format!("${i}{kept}"), k)
            })
            .collect();
        let applied = (params.iter().cloned()).fold(Type::Con(p.clone()), Type::app);
        let found = (class.weakest_needs().iter().copied()).find(|&need| {
            let mut walk = Walk::new(class, reach, bounded, &[]);
            let given = |(t, _): (&Type, _)| (Given::Class(need), t.clone());
            let held = params.iter().zip(kinds).filter(|(_, k)| stores(k));
            walk.givens = held.map(given).collect();
            let verdict = self.derive(&applied, &mut walk, 0);
            waits |= verdict == Verdict::Open;
            verdict == Verdict::Holds
        });
        (found, waits)
    }

    /// Whether the named type `t` reaches storage only its owner may use
    /// through its own parts: its arguments count where they occur, unless a
    /// part asks more than `Send` of one.
    pub(in crate::check) fn reaches_owner(&self, t: &Type, bounded: bool) -> bool {
        let (Type::Con(p), args) = spine(t) else {
            return false;
        };
        if is_plain(p) {
            return false;
        }
        // a head without its arguments is no value: its application is
        if args.len() < self.decls.params.get(p).map_or(0, Vec::len) {
            return false;
        }
        let key = (p.clone(), bounded);
        let known = self.capability_facts.needs.borrow().get(&key).copied();
        let need = known.unwrap_or_else(|| {
            let (found, waits) = self.weakest(p, Class::Send, Reach::Free, bounded);
            // fields that wait on an argument are read in each application
            let need = found.or(waits.then_some(Class::Frozen));
            self.capability_facts.needs.borrow_mut().insert(key, need);
            need
        });
        match need {
            None => true,
            Some(Class::Send) => false,
            Some(_) => !self.reach_holds(t, bounded),
        }
    }
}
