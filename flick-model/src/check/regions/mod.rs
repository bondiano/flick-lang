//! Regions and captures (`docs/formal/regions.md` §2), written from the
//! document and not from flick-core's `types/regions/`: ⌈·⌉ (§2.1), the
//! obligations of (≤-Cap), (Lam), (Task), (Con) and (Inst) and their least
//! solution (§2.6), (Scope) (§2.3), `Outlives` (§2.4) and (Err-Raise)
//! (§2.5). An obligation waits for the end of the declaration, when every
//! type it names is known: a capture row grows to the least set its
//! obligations need, and a meta outside a `scope` never takes its region.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::slice;

use super::{Check, Checker, error};

mod captured;
mod data;
mod leases;
mod live;
mod local;
mod owner;
mod provided;
mod qualifiers;
mod reach;
mod scope;
mod solve;
use crate::syntax::{Con, Name, Path, Term};
use crate::types::{Caps, Fields, Kind, Premise, Row, Scheme, Type, Var};
pub(crate) use live::live_service;
pub(in crate::check) use live::{
    add_live, arg_caps, drop_empty_live, is_hidden_row, live_arg, live_stage, place_qualifiers,
    regions_of,
};
pub(in crate::check) use scope::names_into;

/// `⋃ ⌈held⌉ ⊆ ⋃ ⌈within⌉ ∪ allowed`.
#[derive(Clone, Debug)]
pub(super) struct Hold {
    held: Vec<Type>,
    within: Vec<Type>,
    allowed: Caps,
    rule: &'static str,
    givens: super::row_facts::Givens,
    /// Scheme-bound facts in force where the obligation was generated.
    bounds: Vec<(Var, Caps)>,
    /// The capabilities assumed there, which tell what captured code holds.
    premises: Vec<Premise>,
    /// The code has no type around it: a capture row it holds stands for
    /// storage only its owner may use.
    bare: bool,
}

/// `Outlives C ϱ` and the facts in force where it is needed.
type Need = (Caps, Type, Vec<(Caps, Type)>);

/// A row obligation whose owner is not known until its enclosing call closes.
#[derive(Clone)]
struct ProvidedNeed {
    row: Row,
    within: Row,
    givens: Vec<(Row, Type)>,
}

/// What the rules of regions keep while a declaration is checked.
#[derive(Clone, Default)]
pub(super) struct Regions {
    holds: Vec<Hold>,
    /// Each region a `scope` of the declaration binds: its level and the
    /// region of the `scope` around it.
    scopes: HashMap<Name, (u32, Option<Name>)>,
    /// Allocation order of each `scope` region, shared with `signature`.
    scope_order: HashMap<Name, u32>,
    /// Monotonic counter shared by `scope_order` and `signature` so a
    /// signature variable outlives only scopes opened after it (#2404).
    next_order: u32,
    /// The `scope`s around the position being checked, innermost last.
    open: Vec<Name>,
    /// The variables of kind `Region`: a signature's and metas.
    pub(super) kinds: HashSet<Var>,
    /// The regions a higher-rank parameter's `∀` binds: a value one bounds
    /// is a lease, which cannot leave the callback whatever its type.
    pub(super) leases: HashSet<Var>,
    /// Rigid variables of signatures, with their allocation order: each
    /// outlives every `scope` opened inside its body, after it (§2.4).
    pub(super) signature: HashMap<Var, u32>,
    /// The errors of each step under a `scope`, with the `scope`s open.
    raised: Vec<(Row, Vec<Name>)>,
    /// `Outlives C ϱ` an instance needs, with the facts `Θ` in force there.
    needs: Vec<Need>,
    /// `Θ` of the signatures around the position being checked.
    pub(super) facts: Vec<(Caps, Type)>,
    /// The region each `scope` around binds its name to, innermost last.
    renamed: Vec<(Name, Name)>,
    /// The regions of the `scope`s and `provide`s around, innermost last.
    nest: Vec<Name>,
    /// `Provided R ϱ` of the signatures around (§2.7).
    givens: Vec<(Row, Type)>,
    /// Value bounds of rigid variables introduced by a signed declaration.
    bounds: Vec<(Var, Caps)>,
    pending_provided: Vec<ProvidedNeed>,
    /// The calls being checked, innermost last: the unknown `Scope`
    /// regions of steps of their task arguments, each with the `scope`
    /// innermost there.
    calls: Vec<Vec<(Type, Name)>>,
    /// While an argument of type `Eff` is checked: its call, and how many
    /// `scope`s are open there.
    task_argument: Option<(usize, usize)>,
    /// The region of `Scope` the stage of the λ or task being checked
    /// names, once known, with how many `scope`s are open there.
    declared: Option<(Type, usize)>,
}

/// The element `Scope ϱ` of a row of services.
pub(crate) fn scope_service() -> Path {
    Path::new("Prelude", "Scope")
}

pub(super) fn owner(s: &Name) -> Type {
    Type::app(
        Type::con("Fiber", "Owner"),
        Type::Var(Var::Named(s.clone())),
    )
}

const SCALARS: [&str; 15] = [
    "Int", "Int8", "Int16", "Int64", "UInt8", "UInt16", "UInt32", "UInt64", "Float", "Float32",
    "BigInt", "String", "Bool", "Unit", "Never",
];

impl Checker<'_> {
    pub(super) fn is_region(&self, v: &Var) -> bool {
        self.regions.kinds.contains(v)
    }

    /// Records `⋃ ⌈held⌉ ⊆ ⋃ ⌈within⌉ ∪ allowed`, decided at the end.
    pub(super) fn hold(
        &mut self,
        held: &[Type],
        within: &[Type],
        allowed: &Caps,
        rule: &'static str,
    ) {
        self.regions.holds.push(Hold {
            held: held.to_vec(),
            within: within.to_vec(),
            allowed: allowed.clone(),
            rule,
            givens: self.branch_givens(),
            bounds: self.regions.bounds.clone(),
            premises: if rule == owner::CAPTURE_OWNER {
                self.premise_givens.clone()
            } else {
                Vec::new()
            },
            bare: false,
        });
    }

    /// A capture row inference has yet to solve.
    pub(super) fn fresh_caps(&mut self) -> Caps {
        Caps::var(Var::Meta(self.meta()))
    }

    /// (Con): the fields of `K ē`; captures a field hides go into the
    /// qualifier of the data, which a type without hidden storage needs not.
    pub(super) fn construct<'e>(
        &mut self,
        c: &Con,
        args: impl IntoIterator<Item = &'e Term>,
        at: &Term,
    ) -> Check<Type> {
        let mut t = self.constructor(&c.ty.module, &c.name)?;
        self.note_instance(at);
        let mut fields = Vec::new();
        for a in args {
            let Type::Fun(p, _, r) = self.resolve(&t) else {
                return error("Con", format!("`{}` takes fewer fields", c.name));
            };
            let field = if self.hidden(&p, &mut Vec::new()) {
                let q = self.fresh_caps();
                Type::Captured(p, q)
            } else {
                (*p).clone()
            };
            self.check(a, &field)?;
            fields.push(field);
            t = (*r).clone();
        }
        let t = self.retain_storage(t, &fields);
        if !self.hidden(&t, &mut Vec::new()) {
            return Ok(t);
        }
        let q = self.fresh_caps();
        self.hold(&fields, slice::from_ref(&t), &q, "Con");
        Ok(Type::Captured(Rc::new(t), q))
    }

    /// (Inst): each `αᵢ^D` of the scheme bounds what `αᵢ` becomes, and `Θ`
    /// is needed at the instance.
    pub(super) fn instance_premises(&mut self, s: &Scheme, map: &HashMap<Name, super::Inst>) {
        self.note_owned_forms(s, map);
        for overlay in s.map_premises(|t| super::substitute(t, map)) {
            self.need_premise(overlay);
        }
        self.remember_row_instances(&super::substitute(&s.body, map));
        let mut bounds = Vec::new();
        bounded_vars(&s.body, &s.vars, &mut bounds);
        for (a, d) in bounds {
            let t = super::substitute(&Type::Var(Var::Named(a)), map);
            let d = super::generalize::substitute_caps(&d, map);
            self.hold(&[t], &[], &d, "Inst");
        }
        for (c, r) in &s.outlives {
            let c = super::generalize::substitute_caps(c, map);
            let r = super::substitute(r, map);
            let facts = self.regions.facts.clone();
            self.regions.needs.push((c, r, facts));
        }
    }
    /// A signed body assumes its scheme's bound facts, just as it assumes
    /// Outlives and Provided. Uses of the scheme still prove (Inst).
    pub(super) fn give_bounds(&mut self, s: &Scheme, map: &HashMap<Name, super::Inst>) {
        let mut bounds = Vec::new();
        bounded_vars(&s.body, &s.vars, &mut bounds);
        for (name, bound) in bounds {
            let t = super::substitute(&Type::Var(Var::Named(name)), map);
            if let Type::Var(variable) = t {
                let bound = super::generalize::substitute_caps(&bound, map);
                self.regions.bounds.push((variable, bound));
            }
        }
    }

    /// Variables of pending region obligations remain monomorphic (Gen,
    /// core.md §2.5 item 4). A later argument/call can still fix their owner.
    pub(super) fn open_region_metas(&self) -> BTreeSet<u32> {
        let mut metas = BTreeSet::new();
        let unconditional = self.equalities.is_empty()
            && self.row_equalities.is_empty()
            && self.cap_equalities.is_empty();
        for hold in &self.regions.holds {
            // An inferred allowance can still grow at settlement. Closing it
            // at `let` would lose what later elements of a list contributed.
            let mut keep_open = |c: Caps| {
                for v in c.vars {
                    if let Var::Meta(m) = v {
                        metas.insert(m);
                    }
                }
            };
            keep_open(self.zonk_caps(&hold.allowed));
            for t in &hold.within {
                keep_open(self.qualifier(t));
            }
            // What code captures fixes no type: generalization reads it after.
            if hold.rule == owner::CAPTURE_OWNER {
                continue;
            }
            let unrefined = unconditional && hold.givens.is_empty() && !hold.within.is_empty();
            for held in &hold.held {
                // When the bound already admits the same type, the hold
                // imposes no constraint on its variables.
                if unrefined {
                    let ty = self.zonk(held);
                    if hold.within.iter().any(|within| self.zonk(within) == ty) {
                        continue;
                    }
                }
                self.metas(held, &mut metas);
            }
        }
        for (captures, owner, _) in &self.regions.needs {
            if !self.zonk_caps(captures).is_empty() {
                self.metas(owner, &mut metas);
                self.metas(
                    &Type::Captured(Rc::new(Type::con("Prelude", "Unit")), captures.clone()),
                    &mut metas,
                );
            }
        }
        for need in &self.regions.pending_provided {
            self.metas(&Type::Errors(need.row.clone()), &mut metas);
            self.metas(&Type::Errors(need.within.clone()), &mut metas);
        }
        metas
    }
}

/// The variables `α` of a scheme under a value bound `α^D`.
fn bounded_vars(t: &Type, vars: &[(Name, Kind)], out: &mut Vec<(Name, Caps)>) {
    let go = |t: &Type, out: &mut Vec<(Name, Caps)>| bounded_vars(t, vars, out);
    match t {
        Type::Bounded(x, d) => {
            if let Type::Var(Var::Named(a)) = &**x
                && vars.iter().any(|(v, _)| v == a)
            {
                out.push((a.clone(), d.clone()));
            }
            go(x, out);
        }
        Type::Captured(x, _) | Type::Eff(_, _, x) | Type::Ref(x) => go(x, out),
        Type::App(a, b) | Type::Fun(a, _, b) => {
            go(a, out);
            go(b, out);
        }
        Type::Tuple(ts) | Type::Dict(_, ts) => {
            ts.iter().for_each(|t| go(t, out));
        }
        Type::Stuck(f, ts) => {
            f.env().iter().chain(ts.iter()).for_each(|t| go(t, out));
        }
        Type::Record(Fields { fields, .. }) => fields.values().for_each(|t| go(t, out)),
        Type::Exists(_, _, b) | Type::OpenedExists(_, _, b) => go(b, out),
        _ => {}
    }
}
