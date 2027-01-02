//! Following metas and replacing solved ones (`docs/formal/core.md`
//! §1.2); an opaque alias of the module being checked is its
//! representation there (`docs/formal/elaboration.md#an-opaque-alias-inside-its-module-resolves-through-its-representation`).

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use flick_core::types::lang::{self, Lang};

use super::dicts::arg;
use super::generalize::substitute;
use super::regions::{arg_caps, drop_empty_live, live_arg, live_service};
use super::{Checker, Solved};
use crate::syntax::{Name, Path};
use crate::type_let::symbol_text;
use crate::types::{Caps, Fields, Row, Scheme, Stage, Type, Var};
use crate::variance::spine;

impl Checker<'_> {
    pub(super) fn solution(&self, v: &Var) -> Option<&Solved> {
        match v {
            Var::Meta(m) => self.slots[*m as usize].solved.as_ref(),
            Var::Named(n) => self
                .equalities
                .iter()
                .rev()
                .find(|(x, _)| x == n)
                .map(|(_, s)| s),
        }
    }

    /// `t` with the metas at its head followed, and `EffOf ρ ρ' τ` as
    /// `Eff ρ ρ' τ`; a qualifier is kept, an opaque alias of the module
    /// is its representation, and a call of a `type let` is reduced.
    pub(super) fn follow(&self, t: &Type) -> Type {
        let t = self.unfolded(t);
        self.reduce_call(&t).map_or(t, |u| self.follow(&u))
    }

    /// [`Checker::follow`] but for calls, which a reduction follows itself.
    pub(super) fn unfolded(&self, t: &Type) -> Type {
        let t = self.heads(t);
        if let Some(projected) = self.project_field(&t) {
            return self.unfolded(&projected);
        }
        let transparent = self.decls.unfold_transparent(&t);
        if transparent != t {
            return self.unfolded(&transparent);
        }
        match self.unfold(&t).or_else(|| self.unfold_manifest(&t)) {
            Some(u) => self.unfolded(&u),
            None => t,
        }
    }

    /// Projects `Record.Field "l" T` to `{ l : T }` once its label is a known
    /// symbol, matching `row_primitives::record_shape` and `flick-core`.
    fn project_field(&self, t: &Type) -> Option<Type> {
        let Type::App(head, val) = t else {
            return None;
        };
        let Type::App(con, lbl) = self.heads(head) else {
            return None;
        };
        let Type::Con(p) = &*con else {
            return None;
        };
        if !lang::is(Lang::Field, &p.module, &p.name) {
            return None;
        }
        let lbl = self.follow(&lbl);
        let label = symbol_text(&lbl, '"')?;
        Some(Type::Record(Fields {
            fields: BTreeMap::from([(Name::from(label.as_str()), (**val).clone())]),
            tail: None,
            excluded: BTreeSet::new(),
        }))
    }

    /// [`Checker::follow`] but for opaque aliases, which stay nominal: what
    /// walks a whole type, as an alias may name itself.
    pub(super) fn heads(&self, t: &Type) -> Type {
        let mut t = t.clone();
        while let Type::Var(v) = &t
            && let Some(Solved::Type(next)) = self.solution(v)
        {
            t = next.clone();
        }
        if let Type::App(h, a) = &t {
            let head = self.resolve(h);
            if matches!(head, Type::Stuck(..)) {
                return Type::app(head, (**a).clone());
            }
            if let Type::EffOf(r, e) = head {
                return Type::Eff(r, e, a.clone());
            }
            // Instantiating a predicate parameter with a class constructor
            // makes its saturated application the nominal dictionary type.
            if let Some((path, args)) = spine(&head)
                && let Some(class) = self.decls.classes.get(path)
            {
                if args.len() + 1 == class.params.len() {
                    return Type::Dict(
                        path.clone(),
                        args.into_iter().chain([a.as_ref()]).cloned().collect(),
                    );
                }
                if head != **h && args.len() + 1 < class.params.len() {
                    return Type::App(Rc::new(head), a.clone());
                }
            }
        }
        t
    }

    /// `t` followed, under its qualifiers: what a rule that takes the
    /// value apart sees.
    pub(super) fn resolve(&self, t: &Type) -> Type {
        let mut t = self.follow(t);
        while let Type::Captured(inner, _) | Type::Bounded(inner, _) = &t {
            t = self.follow(inner);
        }
        t
    }

    /// `C` with every solved meta replaced: a type meta in an atom by
    /// what its type reaches (`regions.md` §2.1, the reach bound).
    pub(super) fn zonk_caps(&self, c: &Caps) -> Caps {
        let mut out = Caps {
            owner: c.owner,
            ..Caps::default()
        };
        for a in &c.atoms {
            match self.solution(a) {
                Some(Solved::Type(t)) => out = out.union(&self.reach(t)),
                Some(Solved::Row(r)) => out = out.union(&self.reach(&Type::Errors(r.clone()))),
                _ => {
                    out.atoms.insert(a.clone());
                }
            }
        }
        for v in &c.vars {
            match self.solution(v) {
                Some(Solved::Caps(more)) => out = out.union(&self.zonk_caps(more)),
                Some(Solved::Type(t)) => out = out.union(&self.reach(t)),
                _ => {
                    out.vars.insert(v.clone());
                }
            }
        }
        out
    }

    /// `t` with every solved meta replaced.
    pub(super) fn zonk(&self, t: &Type) -> Type {
        let z = |t: &Rc<Type>| Rc::new(self.zonk(t));
        match self.heads(t) {
            Type::Captured(t, c) => Type::Captured(z(&t), self.zonk_caps(&c)),
            Type::Bounded(t, c) => Type::Bounded(z(&t), self.zonk_caps(&c)),
            t @ (Type::Var(_) | Type::Con(_) | Type::Module(_) | Type::OpenedModule(..)) => t,
            Type::App(h, a) => Type::app(self.zonk(&h), self.zonk(&a)),
            Type::Fun(p, s, r) => Type::Fun(z(&p), self.zonk_stage(&s), z(&r)),
            Type::Eff(r, e, t) => Type::Eff(self.zonk_row(&r), self.zonk_row(&e), z(&t)),
            Type::EffOf(r, e) => Type::EffOf(self.zonk_row(&r), self.zonk_row(&e)),
            Type::Ref(t) => Type::Ref(z(&t)),
            Type::Layer(i, e, o) => {
                Type::Layer(self.zonk_row(&i), self.zonk_row(&e), self.zonk_row(&o))
            }
            Type::Record(f) => Type::Record(self.zonk_fields(&f)),
            Type::Tuple(ts) => Type::Tuple(ts.iter().map(|t| self.zonk(t)).collect()),
            Type::Errors(r) => Type::Errors(self.zonk_row(&r)),
            Type::Caps(c) => Type::Caps(self.zonk_caps(&c)),
            Type::Impl(ri, r) => Type::Impl(self.zonk_row(&ri), self.zonk_row(&r)),
            Type::Tag(r) => Type::Tag(self.zonk_row(&r)),
            Type::Dict(c, ts) => Type::Dict(c, ts.iter().map(|t| self.zonk(t)).collect()),
            Type::Stuck(f, ts) => Type::Stuck(
                f.map_env(|t| self.zonk(t)),
                ts.iter().map(|t| self.zonk(t)).collect(),
            ),
            Type::Env(r) => Type::Env(self.zonk_row(&r)),
            Type::Forall(s) => Type::Forall(Rc::new(Scheme {
                premises: s.map_premises(|t| self.zonk(t)),
                vars: s.vars.clone(),
                body: self.zonk(&s.body),
                outlives: s.outlives.clone(),
            })),
            Type::Exists(k, sig, b) => Type::Exists(k, sig, z(&b)),
            Type::OpenedExists(sig, w, b) => Type::OpenedExists(sig, w, z(&b)),
        }
    }

    pub(super) fn zonk_stage(&self, s: &Stage) -> Stage {
        match s {
            Stage::Pure => Stage::Pure,
            Stage::Runtime(r, e) => {
                let (zr, ze) = (self.zonk_row(r), self.zonk_row(e));
                if zr.is_none() && ze.is_none() && self.is_widened_pure_stage(r, e) {
                    Stage::Pure
                } else {
                    Stage::Runtime(zr, ze)
                }
            }
        }
    }

    fn is_widened_pure_stage(&self, r: &Row, e: &Row) -> bool {
        if !r.elems.is_empty() || !e.elems.is_empty() || r.vars.len() != 1 || e.vars.len() != 1 {
            return false;
        }
        let Some(Var::Meta(r_id)) = r.vars.iter().next() else {
            return false;
        };
        let Some(Var::Meta(e_id)) = e.vars.iter().next() else {
            return false;
        };
        self.widened_pure_stages.contains(&(*r_id, *e_id))
    }

    /// Zonk a stage and collapse an empty runtime stage (`->{}`) to `Pure`.
    /// Used at external checker boundaries (`check_top`, `infer_top`, `runtime`).
    pub(super) fn zonk_stage_collapsed(&self, s: &Stage) -> Stage {
        match self.zonk_stage(s) {
            Stage::Runtime(r, e) if r.is_none() && e.is_none() => Stage::Pure,
            other => other,
        }
    }

    pub(super) fn zonk_row(&self, r: &Row) -> Row {
        let mut out = Row {
            elems: r
                .elems
                .iter()
                .map(|(n, args)| {
                    let args = args.iter().map(|a| self.zonk(a));
                    // storage only its owner may use is no lifetime: a row
                    // that grew it since keeps no `Live` of it
                    let args = if *n == live_service() {
                        args.map(|a| match a {
                            Type::Captured(..) => live_arg(arg_caps(&a)),
                            a => a,
                        })
                        .collect()
                    } else {
                        args.collect()
                    };
                    (n.clone(), args)
                })
                .collect(),
            ..Row::default()
        };
        for v in &r.vars {
            let gone = r.less_of(v).cloned().collect();
            match self.solution(v) {
                Some(Solved::Row(inner)) => out.add_less(&self.zonk_row(inner), &gone),
                _ => out.add_var(v, &gone),
            }
        }
        drop_empty_live(&mut out);
        out
    }

    pub(super) fn zonk_fields(&self, f: &Fields) -> Fields {
        let mut fields: BTreeMap<Name, Type> = f
            .fields
            .iter()
            .map(|(l, t)| (l.clone(), self.zonk(t)))
            .collect();
        let mut tail = f.tail.clone();
        let mut excluded = f.excluded.clone();
        while let Some(v) = &tail
            && let Some(Solved::Fields(more)) = self.solution(v)
        {
            for (l, t) in &more.fields {
                if !excluded.contains(l) {
                    fields.entry(l.clone()).or_insert_with(|| self.zonk(t));
                }
            }
            excluded.extend(more.excluded.iter().cloned());
            tail = more.tail.clone();
        }
        if tail.is_none() {
            excluded.clear();
        }
        Fields {
            fields,
            tail,
            excluded,
        }
    }

    /// An opaque alias of the module being checked, applied to all its
    /// parameters: its name and arguments.
    pub(super) fn alias<'t>(&self, t: &'t Type) -> Option<(&'t Path, Vec<&'t Type>)> {
        if self.decls.opaque.is_empty() {
            return None;
        }
        let mut args = Vec::new();
        let mut head = t;
        while let Type::App(h, a) = head {
            args.push(&**a);
            head = h;
        }
        let Type::Con(p) = head else {
            return None;
        };
        let (vars, _) = self
            .decls
            .opaque
            .get(p)
            .filter(|_| p.module == self.module)?;
        if vars.len() != args.len() {
            return None;
        }
        args.reverse();
        Some((p, args))
    }

    /// An opaque alias of the module being checked, applied to all its
    /// parameters: its representation, each argument at its kind.
    fn unfold(&self, t: &Type) -> Option<Type> {
        let (p, args) = self.alias(t)?;
        let (vars, body) = &self.decls.opaque[p];
        let map = vars
            .iter()
            .cloned()
            .zip(args.into_iter().map(arg))
            .collect();
        Some(substitute(body, &map))
    }
}
