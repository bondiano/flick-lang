//! Subtyping `τ ≤ τ'` (`docs/formal/core.md` §2.2, `docs/formal/regions.md` §2.2).

use std::rc::Rc;
use std::slice;

use super::generalize::{Inst, names as inst_names, rigid_inst, substitute_all, substitute_caps};
use super::regions::{add_live, live_stage};
use super::{Check, Checker};
use crate::syntax::Path;
use crate::types::{Caps, Kind, Scheme, Stage, Type, Var};
use crate::variance::Sign;

impl Checker<'_> {
    /// `τ ≤ τ'`: ≤-Fun and ≤-Eff, else ≤-Refl; with (≤-Cap) of
    /// `regions.md` §2.2 on the whole value, qualified or bare.
    pub(super) fn subsume(&mut self, actual: &Type, expected: &Type) -> Check<()> {
        // an opaque alias on both sides met again inside its own unfolding
        // is equal by its arguments, as `unify` reads it: unfolding one that
        // names itself would not end
        let (x, y) = (self.heads(actual), self.heads(expected));
        let alias = match (self.alias(&x), self.alias(&y)) {
            (Some((p, _)), Some((q, _))) if p == q => Some(p.clone()),
            _ => None,
        };
        let Some(p) = alias else {
            return self.subsume_unfolded(actual, expected);
        };
        if self.unfolding.contains(&p) {
            return self.unify(&x, &y);
        }
        self.unfolding.push(p);
        let checked = self.subsume_unfolded(actual, expected);
        self.unfolding.pop();
        checked
    }

    fn subsume_unfolded(&mut self, actual: &Type, expected: &Type) -> Check<()> {
        let (a, b) = (self.follow(actual), self.follow(expected));
        // An unknown side takes the complete type, including its qualifier.
        // Erasing it here loses captures through an inferred eta parameter.
        let unknown_actual = matches!(&a, Type::Var(v @ Var::Meta(_)) if !self.mentions(v, &b));
        if unknown_actual {
            return self.unify(&a, &b);
        }
        if matches!(b, Type::Var(Var::Meta(_))) {
            let widened = self.widen_for_meta(&a);
            return self.unify(&widened, &b);
        }
        // a position not known yet under a bound, as a constructor's field
        // is, takes a lease with its bound: it may store the value, and a
        // lease holds its region whatever its type turns out to be
        if let Type::Bounded(inner, _) = &b
            && matches!(self.follow(inner), Type::Var(Var::Meta(_)))
            && self.lent(&a)
        {
            self.unify(&a, inner)?;
        }
        self.subsume_bare(actual, expected)?;
        // the hidden row of data with hidden storage only widens: a region
        // its other arguments show does not stand in for it, the variables
        // they show do (`regions.md` §2.2)
        let rows = self.elides_row(&self.resolve(&a));
        // data with hidden storage: its hidden row only widens. Under E1/B',
        // bare data (no qualifier) and a non-empty concrete qualifier (e.g.
        // elided `Stream^{captures$0}`) admit `owner`; an explicit `^{}`
        // refuses it, and an open meta `?c` stays open so `Sealed^{s, o}`
        // grows `?c` to `{s, o}` for the core's `LeLive`. A value bound is on
        // regions and variables only, so it admits `owner` too
        // (`regions.md` §2.3).
        let unit = || Type::con("Prelude", "Unit");
        let row = |c: Vec<Caps>, for_expected: bool| {
            let bare = c.is_empty();
            let all = c.into_iter().fold(Caps::default(), |o, c| o.union(&c));
            // `qualifiers` already zonks each layer, so any meta left is open
            let has_open_meta = all.vars.iter().any(|v| matches!(v, Var::Meta(_)));
            let admits_owner = for_expected && (bare || (!all.is_empty() && !has_open_meta));
            let caps = Caps {
                owner: admits_owner || all.owner,
                ..all
            };
            Type::Captured(Rc::new(Type::fun(unit(), Stage::Pure, unit())), caps)
        };
        for b in self.layers(&b) {
            if rows {
                let (held, mut within) = (
                    row(self.qualifiers(&a), false),
                    row(self.qualifiers(&b), true),
                );
                if let (Type::Bounded(..), Type::Captured(_, caps)) = (&b, &mut within) {
                    caps.owner = true;
                }
                // the storage `b` holds by itself is the hidden row's to name
                let (mut shown, bounds) = self.reach_instance(&b);
                for (_, c) in bounds {
                    shown = shown.union(&c);
                }
                shown.atoms.retain(|v| !self.is_region(v));
                shown.vars.clear();
                self.hold(&[held], &[within], &shown, "≤-Cap");
            } else {
                self.hold(slice::from_ref(&a), &[b], &Caps::default(), "≤-Cap");
            }
        }
        Ok(())
    }

    fn subsume_once(&mut self, actual: &Type, expected: &Type) -> Option<Check<()>> {
        let once = Type::con("Prelude", "Once");
        match (self.resolve(actual), self.resolve(expected)) {
            (Type::App(h1, f1), Type::App(h2, f2)) if *h1 == once && *h2 == once => {
                let a = self.rewrap_qualifiers(actual, (*f1).clone());
                let b = self.rewrap_qualifiers(expected, (*f2).clone());
                Some(self.subsume(&a, &b))
            }
            (other, Type::App(h, inner))
                if *h == once && matches!(other, Type::Fun(..) | Type::Eff(..)) =>
            {
                let b = self.rewrap_qualifiers(expected, (*inner).clone());
                Some(self.subsume(actual, &b))
            }
            _ => None,
        }
    }

    #[allow(clippy::too_many_lines)]
    fn subsume_bare(&mut self, actual: &Type, expected: &Type) -> Check<()> {
        // under `regions/live.rs` a qualifier on a function or a task is
        // the `Live` its use needs
        // each hidden qualifier of the expected type bounds the `Live` of its
        // use; a value bound allows no use
        let (qa, mut qes) = (self.qualifier(actual), self.hidden_qualifiers(expected));
        if qes.is_empty() {
            qes.push(Caps::default());
        }
        if let Some(res) = self.subsume_once(actual, expected) {
            return res;
        }
        match (self.resolve(actual), self.resolve(expected)) {
            (Type::Fun(p, s, r), Type::Fun(p2, s2, r2)) => {
                self.subsume(&p2, &p)?;
                let s_live = self.call_stage(&s, qa.clone());
                for qe in &qes {
                    self.stage_within(&s_live, &live_stage(&s2, qe))?;
                }
                let r = if s == Stage::Pure && self.is_callable(&r) {
                    self.rewrap_bounds(actual, (*r).clone())
                } else {
                    (*r).clone()
                };
                self.subsume(&r, &r2)
            }
            (Type::Eff(r, e, t), Type::Eff(r2, e2, t2)) => {
                let r = add_live(&r, &qa);
                for qe in &qes {
                    self.within(&r, &add_live(&r2, qe))?;
                }
                self.within(&e, &e2)?;
                self.subsume(&t, &t2)
            }
            (Type::Forall(s), other) if !matches!(other, Type::Forall(_)) => {
                let inst = self.instantiate(&s);
                let t = self.rewrap_qualifiers(actual, inst);
                self.subsume(&t, expected)
            }
            (Type::Forall(s), Type::Forall(t)) => {
                if s.vars.len() != t.vars.len()
                    || !s
                        .vars
                        .iter()
                        .zip(&t.vars)
                        .all(|((_, k1), (_, k2))| k1 == k2)
                {
                    return self.mismatch(actual, expected);
                }
                self.subsume_forall(actual, &s, expected, &t)
            }
            // a record and a tuple are immutable: field by field (≤-Rec)
            (Type::Tuple(xs), Type::Tuple(ys)) if xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys.iter()) {
                    self.subsume(x, y)?;
                }
                Ok(())
            }
            (Type::Record(f), Type::Record(g))
                if f.tail.is_none() && g.tail.is_none() && f.fields.keys().eq(g.fields.keys()) =>
            {
                for (x, y) in f.fields.values().zip(g.fields.values()) {
                    self.subsume(x, y)?;
                }
                Ok(())
            }
            (a @ Type::App(..), b @ Type::App(..)) => self.subsume_data(&a, &b),
            (Type::Dict(c, xs), Type::Dict(d, ys)) if c == d && xs.len() == ys.len() => {
                self.subsume_dict(&c, &xs, &ys)
            }
            (Type::Module(s1), Type::Module(s2)) if s1 == s2 => Ok(()),
            (Type::OpenedModule(s1, _), Type::Module(s2)) if s1 == s2 => Ok(()),
            (a @ Type::Record(_), Type::Module(sig)) => self.subsume_record_to_module(&a, &sig),
            (Type::Exists(k1, s1, b1), Type::Exists(k2, s2, b2)) => {
                self.subsume_exists((&k1, &s1, &b1), (&k2, &s2, &b2))
            }
            (Type::OpenedExists(s1, w, b1), Type::Exists(k2, s2, b2)) => {
                self.subsume_opened_exists(&s1, w, &b1, &k2, &s2, &b2)
            }
            (Type::Record(f), Type::Exists(k, sig, body)) if f.tail.is_none() => {
                self.subsume_record_to_exists(&f, &k, &sig, &body)
            }
            (Type::Impl(ri1, r1), Type::Impl(ri2, r2)) => {
                self.within(&ri1, &ri2)?;
                self.unify_rows(&r1, &r2)
            }
            (a @ Type::Record(_), Type::Impl(ri, r)) => {
                let ops = Type::Record(self.implementation_in(&ri, &r)?);
                self.subsume(&a, &ops)
            }
            // a function or a task that a bounded variable takes may need the
            // innermost bound, the capacity of a cell `Ref.make` makes: its
            // type records it, as the bound allows its use nothing more; and
            // closed service/error rows widen so a later value needing a
            // service or error fits in either order
            (Type::Fun(p, s, r), b @ Type::Var(Var::Meta(_))) => {
                let s = self
                    .innermost_bound(expected)
                    .map_or(s.clone(), |c| live_stage(&s, &c));
                let fun = self.rewrap_qualifiers(actual, Type::Fun(p, s, r));
                let widened = self.widen_for_meta(&fun);
                self.unify(&widened, &b)
            }
            (Type::Eff(r, e, t), b @ Type::Var(Var::Meta(_))) => {
                let r = self
                    .innermost_bound(expected)
                    .map_or(r.clone(), |c| add_live(&r, &c));
                let eff = self.rewrap_qualifiers(actual, Type::Eff(r, e, t));
                let widened = self.widen_for_meta(&eff);
                self.unify(&widened, &b)
            }
            (a, b @ Type::Var(Var::Meta(_))) if !matches!(&a, Type::Var(Var::Meta(_))) => {
                let widened = self.widen_for_meta(&a);
                self.unify(&widened, &b)
            }
            (a, b) => self.unify(&a, &b),
        }
    }

    fn subsume_forall(
        &mut self,
        actual: &Type,
        s: &Scheme,
        expected: &Type,
        t: &Scheme,
    ) -> Check<()> {
        let names: Vec<Inst> = s
            .vars
            .iter()
            .map(|(_, k)| {
                self.rigid += 1;
                let name = format!("#{}", self.rigid);
                if *k == Kind::Region {
                    self.regions.kinds.insert(Var::Named(name.clone().into()));
                }
                rigid_inst(&name, k)
            })
            .collect();
        let facts = self.regions.facts.len();
        let map_t = inst_names(&t.vars, &names);
        for (c, r) in &t.outlives {
            self.regions
                .facts
                .push((substitute_caps(c, &map_t), super::substitute(r, &map_t)));
        }
        let givens = self.givens();
        self.premise_givens
            .extend(t.map_premises(|x| super::substitute(x, &map_t)));
        let map_s = inst_names(&s.vars, &names);
        for relation in s.map_premises(|x| super::substitute(x, &map_s)) {
            self.need_premise(relation);
        }
        for (c, r) in &s.outlives {
            self.need_outlives(substitute_caps(c, &map_s), super::substitute(r, &map_s));
        }
        let x = self.rewrap_qualifiers(actual, substitute_all(&s.body, &s.vars, &names));
        let y = self.rewrap_qualifiers(expected, substitute_all(&t.body, &t.vars, &names));
        self.give_provided(&y);
        let result = self.subsume(&x, &y);
        self.forget_givens(givens);
        self.regions.facts.truncate(facts);
        result
    }

    /// `T ū ≤ T ū'` by the sign of each parameter (≤-Data, `regions.md`
    /// §2.2.1): a `−` argument narrows and keeps what it reaches.
    fn subsume_data(&mut self, a: &Type, b: &Type) -> Check<()> {
        let (Some((p, xs)), Some((q, ys))) = (self.data_args(a), self.data_args(b)) else {
            return self.unify(a, b);
        };
        let signs = (self.decls.signs.get(&p))
            .filter(|s| p == q && s.len() == xs.len() && xs.len() == ys.len())
            .cloned();
        let Some(signs) = signs else {
            return self.unify(a, b);
        };
        for ((x, y), s) in xs.iter().zip(&ys).zip(signs) {
            // an argument inference has yet to solve takes the other as it
            // is, its bound too, as `≡` of the whole type did
            let open = |t: &Type| matches!(self.resolve(t), Type::Var(Var::Meta(_)));
            match s {
                Sign::Pos if !open(x) && open(y) => {
                    let widened = self.widen_for_meta(x);
                    self.unify(&widened, y)?;
                }
                _ if open(x) || open(y) => self.unify(x, y)?,
                Sign::Pos => self.subsume(x, y)?,
                Sign::Neg => {
                    self.subsume(y, x)?;
                    self.hold(
                        slice::from_ref(x),
                        slice::from_ref(y),
                        &Caps::default(),
                        "≤-Data",
                    );
                }
                Sign::Inv | Sign::Bi => self.unify(x, y)?,
            }
        }
        Ok(())
    }

    /// `D_C ū ≤ D_C ū'` by the sign of each class parameter (`regions.md`
    /// §2.2.1, Lean `LeLive.dict`): `+` widens covariantly, `−` narrows
    /// contravariantly while keeping reach, and `inv`/`bi` require `≡`.
    fn subsume_dict(&mut self, c: &Path, xs: &[Type], ys: &[Type]) -> Check<()> {
        let signs = self
            .decls
            .class_signs
            .get(c)
            .filter(|s| s.len() == xs.len() && xs.len() == ys.len())
            .cloned();
        let Some(signs) = signs else {
            for (x, y) in xs.iter().zip(ys) {
                self.unify(x, y)?;
            }
            return Ok(());
        };
        for ((x, y), s) in xs.iter().zip(ys).zip(signs) {
            let open = |t: &Type| matches!(self.resolve(t), Type::Var(Var::Meta(_)));
            match s {
                Sign::Pos if !open(x) && open(y) => {
                    let widened = self.widen_for_meta(x);
                    self.unify(&widened, y)?;
                }
                _ if open(x) || open(y) => self.unify(x, y)?,
                Sign::Pos => self.subsume(x, y)?,
                Sign::Neg => {
                    self.subsume(y, x)?;
                    self.hold(
                        slice::from_ref(x),
                        slice::from_ref(y),
                        &Caps::default(),
                        "≤-Dict",
                    );
                }
                Sign::Inv | Sign::Bi => self.unify(x, y)?,
            }
        }
        Ok(())
    }
}
