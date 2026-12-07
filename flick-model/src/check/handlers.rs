//! (Match), (Task), (Await), (Try) and (Provide) of
//! `docs/formal/core.md` §2.3, and the compiler-owned dictionaries of
//! records and tuples (§1.6).

use std::iter;
use std::mem;
use std::rc::Rc;

use flick_ir::StorageFieldMode;

use super::expr::{mono, prelude};
use super::regions::add_live;
use super::{Check, Checker, error};
use crate::subst::matches;
use crate::syntax::{Arm, Con, Name, Pat, Term};
use crate::type_let::symbol_text;
use crate::types::{Caps, Row, Stage, Type};

impl Checker<'_> {
    /// (Match): every arm at one type; the arms without `when` cover `τ`.
    pub(super) fn match_(
        &mut self,
        e: &Term,
        arms: &[Arm],
        expected: Option<&Type>,
    ) -> Check<Type> {
        let t = self.infer(e)?;
        let t = self.errors_of_arms(e, &t, arms)?;
        let result = match expected {
            Some(r) => r.clone(),
            None => self.fresh(),
        };
        // in a configuration, (Match) may put the arms at the type of any
        // one of them: a λ a signature checked before the step took its
        // arrow from it, and inferred takes its least one
        let firsts = if self.config && expected.is_none() {
            arms.len()
        } else {
            1
        };
        let mut checked = Ok(());
        let outer = self.error_rows.replace(Vec::new());
        for first in 0..firsts {
            let saved = (first + 1 < firsts).then(|| self.clone());
            let order = iter::once(first).chain((0..arms.len()).filter(|&i| i != first));
            checked = order
                .filter_map(|i| arms.get(i))
                .try_for_each(|arm| self.arm(arm, &t, &result));
            match saved {
                Some(saved) if checked.is_err() => *self = saved,
                _ => break,
            }
        }
        let rows = mem::replace(&mut self.error_rows, outer).unwrap_or_default();
        checked?;
        let unguarded: Vec<&Pat> = arms
            .iter()
            .filter(|a| a.guard.is_none())
            .map(|a| &a.pat)
            .collect();
        self.close_error_rows(rows, &t, &unguarded)?;
        // (Match-Val): in a configuration, the rest of a `match` after a
        // guard that failed covers the value it holds, not its type
        let covers_value =
            self.config && e.is_value() && unguarded.iter().any(|p| matches(p, e, &mut Vec::new()));
        if !covers_value && !self.exhaustive(&t, &unguarded)? {
            return error(
                "Match",
                format!(
                    "the patterns do not cover every value of `{}` (Exh)",
                    self.zonk(&t)
                ),
            );
        }
        Ok(result)
    }

    /// `⊢ p : θ ⇒ Δ`, `Γ, Δ ⊢ g : Bool`, `Γ, Δ ⊢ e : τ'`.
    fn arm(&mut self, arm: &Arm, scrutinee: &Type, result: &Type) -> Check<()> {
        // what the arm learns of the rigid variables holds in it only
        let learned = self.equalities.len();
        let rows = self.row_equalities.len();
        let caps = self.cap_equalities.len();
        let outlives = self.regions.facts.len();
        let outer = mem::replace(&mut self.stage, Stage::Pure);
        let mut checked = self.arm_under(arm, scrutinee, result);
        let mut inner = mem::replace(&mut self.stage, outer);
        let learned_facts = self.equalities.len() != learned
            || self.row_equalities.len() != rows
            || self.cap_equalities.len() != caps;
        if checked.is_ok()
            && learned_facts
            && inner != Stage::Pure
            && let Some(bound) = self.stage_bound.clone()
        {
            checked = self.stage_within(&inner, &bound);
            inner = bound;
        }
        self.equalities.truncate(learned);
        self.row_equalities.truncate(rows);
        self.cap_equalities.truncate(caps);
        self.regions.facts.truncate(outlives);
        checked?;
        self.perform(&inner)
    }

    fn arm_under(&mut self, arm: &Arm, scrutinee: &Type, result: &Type) -> Check<()> {
        let bound = self.pattern(&arm.pat, scrutinee)?;
        // only the pattern of a `match` arm tells the rows it meets
        let rows = self.error_rows.take();
        let checked = self.arm_body(arm, bound, result);
        self.error_rows = rows;
        checked
    }

    fn arm_body(&mut self, arm: &Arm, bound: Vec<(Name, Type)>, result: &Type) -> Check<()> {
        let depth = self.locals.len();
        self.locals
            .extend(bound.into_iter().map(|(x, t)| (x, mono(t))));
        let checked = match &arm.guard {
            Some(g) => self
                .check(g, &Type::con("Prelude", "Bool"))
                .and_then(|()| self.check(&arm.body, result)),
            None => self.check(&arm.body, result),
        };
        self.locals.truncate(depth);
        checked
    }

    /// `e` on a stage of its own: what (Task), (Try) and (Provide) check
    /// their bodies on. Returns the type and that stage.
    pub(super) fn own_stage(&mut self, e: &Term, expected: Option<&Type>) -> Check<(Type, Stage)> {
        let outer = mem::replace(&mut self.stage, Stage::Pure);
        let t = match expected {
            Some(t) => self.check(e, t).map(|()| t.clone()),
            None => self.infer(e),
        };
        let inner = mem::replace(&mut self.stage, outer);
        Ok((t?, inner))
    }

    /// (Task): `task e : (Eff r ε τ)^C ! P` with `φ ⊑ R⟨r; ε⟩`, and what
    /// `e` uses of `Γ` within `⌈(Eff r ε τ)^C⌉` (`regions.md` §2.3).
    pub(super) fn task(&mut self, body: &Term, expected: Option<&Type>) -> Check<Type> {
        let wanted = expected.map(|t| self.resolve(t));
        let result = match &wanted {
            Some(Type::Eff(_, _, a)) => Some((**a).clone()),
            _ => None,
        };
        let declared = match &wanted {
            Some(Type::Eff(r, e, _)) => Some(Stage::Runtime(r.clone(), e.clone())),
            _ => None,
        };
        let (t, inner) =
            self.declaring(declared.as_ref(), |c| c.own_stage(body, result.as_ref()))?;
        let (r, e) = match &wanted {
            Some(Type::Eff(r, e, _)) => (r.clone(), e.clone()),
            _ => (self.fresh_row(), self.fresh_row()),
        };
        let wanted_stage = Stage::Runtime(r.clone(), e.clone());
        self.close_within(
            &Type::Eff(r, e, Rc::new(t)),
            &inner,
            &wanted_stage,
            expected,
        )
    }

    /// (Await): `φ ⊔ R⟨r; ε⟩`, one layer of `Eff` off.
    pub(super) fn await_(&mut self, e: &Term) -> Check<Type> {
        let mut t = self.infer(e)?;
        loop {
            match self.resolve(&t) {
                Type::Forall(s) => {
                    let inst = self.instantiate(&s);
                    t = self.rewrap_qualifiers(&t, inst);
                }
                Type::App(h, inner) if *h == prelude("Once") => {
                    t = self.rewrap_qualifiers(&t, (*inner).clone());
                }
                _ => break,
            }
        }
        let held = self.qualifier(&t);
        let (r, x, a) = match self.resolve(&t) {
            Type::Eff(r, x, a) => (r, x, (*a).clone()),
            other => {
                let (r, x, a) = (self.fresh_row(), self.fresh_row(), self.fresh());
                self.unify(&other, &Type::Eff(r.clone(), x.clone(), Rc::new(a.clone())))?;
                (r, x, a)
            }
        };
        let r = add_live(&r, &held);
        self.perform(&Stage::Runtime(r, x))?;
        Ok(a)
    }

    /// (Try) and (Try-Pure): the body raises `ε_b`; an arm `E p̄` takes
    /// `E ῡ`, an arm `x` or `_` takes `Errors ε_b`; what no arm without
    /// `when` covers (`H`) stays in the row. The arms run outside the `try`.
    pub(super) fn try_(
        &mut self,
        body: &Term,
        arms: &[Arm],
        expected: Option<&Type>,
    ) -> Check<Type> {
        let caught = self.caught_bound(arms)?;
        let bound = self.inner_stage_bound(&Row::none(), &caught)?;
        let outer_bound = mem::replace(&mut self.stage_bound, bound);
        let checked = self.own_stage(body, expected);
        self.stage_bound = outer_bound;
        let (t, inner) = checked?;
        let (services, raised) = match &inner {
            Stage::Pure => (Row::none(), Row::none()),
            Stage::Runtime(r, e) => (r.clone(), e.clone()),
        };
        let (rest, caught) = self.error_arms(arms, &raised, &t)?;
        self.note(body, |n| {
            n.own = Some((inner.clone(), rest.clone()));
            n.caught = caught;
        });
        if inner == Stage::Pure {
            return Ok(t);
        }
        self.perform(&Stage::Runtime(services, rest))?;
        Ok(t)
    }

    /// The arms of a `try`, or of a handler for its body's errors, at the
    /// result `t`: what of `raised` no arm without `when` covers, and the
    /// rows the arms `x` and `_` take the errors at.
    pub(super) fn error_arms(
        &mut self,
        arms: &[Arm],
        raised: &Row,
        t: &Type,
    ) -> Check<(Row, Vec<Row>)> {
        let mut handled = Row::none();
        let mut all = false;
        let mut caught = Vec::new();
        for arm in arms {
            let theta = match strip(&arm.pat) {
                Pat::Var(_) | Pat::Wild => {
                    all |= arm.guard.is_none();
                    let row = self.caught_row();
                    caught.push(row.clone());
                    Type::Errors(row)
                }
                Pat::Con(c, _) if self.decls.errors.contains(&c.ty) => {
                    let ctor = self.constructor(&c.ty.module, &c.name)?;
                    let e = result_of(ctor);
                    if arm.guard.is_none()
                        && self.exhaustive(&e, &[&arm.pat])?
                        && let Some((name, args)) = self.error_of(&e)
                    {
                        handled.elems.insert(name, args);
                    }
                    e
                }
                _ => return error("Try", "a handler pattern is not an error (`FLICK-E007`)"),
            };
            self.arm(arm, &theta, t)?;
        }
        for row in &caught {
            self.within(raised, row)?;
        }
        let rest = if all {
            Row::none()
        } else {
            self.minus(raised, &handled)?
        };
        Ok((rest, caught))
    }

    /// (Provide): the layer is built around the body, whose services it
    /// does not give pass outwards; `R⟨rᵢ; εₗ⟩` is always a step.
    pub(super) fn provide(
        &mut self,
        layer: &Term,
        body: &Term,
        expected: Option<&Type>,
    ) -> Check<Type> {
        let l = self.infer(layer)?;
        let (inputs, errors, outputs) = match self.resolve(&l) {
            Type::Layer(i, e, o) => (i, e, o),
            // (Provide-Env): the layer is built, its steps are in `φₗ`
            Type::Env(o) => (Row::none(), Row::none(), o),
            other => {
                let (i, e, o) = (self.fresh_row(), self.fresh_row(), self.fresh_row());
                self.unify(&other, &Type::Layer(i.clone(), e.clone(), o.clone()))?;
                (i, e, o)
            }
        };
        let bound = self.inner_stage_bound(&outputs, &Row::none())?;
        let outer_bound = mem::replace(&mut self.stage_bound, bound);
        let p = self.enter_provide();
        let checked = self.own_stage(body, expected);
        self.leave_provide();
        self.stage_bound = outer_bound;
        let (t, inner) = checked?;
        self.grow_pending()?;
        let own = inner.clone();
        let (mut needed, raised) = match inner {
            Stage::Pure => (Row::none(), Row::none()),
            Stage::Runtime(r, e) => (self.zonk_row(&r), e),
        };
        self.settle_provide(&mut needed, &self.zonk_row(&outputs), Some(&p))?;
        let rest = self.minus(&needed, &outputs)?;
        self.note(body, |n| n.own = Some((own, rest.clone())));
        // a layer of a service a region indexes is provided where it is live
        let live = (self.zonk_row(&outputs).elems.values()).fold(Caps::default(), |out, args| {
            out.union(&self.indexed_live(args))
        });
        let services = self.sum(&inputs, &rest)?;
        let services = add_live(&services, &live);
        let errors = self.sum(&errors, &raised)?;
        self.perform(&Stage::Runtime(services, errors))?;
        Ok(t)
    }

    /// A local handler's body may use what that handler discharges, in
    /// addition to the surrounding signature. This is bidirectional checking
    /// of that body, not a selected solution for a GADT's residual row.
    pub(super) fn inner_stage_bound(
        &mut self,
        services: &Row,
        errors: &Row,
    ) -> Check<Option<Stage>> {
        match self.stage_bound.clone() {
            Some(Stage::Runtime(r, e)) => Ok(Some(Stage::Runtime(
                self.sum(&r, services)?,
                self.sum(&e, errors)?,
            ))),
            bound => Ok(bound),
        }
    }

    fn caught_bound(&mut self, arms: &[Arm]) -> Check<Row> {
        fn constructors<'a>(pat: &'a Pat, found: &mut Vec<&'a Con>) -> bool {
            match pat {
                Pat::Con(c, _) => {
                    found.push(c);
                    true
                }
                Pat::Or(ps) => ps.iter().all(|p| constructors(p, found)),
                _ => false,
            }
        }
        let mut row = Row::none();
        for arm in arms {
            let mut names = Vec::new();
            if !constructors(&arm.pat, &mut names) {
                return Ok(self.fresh_row());
            }
            for c in names {
                let ctor = self.constructor(&c.ty.module, &c.name)?;
                let Some((name, args)) = self.error_of(&result_of(ctor)) else {
                    return Ok(self.fresh_row());
                };
                let one = Row {
                    elems: [(name, args)].into(),
                    ..Row::default()
                };
                row = self.sum(&row, &one)?;
            }
        }
        Ok(row)
    }

    /// The compiler-owned instance of `class` for the record or tuple `t`
    /// is in `C.Dict t`: each field's dictionary is at that field's type.
    pub(super) fn structural_fields(
        &mut self,
        class: &Name,
        fields: &[Term],
        t: &Type,
    ) -> Check<()> {
        let Type::Dict(c, args) = self.zonk(t) else {
            return error("Structural", "not a dictionary");
        };
        // a qualifier bounds what the value holds, not its shape
        let at: Vec<Type> = match args.first().map(|a| self.zonk(&self.resolve(a))) {
            Some(Type::Record(f)) if f.tail.is_none() => f.fields.values().cloned().collect(),
            Some(Type::Tuple(ts)) => ts.to_vec(),
            other => {
                return error(
                    "Structural",
                    format!(
                        "`{class}` of {} is no record or tuple",
                        other.map_or("?".into(), |t| t.to_string())
                    ),
                );
            }
        };
        if at.len() != fields.len() {
            return error("Structural", "one dictionary per field");
        }
        for (d, field) in fields.iter().zip(at) {
            self.check(d, &Type::Dict(c.clone(), Rc::from([field])))?;
        }
        Ok(())
    }

    /// Verifies a compiler-solved `HasField`, `HasMutableField`, or
    /// `HasAtomicField` witness once its record type is known.
    pub(super) fn check_row_field(&mut self, mode: StorageFieldMode, dict: &Type) -> Check<()> {
        let Type::Dict(_, args) = self.zonk(dict) else {
            return error("RowField", "not a row-field dictionary");
        };
        let [label_ty, record_ty, field_ty] = &args[..] else {
            return error("RowField", "expected label, record, and field arguments");
        };
        let label_resolved = self.resolve(label_ty);
        let Some(label) = symbol_text(&label_resolved, '"') else {
            return error(
                "RowField",
                format!("expected a symbol label, got `{label_resolved}`"),
            );
        };
        let inner = match self.resolve(record_ty) {
            Type::App(h, inner) if *h == prelude("Owned") => (*inner).clone(),
            Type::App(h, inner) if matches!(self.resolve(&h), Type::App(g, _) if *g == prelude("Local")) => {
                (*inner).clone()
            }
            other => other,
        };
        let slot = self.field(&inner, &Name::from(label.as_str()))?;
        let resolved_slot = self.resolve(&slot);
        match (mode, resolved_slot) {
            (StorageFieldMode::Mutable, Type::App(h, value))
                if *h == Type::con("$storage", "Mutable") =>
            {
                self.unify(&value, field_ty)
            }
            (StorageFieldMode::Atomic, Type::App(h, value))
                if *h == Type::con("$storage", "Atomic") =>
            {
                self.unify(&value, field_ty)
            }
            (StorageFieldMode::Plain, other)
                if !matches!(
                    &other,
                    Type::App(h, _)
                        if **h == Type::con("$storage", "Mutable")
                            || **h == Type::con("$storage", "Atomic")
                ) =>
            {
                self.unify(&other, field_ty)
            }
            _ => error(
                "RowField",
                format!("field `{label}` does not satisfy `{mode:?}`"),
            ),
        }
    }
}

/// The pattern under the alternatives and names of an or-pattern.
fn strip(p: &Pat) -> &Pat {
    match p {
        Pat::Or(ps) => ps.first().map_or(p, strip),
        _ => p,
    }
}

/// `T ᾱ` of `τ₁ →P … →P T ᾱ`.
fn result_of(mut t: Type) -> Type {
    while let Type::Fun(_, _, r) = t {
        t = (*r).clone();
    }
    t
}
