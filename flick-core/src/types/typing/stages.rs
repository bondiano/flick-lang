//! The stages of a written function type, and how one stage lifts into
//! another where another is expected — both directly on function/`Eff` values
//! and structurally inside records, tuples, lists, sequences, and ADTs.

use super::super::Checker;
use super::super::env::Form;
use super::super::lang::Lang;
use super::super::regions::{AliasKey, Unfold, leave_alias};
use super::super::ty::{Stage, Type, fun_stage};
use super::{Constructor, Lift};
use crate::iface::{Entity, Namespace};
use crate::types::ConName;

/// Stage lifting inside a data container (record, tuple, list, sequence, or
/// non-recursive ADT), or a function/`Eff` whose parameter/result contains one.
/// Plain top-level function/`Eff` lifts stay in `Typing::lifts` as [`Lift`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DataLift {
    /// A plain function/`Eff` lift emitted directly as `ExprKind::Lift`.
    Direct(Lift),
    /// A function whose parameter or result needs a container-aware lift.
    Fun {
        param: Option<Box<DataLift>>,
        from: Stage,
        to: Stage,
        result: Option<Box<DataLift>>,
    },
    /// An `Eff` whose result needs a container-aware lift.
    Eff(Box<DataLift>),
    /// A closed record with at least one lifted field: every label in order
    /// paired with its field lift (if any).
    Record(Vec<(String, Option<DataLift>)>),
    /// A tuple with at least one lifted element.
    Tuple(Vec<Option<DataLift>>),
    /// A `List` whose elements need lifting.
    List(Box<DataLift>),
    /// A `Seq` whose elements need lifting.
    Seq(Box<DataLift>),
    /// A non-recursive ADT (`Option`, `Result`, user ADTs) whose constructors'
    /// fields need lifting.
    Adt { ctors: Vec<AdtCtorLift> },
}

/// One constructor case of [`DataLift::Adt`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdtCtorLift {
    pub ctor: Constructor,
    pub fields: Vec<Option<DataLift>>,
    #[cfg(not(target_arch = "wasm32"))]
    pub pat_fields: Vec<Type>,
    #[cfg(not(target_arch = "wasm32"))]
    pub out_fields: Vec<Type>,
    #[cfg(not(target_arch = "wasm32"))]
    pub pat_ir_fields: Vec<flick_ir::TypeRef>,
    #[cfg(not(target_arch = "wasm32"))]
    pub out_ir_fields: Vec<flick_ir::TypeRef>,
}

impl Checker<'_> {
    /// The runtime arrows, through aliases, quantifiers and capture qualifiers.
    pub fn arrow_stages(&self, ty: &Type) -> Vec<Stage> {
        let mut out = Vec::new();
        let mut ty = ty.clone();
        loop {
            match self.qualified_head(&ty) {
                Type::Forall { body, .. }
                | Type::Captured { ty: body, .. }
                | Type::Bounded { ty: body, .. } => ty = *body,
                Type::Fun {
                    effects,
                    stage,
                    result,
                    ..
                } => {
                    out.push(fun_stage(effects.as_deref(), stage));
                    ty = *result;
                }
                _ => break,
            }
        }
        out
    }

    /// How `actual` lifts into `expected`, if any stage needs it — directly on
    /// function/`Eff` values (`DataLift::Direct`) or structurally inside data.
    pub fn plan_lift(&self, actual: &Type, expected: &Type) -> Option<DataLift> {
        self.plan_lift_in(actual, expected, &mut Vec::new(), &mut Vec::new())
    }

    /// `path` holds the aliases both sides unfold: one met again inside its
    /// own unfolding lifts nothing, being the same type on both.
    fn plan_lift_in(
        &self,
        actual: &Type,
        expected: &Type,
        path: &mut Vec<AliasKey>,
        seen_adts: &mut Vec<(ConName, ConName)>,
    ) -> Option<DataLift> {
        let unfold = match (
            self.projected_alias_key(actual),
            self.projected_alias_key(expected),
        ) {
            (Some(a), Some(e)) if a == e => self.enter_alias(actual, path),
            _ => Unfold::Plain,
        };
        if matches!(unfold, Unfold::Again) {
            return None;
        }
        let lifted = self.plan_lift_unfolded(actual, expected, path, seen_adts);
        leave_alias(path, unfold);
        lifted
    }

    fn same_resolved_stages(&self, a: &Type, e: &Type) -> bool {
        match (a, e) {
            (
                Type::Fun {
                    param: p1,
                    effects: e1,
                    stage: s1,
                    result: r1,
                    ..
                },
                Type::Fun {
                    param: p2,
                    effects: e2,
                    stage: s2,
                    result: r2,
                    ..
                },
            ) => {
                self.resolved_fun_stage(e1.as_deref(), *s1)
                    == self.resolved_fun_stage(e2.as_deref(), *s2)
                    && self.same_resolved_stages(p1, p2)
                    && self.same_resolved_stages(r1, r2)
            }
            (Type::App { head: h1, arg: a1 }, Type::App { head: h2, arg: a2 }) => {
                self.same_resolved_stages(h1, h2) && self.same_resolved_stages(a1, a2)
            }
            (Type::Tuple(t1), Type::Tuple(t2)) if t1.len() == t2.len() => t1
                .iter()
                .zip(t2)
                .all(|(x, y)| self.same_resolved_stages(x, y)),
            (Type::Record(r1), Type::Record(r2)) | (Type::Row(r1), Type::Row(r2))
                if r1.entries.len() == r2.entries.len() =>
            {
                r1.entries
                    .iter()
                    .zip(&r2.entries)
                    .all(|((_, x), (_, y))| self.same_resolved_stages(x, y))
                    && match (&r1.tail, &r2.tail) {
                        (Some(t1), Some(t2)) => self.same_resolved_stages(t1, t2),
                        (None, None) => true,
                        _ => false,
                    }
            }
            (Type::Union(a1, b1), Type::Union(a2, b2)) => {
                self.same_resolved_stages(a1, a2) && self.same_resolved_stages(b1, b2)
            }
            (Type::Erased(b1), Type::Erased(b2))
            | (Type::Forall { body: b1, .. }, Type::Forall { body: b2, .. })
            | (Type::Captured { ty: b1, .. }, Type::Captured { ty: b2, .. })
            | (Type::Bounded { ty: b1, .. }, Type::Bounded { ty: b2, .. }) => {
                self.same_resolved_stages(b1, b2)
            }
            _ => true,
        }
    }

    #[allow(clippy::too_many_lines)]
    fn plan_lift_unfolded(
        &self,
        actual: &Type,
        expected: &Type,
        path: &mut Vec<AliasKey>,
        seen_adts: &mut Vec<(ConName, ConName)>,
    ) -> Option<DataLift> {
        let (a, e) = (self.whnf_captured(actual).0, self.whnf_captured(expected).0);
        if a == e && self.same_resolved_stages(&a, &e) {
            return None;
        }
        // `Once f` and `FuncRef f` wrap a callable with zero runtime wrapper.
        for wrapper in [Lang::Once, Lang::FuncRef] {
            match (wrapper_inner(&a, wrapper), wrapper_inner(&e, wrapper)) {
                (Some(a_inner), Some(e_inner)) => {
                    return self.plan_lift_in(&a_inner, &e_inner, path, seen_adts);
                }
                (Some(a_inner), None) => {
                    return self.plan_lift_in(&a_inner, &e, path, seen_adts);
                }
                (None, Some(e_inner)) => {
                    return self.plan_lift_in(&a, &e_inner, path, seen_adts);
                }
                (None, None) => {}
            }
        }
        match (&a, &e) {
            (
                Type::Forall {
                    vars: v1, body: b1, ..
                },
                Type::Forall {
                    vars: v2, body: b2, ..
                },
            ) if v1.len() == v2.len() => self.plan_lift_in(b1, b2, path, seen_adts),
            (
                Type::Fun {
                    param: p1,
                    effects: e1,
                    stage: s1,
                    result: r1,
                    ..
                },
                Type::Fun {
                    param: p2,
                    effects: e2,
                    stage: s2,
                    result: r2,
                    ..
                },
            ) => {
                let (from, to) = (
                    self.resolved_fun_stage(e1.as_deref(), *s1),
                    self.resolved_fun_stage(e2.as_deref(), *s2),
                );
                // a pure function is called as a Sync one is
                let lift = from != to && (from, to) != (Stage::Pure, Stage::Sync);
                let param = self.plan_lift_in(p2, p1, path, seen_adts);
                let result = self.plan_lift_in(r1, r2, path, seen_adts);
                if !lift && param.is_none() && result.is_none() {
                    return None;
                }
                match (param, result) {
                    (None, None) => Some(DataLift::Direct(Lift::Stage {
                        param: None,
                        from,
                        to,
                        result: None,
                    })),
                    (Some(DataLift::Direct(p)), None) => Some(DataLift::Direct(Lift::Stage {
                        param: Some(Box::new(p)),
                        from,
                        to,
                        result: None,
                    })),
                    (None, Some(DataLift::Direct(r))) => Some(DataLift::Direct(Lift::Stage {
                        param: None,
                        from,
                        to,
                        result: Some(Box::new(r)),
                    })),
                    (Some(DataLift::Direct(p)), Some(DataLift::Direct(r))) => {
                        Some(DataLift::Direct(Lift::Stage {
                            param: Some(Box::new(p)),
                            from,
                            to,
                            result: Some(Box::new(r)),
                        }))
                    }
                    (param, result) => Some(DataLift::Fun {
                        param: param.map(Box::new),
                        from,
                        to,
                        result: result.map(Box::new),
                    }),
                }
            }
            (Type::Record(r1), Type::Record(r2))
                if r1.tail.is_none()
                    && r2.tail.is_none()
                    && r1.entries.len() == r2.entries.len() =>
            {
                let mut any = false;
                let mut fields = Vec::with_capacity(r1.entries.len());
                for (label, t1) in &r1.entries {
                    let t2 = r2.get(label)?;
                    let field_lift = self.plan_lift_in(t1, t2, path, seen_adts);
                    any |= field_lift.is_some();
                    fields.push((label.to_string(), field_lift));
                }
                any.then_some(DataLift::Record(fields))
            }
            (Type::Tuple(t1), Type::Tuple(t2)) if t1.len() == t2.len() => {
                let mut any = false;
                let mut elems = Vec::with_capacity(t1.len());
                for (x, y) in t1.iter().zip(t2) {
                    let elem_lift = self.plan_lift_in(x, y, path, seen_adts);
                    any |= elem_lift.is_some();
                    elems.push(elem_lift);
                }
                any.then_some(DataLift::Tuple(elems))
            }
            _ => match (self.eff_parts(&a), self.eff_parts(&e)) {
                (Some((_, _, r1)), Some((_, _, r2))) => {
                    match self.plan_lift_in(&r1, &r2, path, seen_adts)? {
                        DataLift::Direct(l) => Some(DataLift::Direct(Lift::Eff(Box::new(l)))),
                        other => Some(DataLift::Eff(Box::new(other))),
                    }
                }
                _ => self.plan_app_lift(&a, &e, path, seen_adts),
            },
        }
    }

    fn plan_app_lift(
        &self,
        a: &Type,
        e: &Type,
        path: &mut Vec<AliasKey>,
        seen_adts: &mut Vec<(ConName, ConName)>,
    ) -> Option<DataLift> {
        let ((h1, args1), (h2, args2)) = (a.spine(), e.spine());
        let Type::Con { module, name } = h1 else {
            return None;
        };
        if h1 != h2 || args1.len() != args2.len() || args1.is_empty() {
            return None;
        }
        if h1.is_lang(Lang::List)
            && let ([x], [y]) = (&args1[..], &args2[..])
        {
            return self
                .plan_lift_in(x, y, path, seen_adts)
                .map(|inner| DataLift::List(Box::new(inner)));
        }
        if h1.is_lang(Lang::Seq)
            && let ([x], [y]) = (&args1[..], &args2[..])
        {
            return self
                .plan_lift_in(x, y, path, seen_adts)
                .map(|inner| DataLift::Seq(Box::new(inner)));
        }
        // Only lift plain non-recursive ADTs whose constructors are visible.
        let key = (*module, *name);
        if seen_adts.contains(&key) {
            return None;
        }
        let Form::Adt { constructors, .. } = self.env.type_def(module, name)?.typing() else {
            return None;
        };
        if constructors.is_empty() {
            return None;
        }
        seen_adts.push(key);
        let result =
            self.plan_adt_lift(module, name, constructors, &args1, &args2, path, seen_adts);
        seen_adts.pop();
        result
    }

    #[allow(clippy::too_many_arguments, clippy::too_many_lines)]
    fn plan_adt_lift(
        &self,
        module: &str,
        name: &str,
        constructors: &[String],
        args1: &[&Type],
        args2: &[&Type],
        path: &mut Vec<AliasKey>,
        seen_adts: &mut Vec<(ConName, ConName)>,
    ) -> Option<DataLift> {
        let mut any = false;
        let mut ctors = Vec::with_capacity(constructors.len());
        for ctor_name in constructors {
            let entity = Entity {
                module: module.to_owned(),
                namespace: Namespace::Constructor,
                name: ctor_name.clone(),
            };
            let scheme = self.env.value(&entity)?;
            let (vars, constraints, body) = match scheme {
                Type::Forall {
                    vars,
                    constraints,
                    body,
                } => (vars.as_slice(), constraints.as_slice(), body.as_ref()),
                other => (&[][..], &[][..], other),
            };
            // Skip constructors carrying existential/GADT dictionaries.
            if !constraints.is_empty() {
                return None;
            }
            let mut field_tys = Vec::new();
            let mut cur = body;
            while let Type::Fun {
                param,
                effects: None,
                result,
                ..
            } = cur
            {
                field_tys.push(param.as_ref());
                cur = result;
            }
            // Strip any capture wrapper on the constructor's return type.
            let mut ret = cur;
            while let Type::Captured { ty, .. } | Type::Bounded { ty, .. } = ret {
                ret = ty;
            }
            let (ret_head, ret_args) = ret.spine();
            if !matches!(ret_head, Type::Con { module: m, name: n } if m == module && n == name)
                || ret_args.len() != args1.len()
            {
                return None;
            }
            let mut subst1 = Vec::with_capacity(args1.len());
            let mut subst2 = Vec::with_capacity(args2.len());
            for (i, ret_arg) in ret_args.iter().enumerate() {
                let Type::Var(var_name) = ret_arg else {
                    // GADT index refinement — do not synthesize a generic ADT lift.
                    return None;
                };
                if subst1.iter().any(|(v, _)| v == var_name) {
                    return None;
                }
                subst1.push((var_name.clone(), args1[i].clone()));
                subst2.push((var_name.clone(), args2[i].clone()));
            }
            // Any remaining quantified vars (e.g. hidden capture rows) instantiate to empty.
            for v in vars {
                if !subst1.iter().any(|(k, _)| k == &v.name) {
                    if v.kind == super::super::kinds::Kind::CaptureRow {
                        subst1.push((v.name.clone(), Type::empty_row()));
                        subst2.push((v.name.clone(), Type::empty_row()));
                    } else {
                        // Existential type variable — cannot generically reconstruct.
                        return None;
                    }
                }
            }
            // Reject recursive ADTs (they would require a recursive lifting helper).
            if field_tys.iter().any(|f| {
                f.contains(&mut |t| {
                    matches!(t, Type::Con { module: m, name: n } if m == module && n == name)
                })
            }) {
                return None;
            }
            let mut field_lifts = Vec::with_capacity(field_tys.len());
            #[cfg(not(target_arch = "wasm32"))]
            let mut pat_fields = Vec::with_capacity(field_tys.len());
            #[cfg(not(target_arch = "wasm32"))]
            let mut out_fields = Vec::with_capacity(field_tys.len());
            for f in &field_tys {
                let f1 = f.substitute(&subst1);
                let f2 = f.substitute(&subst2);
                let lifted = self.plan_lift_in(&f1, &f2, path, seen_adts);
                any |= lifted.is_some();
                field_lifts.push(lifted);
                #[cfg(not(target_arch = "wasm32"))]
                {
                    pat_fields.push(f1);
                    out_fields.push(f2);
                }
            }
            let ctor = Constructor {
                module: module.to_owned(),
                ty: name.to_owned(),
                name: ctor_name.clone(),
                arity: field_tys.len(),
                rep: self.env.constructor_rep(module, name, ctor_name),
                dicts: 0,
                fields: Vec::new(),
                type_args: Vec::new(),
            };
            ctors.push(AdtCtorLift {
                ctor,
                fields: field_lifts,
                #[cfg(not(target_arch = "wasm32"))]
                pat_fields,
                #[cfg(not(target_arch = "wasm32"))]
                out_fields,
                #[cfg(not(target_arch = "wasm32"))]
                pat_ir_fields: Vec::new(),
                #[cfg(not(target_arch = "wasm32"))]
                out_ir_fields: Vec::new(),
            });
        }
        any.then_some(DataLift::Adt { ctors })
    }
}

fn wrapper_inner(ty: &Type, role: Lang) -> Option<Type> {
    let (head, args) = ty.spine();
    match args[..] {
        [inner] if head.is_lang(role) => Some(inner.clone()),
        _ => None,
    }
}
