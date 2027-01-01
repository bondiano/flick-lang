//! Pattern matching: each pattern becomes a test of the subject and the
//! bindings it makes. Arms are tried top to bottom; a guard that fails goes
//! on to the next arm.

use flick_pretty::{Document, Documentable, docvec};

use super::arith::Native;
use super::decide::ArmOut;
use super::expr::enum_literal;
use super::go_type::{GoType, OptCon, Typed};
use super::layout::{block, call, conjunction, statement};
use super::{Gen, names, own};
use flick_ir::{Arm, Constructor, Expr, Lit, Pat, Rep};

#[derive(Default)]
pub(super) struct Test<'a> {
    pub(super) conds: Vec<Document<'a>>,
    pub(super) binds: Vec<(&'a str, &'a str, Document<'a>, Option<GoType>)>,
    pub(super) lets: Vec<(&'a str, &'a str, Option<GoType>)>,
    pub(super) or_targets: Option<Vec<(&'a str, Option<GoType>)>>,
}

pub(super) fn merge_let<'a>(
    lets: &mut Vec<(&'a str, &'a str, Option<GoType>)>,
    raw: &'a str,
    local: &'a str,
    go_ty: Option<GoType>,
) {
    if let Some((_, _, slot)) = lets.iter_mut().find(|(_, l, _)| *l == local) {
        if *slot != go_ty {
            *slot = None;
        }
    } else {
        lets.push((raw, local, go_ty));
    }
}

impl<'a> Gen<'a> {
    /// Formats a literal for equality against `subject_native`, unboxing special
    /// runtime float constants (`NaN`, `Inf`, `NegInf`, `NegZero`) when needed.
    pub(super) fn pattern_lit(
        &mut self,
        lit: &Lit,
        subject_native: Option<Native>,
    ) -> Document<'a> {
        let a = self.a;
        let lit_doc = self.literal(lit).to_doc(a);
        match (lit, subject_native) {
            (Lit::Float(x), Some(Native::Float)) if !Native::is_native_float_lit(*x) => {
                Native::Float.unbox(a, lit_doc)
            }
            (Lit::Float32(x), Some(Native::Float32)) if !Native::is_native_float32_lit(*x) => {
                Native::Float32.unbox(a, lit_doc)
            }
            _ => lit_doc,
        }
    }

    pub(super) fn test(
        &mut self,
        pat: &Pat,
        subject: Document<'a>,
        subject_ty: Option<GoType>,
        t: &mut Test<'a>,
    ) {
        let a = self.a;
        match pat {
            Pat::Wild | Pat::Lit(Lit::Unit) => {}
            Pat::Bind(name) => t.binds.push((
                a.alloc_str(name),
                a.alloc_str(&names::local(name)),
                subject,
                subject_ty,
            )),
            Pat::Lit(lit @ Lit::BigInt(_)) => {
                let lit = self.literal(lit).to_doc(a);
                let f = if subject_ty == Some(GoType::Scalar(Native::BigInt)) {
                    "flickrt.EqBigInt"
                } else {
                    "flickrt.Same"
                };
                t.conds.push(call(a, f, [subject, lit]));
            }
            Pat::Lit(lit) => {
                let lit_doc =
                    self.pattern_lit(lit, subject_ty.as_ref().and_then(GoType::as_scalar));
                t.conds.push(docvec![a, "(", subject, " == ", lit_doc, ")"]);
            }
            Pat::Tuple(items) => {
                let shape = match &subject_ty {
                    Some(GoType::Tuple(s)) if s.fields.len() == items.len() => Some(s.clone()),
                    _ => None,
                };
                if let Some(shape) = shape {
                    self.register_tuple(&shape);
                    for (i, item) in items.iter().enumerate() {
                        let field = docvec![a, subject, ".F", i];
                        self.test(item, field, shape.field_go_type(i), t);
                    }
                } else {
                    for (i, item) in items.iter().enumerate() {
                        self.test(item, call(a, "flickrt.At", [subject, i.to_doc(a)]), None, t);
                    }
                }
            }
            Pat::List(items, rest) => {
                self.test_list_pat(items, rest.as_deref(), subject, subject_ty, t);
            }
            Pat::Record(fields) => {
                let shape = match &subject_ty {
                    Some(GoType::Record(s)) => Some(s.clone()),
                    _ => None,
                };
                for (label, p) in fields {
                    if let Some(ref shape) = shape
                        && let Some(place) = shape.index_of(label)
                    {
                        let field = docvec![a, subject, ".F", place];
                        self.test(p, field, shape.field_go_type(place), t);
                    } else {
                        let field = call(a, "flickrt.Field", [subject, self.string(label)]);
                        self.test(p, field, None, t);
                    }
                }
            }
            Pat::Con(c, args) if c.rep != Rep::Tagged => {
                match &c.rep {
                    Rep::Typeof(class) => {
                        let class = self.string(class.name());
                        t.conds.push(call(a, "flickrt.IsClass", [subject, class]));
                    }
                    Rep::Literal(l) => {
                        let lit = a.text(a.alloc_str(&enum_literal(l)));
                        t.conds.push(call(a, "flickrt.Same", [subject, lit]));
                    }
                    Rep::Tagged | Rep::Unboxed => {}
                }
                let ty = subject_ty.filter(|_| c.rep == Rep::Unboxed);
                for arg in args {
                    self.test(arg, subject, ty.clone(), t);
                }
            }
            Pat::Con(c, args) => self.tagged(c, args, subject, subject_ty, t),
            Pat::Or(alternatives) => self.test_or(alternatives, subject, subject_ty.as_ref(), t),
            Pat::As(inner, name) => {
                self.test(inner, subject, subject_ty.clone(), t);
                t.binds.push((
                    a.alloc_str(name),
                    a.alloc_str(&names::local(name)),
                    subject,
                    subject_ty,
                ));
            }
        }
    }

    fn test_list_pat(
        &mut self,
        items: &[Pat],
        rest: Option<&Pat>,
        subject: Document<'a>,
        subject_ty: Option<GoType>,
        t: &mut Test<'a>,
    ) {
        let a = self.a;
        let op = if rest.is_some() { " >= " } else { " == " };
        if let Some(GoType::List(elem)) = subject_ty {
            self.register_go_type(&elem);
            let len = call(a, "len", [subject]);
            t.conds.push(docvec![a, len, op, items.len()]);
            for (i, item) in items.iter().enumerate() {
                self.test(
                    item,
                    docvec![a, subject, "[", i, "]"],
                    Some((*elem).clone()),
                    t,
                );
            }
            if let Some(rest) = rest {
                let slice_tail = docvec![a, subject, "[", items.len(), ":]"];
                self.test(rest, slice_tail, Some(GoType::List(elem)), t);
            }
        } else {
            let len = call(a, "flickrt.Len", [subject]);
            t.conds.push(docvec![a, len, op, items.len()]);
            for (i, item) in items.iter().enumerate() {
                self.test(item, call(a, "flickrt.At", [subject, i.to_doc(a)]), None, t);
            }
            if let Some(rest) = rest {
                let after = items.len().to_doc(a);
                self.test(rest, call(a, "flickrt.Rest", [subject, after]), None, t);
            }
        }
    }

    /// The test of a tagged constructor and of its fields.
    fn tagged(
        &mut self,
        c: &Constructor,
        args: &[Pat],
        subject: Document<'a>,
        subject_ty: Option<GoType>,
        t: &mut Test<'a>,
    ) {
        let a = self.a;
        if matches!(subject_ty, Some(GoType::Ordering)) {
            if let Some(oc) = self.ord_con(c) {
                t.conds
                    .push(docvec![a, "(", subject, " == ", oc.go_lit(), ")"]);
            }
            return;
        }
        if let Some(GoType::Opt(repr)) = subject_ty {
            match self.opt_con(c) {
                Some(OptCon::None) => {
                    t.conds.push(repr.is_none_doc(a, subject));
                }
                Some(OptCon::Some) => {
                    t.conds.push(repr.is_some_doc(a, subject));
                    if let Some(arg) = args.first() {
                        self.test(arg, repr.unwrap_doc(a, subject), repr.payload_go_type(), t);
                    }
                }
                None => unreachable!("Option value matched against non-Option constructor"),
            }
            return;
        }
        if let Some(GoType::Adt(shape)) = subject_ty {
            if let Some(vi) = shape.variant_index(c) {
                self.register_adt(&shape);
                if let Some(cond) = shape.variant_test_doc(a, subject, vi) {
                    t.conds.push(cond);
                }
                for (i, arg) in args.iter().enumerate() {
                    let path = match shape.slot_index(vi, i) {
                        Some(p) => docvec![a, subject, ".F", p],
                        None => self.unit().doc,
                    };
                    self.test(arg, path, shape.field_go_type(vi, i), t);
                }
            }
            return;
        }
        if let Some(opt_con) = self.opt_con(c) {
            match opt_con {
                OptCon::None => t.conds.push(call(a, "flickrt.IsNone", [subject])),
                OptCon::Some => {
                    t.conds.push(call(a, "flickrt.IsSome", [subject]));
                    if let Some(arg) = args.first() {
                        self.test(arg, call(a, "flickrt.UnwrapSome", [subject]), None, t);
                    }
                }
            }
            return;
        }
        if let Some((ty, held)) = self.own_type(c) {
            t.conds
                .push(call(a, a.alloc_str(&own::test(&ty)), [subject]));
            if matches!(held, own::Held::Zero) {
                return;
            }
            let ty = a.alloc_str(&ty);
            let field = |i: usize| docvec![a, subject, ".(*", ty, ").F[", i, "]"];
            match (held, args) {
                (own::Held::Record(shape), [arg]) => {
                    self.register_shape(&shape);
                    let record = docvec![a, subject, ".(*", ty, ").Rec"];
                    self.test(arg, record, Some(GoType::Record(shape)), t);
                }
                (own::Held::Fields(slots), args) if slots.iter().any(Option::is_some) => {
                    for (i, arg) in args.iter().enumerate() {
                        let path = docvec![a, subject, ".(*", ty, ").F", i];
                        self.test(arg, path, slots[i].map(GoType::Scalar), t);
                    }
                }
                (_, args) => {
                    for (i, arg) in args.iter().enumerate() {
                        self.test(arg, field(i), None, t);
                    }
                }
            }
            return;
        }
        let tag = self.string(&self.tag(c));
        let is =
            if own::is_owned_adt_type(self.input.own_module(&c.module).is_some(), &c.module, &c.ty)
            {
                "flickrt.IsData"
            } else {
                "flickrt.IsTag"
            };
        t.conds.push(call(a, is, [subject, tag]));
        for (i, arg) in args.iter().enumerate() {
            self.test(arg, call(a, "flickrt.Get", [subject, i.to_doc(a)]), None, t);
        }
    }

    fn declare_lets(&mut self, lets: &[(&'a str, &'a str, Option<GoType>)]) {
        for (raw, local, go_ty) in lets {
            if let Some(gt) = go_ty {
                self.register_go_type(gt);
            }
            let ty_name = self.go_type_name(go_ty.as_ref());
            self.emit(docvec![self.a, "var ", *local, " ", ty_name]);
            self.emit_guard(local);
            self.forget_schema_local(raw);
            self.local_funcs.remove(*raw);
            self.raw_origins.remove(*raw);
            match go_ty {
                Some(gt) => {
                    self.go_types.insert((*raw).to_owned(), gt.clone());
                }
                None => {
                    self.go_types.remove(*raw);
                }
            }
        }
    }

    pub(super) fn destructure(
        &mut self,
        pat: &Pat,
        subject: Document<'a>,
        subject_ty: Option<GoType>,
    ) {
        self.destructure_with_types(pat, subject, subject_ty, &[]);
    }

    pub(super) fn destructure_with_types(
        &mut self,
        pat: &Pat,
        subject: Document<'a>,
        subject_ty: Option<GoType>,
        binder_types: &[(String, flick_ir::TypeRef)],
    ) {
        self.destructure_with_types_and_list_use(pat, subject, subject_ty, binder_types, |_, _| {
            false
        });
    }

    pub(super) fn destructure_with_types_and_list_use(
        &mut self,
        pat: &Pat,
        subject: Document<'a>,
        subject_ty: Option<GoType>,
        binder_types: &[(String, flick_ir::TypeRef)],
        list_used: impl Fn(&Self, &str) -> bool,
    ) {
        let mut t = Test::default();
        self.test(pat, subject, subject_ty, &mut t);
        if !t.lets.is_empty() {
            self.declare_lets(&t.lets);
            self.emit(docvec![self.a, "_ = ", conjunction(self.a, t.conds)]);
        }
        for (raw, _, path, go_ty) in t.binds {
            let (bound_doc, bound_ty) = if go_ty.is_none() {
                if let Some(gt) =
                    self.pattern_binder_unbox_type(raw, binder_types, || list_used(self, raw))
                {
                    let code = self.coerce(
                        Typed {
                            code: path.into(),
                            ty: None,
                        },
                        Some(&gt),
                    );
                    (code.doc, Some(gt))
                } else {
                    (path, None)
                }
            } else {
                (path, go_ty)
            };
            self.bind_typed(raw, bound_doc.into(), bound_ty);
        }
    }

    pub(super) fn arms(
        &mut self,
        subject: Document<'a>,
        subject_ty: Option<&GoType>,
        arms: &[Arm],
        out_mode: &ArmOut<'a>,
    ) {
        if self.decide(subject, subject_ty, arms, out_mode) {
            return;
        }
        let a = self.a;
        let mut out = Vec::new();
        let in_tail = matches!(out_mode, ArmOut::Return);
        if out_mode.uses_loop() {
            self.break_barrier_depth += 1;
        }
        for arm in arms {
            let (stmts, ()) = self.block(|g| {
                g.arm_in(
                    subject,
                    subject_ty.cloned(),
                    &arm.pat,
                    &arm.binder_types,
                    arm.guard.as_ref(),
                    &arm.body,
                    in_tail,
                    |g, body| g.arm_body(body, out_mode),
                );
            });
            out.extend(stmts);
        }
        if out_mode.uses_loop() {
            self.break_barrier_depth -= 1;
            out.push(statement(a, "flickrt.NoMatch()").into());
            self.emit(docvec![a, "for ", block(a, out)]);
        } else {
            self.buf.extend(out);
            self.emit(match &self.returns {
                Some(_) => "panic(flickrt.NoMatch())",
                None => "return flickrt.NoMatch()",
            });
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn arm(
        &mut self,
        subject: Document<'a>,
        subject_ty: Option<GoType>,
        pat: &Pat,
        binder_types: &[(String, flick_ir::TypeRef)],
        guard: Option<&Expr>,
        value: &Expr,
        body: impl FnOnce(&mut Self, &Expr),
    ) {
        self.arm_in(
            subject,
            subject_ty,
            pat,
            binder_types,
            guard,
            value,
            false,
            body,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn arm_in(
        &mut self,
        subject: Document<'a>,
        subject_ty: Option<GoType>,
        pat: &Pat,
        binder_types: &[(String, flick_ir::TypeRef)],
        guard: Option<&Expr>,
        value: &Expr,
        in_tail: bool,
        body: impl FnOnce(&mut Self, &Expr),
    ) {
        let a = self.a;
        let saved_env = self.save_local_env();
        let mut t = Test::default();
        self.test(pat, subject, subject_ty, &mut t);
        let emit_inner = |g: &mut Self| {
            let (inner, ()) = g.block(|g| {
                for (raw, _, path, go_ty) in &t.binds {
                    let (bound_doc, bound_ty) = if go_ty.is_none() {
                        g.unbox_pattern_binder(raw, *path, binder_types, |g| {
                            g.expr_uses_as_typed_list_in(raw, value, guard, in_tail)
                        })
                    } else {
                        (*path, go_ty.clone())
                    };
                    g.bind_typed(raw, bound_doc.into(), bound_ty);
                }
                match guard {
                    Some(guard) => {
                        let test = g.expr_bool(guard).doc;
                        let (b, ()) = g.block(|g| body(g, value));
                        g.emit(docvec![a, "if ", test, " ", block(a, b)]);
                    }
                    None => body(g, value),
                }
            });
            if t.conds.is_empty() {
                block(a, inner)
            } else {
                docvec![a, "if ", conjunction(a, t.conds), " ", block(a, inner)]
            }
        };
        if t.lets.is_empty() {
            let arm_doc = emit_inner(self);
            self.restore_local_env(saved_env);
            self.emit(arm_doc);
        } else {
            let (outer, ()) = self.block(|g| {
                g.declare_lets(&t.lets);
                let arm_doc = emit_inner(g);
                g.emit(arm_doc);
            });
            self.restore_local_env(saved_env);
            self.emit(block(a, outer));
        }
    }
}
