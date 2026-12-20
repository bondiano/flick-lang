//! Or-pattern (`Pat::Or`) binder pre-pass and test emission for `pattern.rs`.

use flick_ir::{Pat, Rep};
use flick_pretty::{Document, docvec};

use super::go_type::{GoType, OptCon, Typed};
use super::layout::{conjunction, inline};
use super::pattern::{Test, merge_let};
use super::{Gen, names, own};

impl<'a> Gen<'a> {
    /// Pre-pass over an outermost `Pat::Or` (recursing into nested `Pat::Or`s
    /// and constructor subpatterns) to compute the final agreed `GoType` for
    /// every binder declared before the or-pattern runs.
    fn collect_or_lets(
        &self,
        pat: &Pat,
        subject_ty: Option<&GoType>,
        out: &mut Vec<(&'a str, &'a str, Option<GoType>)>,
    ) {
        let a = self.a;
        match pat {
            Pat::Wild | Pat::Lit(_) => {}
            Pat::Bind(name) => merge_let(
                out,
                a.alloc_str(name),
                a.alloc_str(&names::local(name)),
                subject_ty.cloned(),
            ),
            Pat::Tuple(items) => {
                for (i, item) in items.iter().enumerate() {
                    let slot = match subject_ty {
                        Some(GoType::Tuple(shape)) => shape.field_go_type(i),
                        _ => None,
                    };
                    self.collect_or_lets(item, slot.as_ref(), out);
                }
            }
            Pat::List(items, rest) => {
                let (elem_ty, rest_ty) = match subject_ty {
                    Some(GoType::List(elem)) => (Some(elem.as_ref()), subject_ty),
                    _ => (None, None),
                };
                for item in items {
                    self.collect_or_lets(item, elem_ty, out);
                }
                if let Some(rest) = rest {
                    self.collect_or_lets(rest, rest_ty, out);
                }
            }
            Pat::Record(fields) => {
                for (label, p) in fields {
                    let slot = match subject_ty {
                        Some(GoType::Record(shape)) => {
                            shape.index_of(label).and_then(|i| shape.field_go_type(i))
                        }
                        _ => None,
                    };
                    self.collect_or_lets(p, slot.as_ref(), out);
                }
            }
            Pat::Con(c, args) if c.rep != Rep::Tagged => {
                for arg in args {
                    self.collect_or_lets(arg, None, out);
                }
            }
            Pat::Con(c, args) => self.collect_or_con(c, args, subject_ty, out),
            Pat::Or(alts) => {
                for alt in alts {
                    self.collect_or_lets(alt, subject_ty, out);
                }
            }
            Pat::As(inner, name) => {
                self.collect_or_lets(inner, subject_ty, out);
                merge_let(
                    out,
                    a.alloc_str(name),
                    a.alloc_str(&names::local(name)),
                    subject_ty.cloned(),
                );
            }
        }
    }

    fn collect_or_con(
        &self,
        c: &flick_ir::Constructor,
        args: &[Pat],
        subject_ty: Option<&GoType>,
        out: &mut Vec<(&'a str, &'a str, Option<GoType>)>,
    ) {
        if matches!(subject_ty, Some(GoType::Ordering)) {
            return;
        }
        if let Some(GoType::Opt(repr)) = subject_ty {
            if self.opt_con(c) == Some(OptCon::Some)
                && let Some(arg) = args.first()
            {
                self.collect_or_lets(arg, repr.payload_go_type().as_ref(), out);
            }
            return;
        }
        if let Some(GoType::Adt(shape)) = subject_ty {
            if let Some(vi) = shape.variant_index(c) {
                for (i, arg) in args.iter().enumerate() {
                    self.collect_or_lets(arg, shape.field_go_type(vi, i).as_ref(), out);
                }
            }
            return;
        }
        if self.opt_con(c).is_some() {
            if let Some(arg) = args.first() {
                self.collect_or_lets(arg, None, out);
            }
            return;
        }
        match self.own_held(c) {
            Some(own::Held::Record(shape)) => {
                if let Some(arg) = args.first() {
                    let rec_ty = GoType::Record(shape);
                    self.collect_or_lets(arg, Some(&rec_ty), out);
                }
            }
            Some(held) if held.has_scalars() => {
                for (i, arg) in args.iter().enumerate() {
                    let slot = held.field_native(i).map(GoType::Scalar);
                    self.collect_or_lets(arg, slot.as_ref(), out);
                }
            }
            _ => {
                for arg in args {
                    self.collect_or_lets(arg, None, out);
                }
            }
        }
    }

    pub(super) fn test_or(
        &mut self,
        alternatives: &[Pat],
        subject: Document<'a>,
        subject_ty: Option<&GoType>,
        t: &mut Test<'a>,
    ) {
        let a = self.a;
        let targets: Vec<(&'a str, Option<GoType>)> = if let Some(outer) = &t.or_targets {
            outer.clone()
        } else {
            let mut merged = Vec::new();
            for alt in alternatives {
                self.collect_or_lets(alt, subject_ty, &mut merged);
            }
            for (raw, local, go_ty) in &merged {
                merge_let(&mut t.lets, raw, local, go_ty.clone());
            }
            merged
                .into_iter()
                .map(|(_, local, go_ty)| (local, go_ty))
                .collect()
        };
        let mut tests = Vec::with_capacity(alternatives.len());
        for alt in alternatives {
            let mut inner = Test {
                or_targets: Some(targets.clone()),
                ..Test::default()
            };
            self.test(alt, subject, subject_ty.cloned(), &mut inner);
            let cond = if inner.conds.is_empty() {
                a.text("true")
            } else {
                conjunction(a, inner.conds)
            };
            let assigns = inner.binds.into_iter().map(|(_, l, p, path_ty)| {
                let target_ty = targets
                    .iter()
                    .find(|(local, _)| *local == l)
                    .and_then(|(_, ty)| ty.as_ref());
                let value = self.coerce(
                    Typed {
                        code: p.into(),
                        ty: path_ty,
                    },
                    target_ty,
                );
                docvec![a, l, " = ", value]
            });
            let then = inline(a, assigns.chain([a.text("return true")]));
            tests.push(docvec![a, "if ", cond, " ", then]);
        }
        let tests = inline(a, tests.into_iter().chain([a.text("return false")]));
        t.conds.push(docvec![
            a,
            "func(_ *flickrt.Fiber) bool ",
            tests,
            "(",
            self.context(),
            ")"
        ]);
    }
}
