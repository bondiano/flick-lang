//! Concrete typed Go function signatures (`func(*flickrt.Fiber, ...) R`)
//! and bidirectional adapters to/from erased `flickrt.Value` functions.

use std::iter;

use flick_backend_support::Known;
use flick_ir::{IrType, Lang, Stage};
use flick_pretty::{Document, DocumentArena, docvec};
use serde::{Deserialize, Serialize};

use super::go_type::{GoType, MAX_LAYOUT_DEPTH, TypeDecls, unfold_head};
use super::layout::{call, closure, signature};

/// Concrete typed Go function signature for one stage-group of a Flick function
/// type: parameters taken together (always one per stage from `FunRepr::of_depth`
/// so curried stage evaluation order and defects are preserved), whether the
/// final stage of this group runs effects, and the optional typed Go return type.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub(super) struct FunRepr {
    pub(super) params: Vec<Option<GoType>>,
    pub(super) effectful: bool,
    pub(super) result: Option<Box<GoType>>,
}

impl FunRepr {
    pub(super) fn of_depth(
        lang: &Known,
        decls: &TypeDecls,
        ty: &IrType,
        depth: usize,
    ) -> Option<Self> {
        if depth > MAX_LAYOUT_DEPTH || has_unspecialized_type_vars(lang, decls, ty, depth) {
            return None;
        }
        let unfolded = unfold_head(decls, ty).ok()?;
        let IrType::Fun {
            param,
            stage,
            result,
        } = &*unfolded
        else {
            return None;
        };
        let p_gt = GoType::of_specialized_depth(lang, decls, Some(param), depth + 1);
        let res_gt = GoType::of_specialized_depth(lang, decls, Some(result), depth + 1);
        Some(FunRepr {
            params: vec![p_gt],
            effectful: *stage != Stage::Pure,
            result: res_gt.map(Box::new),
        })
    }

    /// Peels `stages` nested single-parameter `FunRepr` stages starting at `self`.
    pub(super) fn peel_chain(&self, stages: usize) -> Option<Vec<&FunRepr>> {
        let mut repr = self;
        let mut chain = Vec::with_capacity(stages);
        for step in 0..stages {
            if repr.params.len() != 1 {
                return None;
            }
            chain.push(repr);
            if step + 1 < stages {
                let Some(GoType::Fun(next)) = repr.result.as_deref() else {
                    return None;
                };
                repr = next;
            }
        }
        Some(chain)
    }

    pub(super) fn param_at(&self, index: usize) -> Option<&GoType> {
        if index < self.params.len() {
            return self.params[index].as_ref();
        }
        match self.result.as_deref()? {
            GoType::Fun(inner) => inner.param_at(index - self.params.len()),
            _ => None,
        }
    }

    pub(super) fn result_after(&self, count: usize) -> Option<&GoType> {
        if count == self.params.len() {
            return self.result.as_deref();
        }
        if count > self.params.len()
            && let Some(GoType::Fun(inner)) = self.result.as_deref()
        {
            return inner.result_after(count - self.params.len());
        }
        None
    }

    pub(super) fn go_type(&self) -> String {
        let mut out = String::from("func(*flickrt.Fiber");
        for p in &self.params {
            out.push_str(", ");
            match p {
                Some(gt) => out.push_str(&gt.go_type()),
                None => out.push_str("flickrt.Value"),
            }
        }
        out.push_str(") ");
        match &self.result {
            Some(gt) => out.push_str(&gt.go_type()),
            None => out.push_str("flickrt.Value"),
        }
        out
    }

    pub(super) fn visit_go_types(&self, f: &mut impl FnMut(&GoType)) {
        for p in self.params.iter().flatten() {
            f(p);
        }
        if let Some(res) = &self.result {
            f(res);
        }
    }

    fn box_var_doc_at<'a>(
        &self,
        a: &'a DocumentArena<'a>,
        fn_var: &str,
        depth: usize,
    ) -> Document<'a> {
        let n = self.params.len();
        if n == 1 && self.params[0].is_none() && self.result.is_none() {
            let wrap = if self.effectful {
                "flickrt.DirectOp1"
            } else {
                "flickrt.Fn"
            };
            return call(a, wrap, [a.text(a.alloc_str(fn_var))]);
        }
        let p_names: Vec<&'a str> = (0..n)
            .map(|i| a.alloc_str(&format!("b{depth}_{i}")))
            .collect();
        let call_args = iter::once(a.text("fb")).chain(self.params.iter().enumerate().map(
            |(i, p_ty)| match p_ty {
                Some(GoType::Fun(inner)) => inner.unbox_var_doc_at(a, p_names[i], depth + 1),
                Some(gt) => gt.unbox_doc(a, a.text(p_names[i])),
                None => a.text(p_names[i]),
            },
        ));
        let invoked = call(a, a.text(a.alloc_str(fn_var)), call_args);
        let boxed_res = match &self.result {
            Some(gt) => gt.box_if_needed(a, invoked),
            None => invoked,
        };
        if self.effectful {
            match n {
                1 => {
                    let head = format!(
                        "func(fb *flickrt.Fiber, {} flickrt.Value) flickrt.Value",
                        p_names[0]
                    );
                    return call(
                        a,
                        "flickrt.DirectOp1",
                        [closure(a, head, [docvec![a, "return ", boxed_res]])],
                    );
                }
                2 => {
                    let head = format!("func({}) flickrt.Value", signature(&p_names));
                    return call(
                        a,
                        "flickrt.DirectOp2",
                        [closure(a, head, [docvec![a, "return ", boxed_res]])],
                    );
                }
                _ => {}
            }
        }
        let body = if self.effectful {
            let task = closure(
                a,
                "func(fb *flickrt.Fiber) flickrt.Value",
                [docvec![a, "return ", boxed_res]],
            );
            call(a, "flickrt.Eff", [task])
        } else {
            boxed_res
        };
        match n {
            1 => {
                let head = format!(
                    "func(fb *flickrt.Fiber, {} flickrt.Value) flickrt.Value",
                    p_names[0]
                );
                call(
                    a,
                    "flickrt.Fn",
                    [closure(a, head, [docvec![a, "return ", body]])],
                )
            }
            2 | 3 => {
                let wrap = if n == 2 { "flickrt.Fn2" } else { "flickrt.Fn3" };
                let head = format!("func({}) flickrt.Value", signature(&p_names));
                call(a, wrap, [closure(a, head, [docvec![a, "return ", body]])])
            }
            _ => {
                let mut cur = body;
                for &p in p_names.iter().rev() {
                    let head = format!("func(fb *flickrt.Fiber, {p} flickrt.Value) flickrt.Value");
                    cur = call(
                        a,
                        "flickrt.Fn",
                        [closure(a, head, [docvec![a, "return ", cur]])],
                    );
                }
                cur
            }
        }
    }

    pub(super) fn box_doc<'a>(&self, a: &'a DocumentArena<'a>, v: Document<'a>) -> Document<'a> {
        if self.params.len() == 1 && self.params[0].is_none() && self.result.is_none() {
            let wrap = if self.effectful {
                "flickrt.DirectOp1"
            } else {
                "flickrt.Fn"
            };
            return call(a, wrap, [v]);
        }
        let fn_ty = a.alloc_str(&self.go_type());
        let inner = self.box_var_doc_at(a, "fn", 0);
        let wrapper = closure(
            a,
            docvec![a, "func(fn ", fn_ty, ") flickrt.Value"],
            [docvec![a, "return ", inner]],
        );
        docvec![a, wrapper, "(", v, ")"]
    }

    fn unbox_var_doc_at<'a>(
        &self,
        a: &'a DocumentArena<'a>,
        fn_var: &str,
        depth: usize,
    ) -> Document<'a> {
        let mut sig_parts = vec![a.text("fb *flickrt.Fiber")];
        let mut boxed_args = Vec::with_capacity(self.params.len());
        for (i, p_ty) in self.params.iter().enumerate() {
            let p_name = a.alloc_str(&format!("u{depth}_{i}"));
            let ty_s = match p_ty {
                Some(gt) => a.alloc_str(&gt.go_type()),
                None => "flickrt.Value",
            };
            sig_parts.push(docvec![a, p_name, " ", ty_s]);
            let boxed = match p_ty {
                Some(GoType::Fun(inner)) => inner.box_var_doc_at(a, p_name, depth + 1),
                Some(gt) => gt.box_if_needed(a, a.text(p_name)),
                None => a.text(p_name),
            };
            boxed_args.push(boxed);
        }
        let mut expr = a.text(a.alloc_str(fn_var));
        let mut idx = 0;
        while idx < boxed_args.len() {
            let take = (boxed_args.len() - idx).min(3);
            let apply_fn = ["flickrt.Apply", "flickrt.Apply2", "flickrt.Apply3"][take - 1];
            let args = iter::once(a.text("fb"))
                .chain(iter::once(expr))
                .chain(boxed_args[idx..idx + take].iter().copied());
            expr = call(a, apply_fn, args);
            idx += take;
        }
        if self.effectful {
            expr = call(a, "flickrt.Run", [a.text("fb"), expr]);
        }
        let res = match &self.result {
            Some(gt) => gt.unbox_doc(a, expr),
            None => expr,
        };
        let ret_s = match &self.result {
            Some(gt) => a.alloc_str(&gt.go_type()),
            None => "flickrt.Value",
        };
        closure(
            a,
            docvec![a, "func(", a.join(sig_parts, a.text(", ")), ") ", ret_s],
            [docvec![a, "return ", res]],
        )
    }

    pub(super) fn unbox_doc<'a>(&self, a: &'a DocumentArena<'a>, v: Document<'a>) -> Document<'a> {
        let fn_ty = a.alloc_str(&self.go_type());
        let inner = self.unbox_var_doc_at(a, "fn", 0);
        let wrapper = closure(
            a,
            docvec![a, "func(fn flickrt.Value) ", fn_ty],
            [docvec![a, "return ", inner]],
        );
        docvec![a, wrapper, "(", v, ")"]
    }

    pub(super) fn adapt_doc<'a>(
        &self,
        a: &'a DocumentArena<'a>,
        v: Document<'a>,
        from: &FunRepr,
    ) -> Document<'a> {
        self.adapt_doc_at(a, v, from, 0)
    }

    fn adapt_doc_at<'a>(
        &self,
        a: &'a DocumentArena<'a>,
        v: Document<'a>,
        from: &FunRepr,
        depth: usize,
    ) -> Document<'a> {
        let mut sig_parts = vec![a.text("fb *flickrt.Fiber")];
        let mut call_args = vec![a.text("fb")];
        for (i, (to_p, from_p)) in self.params.iter().zip(&from.params).enumerate() {
            let p_name = a.alloc_str(&format!("a{depth}_{i}"));
            let ty_s = match to_p {
                Some(gt) => a.alloc_str(&gt.go_type()),
                None => "flickrt.Value",
            };
            sig_parts.push(docvec![a, p_name, " ", ty_s]);
            call_args.push(adapt_slot(
                a,
                a.text(p_name),
                to_p.as_ref(),
                from_p.as_ref(),
                depth + 1,
            ));
        }
        let invoked = call(a, "fn", call_args);
        let body = adapt_slot(
            a,
            invoked,
            from.result.as_deref(),
            self.result.as_deref(),
            depth + 1,
        );
        let ret_s = match &self.result {
            Some(gt) => a.alloc_str(&gt.go_type()),
            None => "flickrt.Value",
        };
        let inner = closure(
            a,
            docvec![a, "func(", a.join(sig_parts, a.text(", ")), ") ", ret_s],
            [docvec![a, "return ", body]],
        );
        let from_ty = a.alloc_str(&from.go_type());
        let to_ty = a.alloc_str(&self.go_type());
        let wrapper = closure(
            a,
            docvec![a, "func(fn ", from_ty, ") ", to_ty],
            [docvec![a, "return ", inner]],
        );
        docvec![a, wrapper, "(", v, ")"]
    }
}

fn adapt_slot<'a>(
    a: &'a DocumentArena<'a>,
    doc: Document<'a>,
    from: Option<&GoType>,
    to: Option<&GoType>,
    depth: usize,
) -> Document<'a> {
    if from == to {
        return doc;
    }
    match (from, to) {
        (Some(GoType::Fun(ff)), Some(GoType::Fun(tf)))
            if ff.params.len() == tf.params.len() && ff.effectful == tf.effectful =>
        {
            tf.adapt_doc_at(a, doc, ff, depth)
        }
        (Some(f), None) => f.box_if_needed(a, doc),
        (None, Some(t)) => t.unbox_doc(a, doc),
        (Some(f), Some(t)) => t.unbox_doc(a, f.box_if_needed(a, doc)),
        (None, None) => doc,
    }
}

pub(super) fn has_unspecialized_type_vars(
    lang: &Known,
    decls: &TypeDecls,
    ty: &IrType,
    depth: usize,
) -> bool {
    if depth > MAX_LAYOUT_DEPTH {
        return true;
    }
    let Ok(unfolded) = unfold_head(decls, ty) else {
        return true;
    };
    match &*unfolded {
        IrType::Var(_) | IrType::App { .. } | IrType::Forall { .. } | IrType::Exists { .. } => true,
        IrType::Fun { param, result, .. } => {
            has_unspecialized_type_vars(lang, decls, param, depth + 1)
                || has_unspecialized_type_vars(lang, decls, result, depth + 1)
        }
        IrType::Tuple(items) => items
            .iter()
            .any(|t| has_unspecialized_type_vars(lang, decls, t, depth + 1)),
        IrType::Record { fields, tail } => {
            tail.is_some()
                || fields
                    .iter()
                    .any(|(_, t)| has_unspecialized_type_vars(lang, decls, t, depth + 1))
        }
        IrType::Named { module, name, args } => {
            lang.is(Lang::Errors, module, name)
                || lang.is(Lang::ServiceImpl, module, name)
                || lang.is(Lang::Field, module, name)
                || args
                    .iter()
                    .any(|t| has_unspecialized_type_vars(lang, decls, t, depth + 1))
        }
    }
}
