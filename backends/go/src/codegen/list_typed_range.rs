//! Preallocated Go loop emission for `List.map f (List.range lo hi)`.
//!
//! `fuse_list` intentionally leaves a lone `List.map` over `List.range` intact
//! so both JS and Go can compute the exact length once and allocate the output
//! slice directly instead of growing dynamically.

use flick_ir::{Expr, ExprKind, Stage};
use flick_pretty::docvec;

use super::Gen;
use super::arith::Native;
use super::go_type::{GoType, Typed};
use super::layout::{block, statement};

impl<'a> Gen<'a> {
    fn match_typed_list_range<'e>(&self, xs_expr: &'e Expr) -> Option<(&'e Expr, &'e Expr, bool)> {
        let mut cur = xs_expr;
        while let ExprKind::Block(stmts, inner) = &cur.kind {
            if stmts.is_empty() {
                cur = inner;
            } else {
                break;
            }
        }
        let ExprKind::App {
            func,
            arg,
            arg_first,
            stage,
        } = &cur.kind
        else {
            return None;
        };
        let (head_expr, piped) = if *arg_first {
            if *stage != Stage::Pure {
                return None;
            }
            (func.as_ref(), Some(arg.as_ref()))
        } else {
            (cur, None)
        };
        let (head, args) = head_expr.spine();
        let (module, name) = match &head.kind {
            ExprKind::Global { module, name, .. } => (module.as_str(), name.as_str()),
            ExprKind::Dicts(inner, dicts) if dicts.is_empty() => match &inner.kind {
                ExprKind::Global { module, name, .. } => (module.as_str(), name.as_str()),
                _ => return None,
            },
            _ => return None,
        };
        if self.builtin_list_foreign(module, name, 0) != Some(("flick:rt", "listRange")) {
            return None;
        }
        match (args.as_slice(), piped) {
            ([(lo, Stage::Pure), (hi, Stage::Pure)], None) => Some((*lo, *hi, false)),
            ([(lo, Stage::Pure)], Some(hi)) => Some((*lo, hi, true)),
            _ => None,
        }
    }

    pub(super) fn try_inline_typed_range_map(
        &mut self,
        cb_expr: &Expr,
        xs_expr: &Expr,
        in_elem: &GoType,
        out_elem: &GoType,
    ) -> Option<Typed<'a>> {
        if in_elem != &GoType::Scalar(Native::Int) {
            return None;
        }
        let (lo_expr, hi_expr, range_piped) = self.match_typed_list_range(xs_expr)?;
        let cb = self.classify_typed_unary(cb_expr, in_elem, out_elem)?;
        let out_list = GoType::List(Box::new(out_elem.clone()));
        self.register_go_type(&out_list);
        let int_gt = Some(GoType::Scalar(Native::Int));
        let a = self.a;
        let (lo_var, hi_var, len_var, out_var, idx_var, el_var) = (
            self.temp(),
            self.temp(),
            self.temp(),
            self.temp(),
            self.temp(),
            self.temp(),
        );
        let res_ty = self.go_type_name(Some(&out_list));
        if range_piped {
            let pair = self.ordered_into(&[hi_expr, lo_expr], &[int_gt.clone(), int_gt]);
            self.emit(docvec![a, "var ", hi_var, " int32 = ", pair[0].doc]);
            self.emit_guard(hi_var);
            self.emit(docvec![a, "var ", lo_var, " int32 = ", pair[1].doc]);
            self.emit_guard(lo_var);
        } else {
            let pair = self.ordered_into(&[lo_expr, hi_expr], &[int_gt.clone(), int_gt]);
            self.emit(docvec![a, "var ", lo_var, " int32 = ", pair[0].doc]);
            self.emit_guard(lo_var);
            self.emit(docvec![a, "var ", hi_var, " int32 = ", pair[1].doc]);
            self.emit_guard(hi_var);
        }
        self.emit(docvec![a, "var ", len_var, " int = 0"]);
        let set_len = statement(
            a,
            docvec![
                a,
                len_var,
                " = int(int64(",
                hi_var,
                ") - int64(",
                lo_var,
                "))"
            ],
        );
        self.emit(docvec![
            a,
            "if ",
            lo_var,
            " < ",
            hi_var,
            " ",
            block(a, [set_len])
        ]);
        self.emit(docvec![
            a, "var ", out_var, " ", res_ty, " = make(", res_ty, ", ", len_var, ")"
        ]);
        self.emit_guard(out_var);
        let (mut stmts, mapped) = self.in_loop_scope(None, |g| {
            g.emit(docvec![
                a,
                "var ",
                el_var,
                " int32 = ",
                lo_var,
                " + int32(",
                idx_var,
                ")"
            ]);
            g.emit_guard(el_var);
            g.emit_typed_unary_step(&cb, el_var, in_elem, out_elem)
        });
        stmts.push(statement(a, docvec![a, out_var, "[", idx_var, "] = ", mapped.doc]).into());
        self.emit(docvec![
            a,
            "for ",
            idx_var,
            " := 0; ",
            idx_var,
            " < ",
            len_var,
            "; ",
            idx_var,
            "++ ",
            block(a, stmts)
        ]);
        Some(Typed {
            code: self.code(out_var),
            ty: Some(out_list),
        })
    }
}
