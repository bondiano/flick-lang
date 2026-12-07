//! `match` and expression forms of the unboxed option lowering.

use flick_pretty::docvec;

use super::doc::{After, Before, Head, Js, Stmt, block_js};
use super::{Gen, names};
use crate::ir::{Arm, Expr, ExprKind, Pat};

impl<'d> Gen<'_, 'd> {
    pub(super) fn emit_unboxed_option_expr(
        &mut self,
        expr: &Expr,
        passthrough: Option<&str>,
    ) -> Js<'d> {
        let a = self.a;
        match &expr.kind {
            ExprKind::Block(stmts, tail) => {
                for stmt in stmts {
                    self.stmt(stmt);
                }
                self.emit_unboxed_option_expr(tail, passthrough)
            }
            ExprKind::If(cond_e, then_e, else_e) => {
                let cond = self.expr(cond_e);
                let (mut ts, tv) = self.block(|g| g.emit_unboxed_option_expr(then_e, passthrough));
                let (mut fs, fv) = self.block(|g| g.emit_unboxed_option_expr(else_e, passthrough));
                if ts.is_empty() && fs.is_empty() {
                    let doc = docvec![
                        a,
                        cond.at(a, Before::Delimiter, After::Other),
                        " ? ",
                        tv.at(a, Before::Other, After::Other),
                        " : ",
                        fv.at(a, Before::Delimiter, After::Delimiter)
                    ];
                    return cond.starting(doc, &[cond, tv, fv]).in_parens();
                }
                let out = self.temp();
                let decl = self.declare(&out);
                ts.push(self.assign(&out, tv));
                fs.push(self.assign(&out, fv));
                let then_b = block_js(a, &ts);
                let else_b = block_js(a, &fs);
                let doc = docvec![
                    a,
                    decl.doc,
                    a.line(),
                    "if (",
                    cond.at(a, Before::Delimiter, After::Delimiter),
                    ") ",
                    then_b.doc,
                    " else ",
                    else_b.doc
                ];
                self.buf.push(Stmt::new(
                    doc,
                    decl.flags | cond.flags | then_b.flags | else_b.flags,
                ));
                self.leaf(&out)
            }
            ExprKind::Match(scrut, arms) => {
                if let ExprKind::Local(l) = &scrut.kind
                    && let Some(res) = self.emit_unboxed_option_match(l, arms, passthrough)
                {
                    return res;
                }
                unreachable!("verified by ends_in_option")
            }
            ExprKind::Con(c)
                if names::native(self.options.lang, c) == Some(names::Native::None) =>
            {
                self.leaf("null")
            }
            ExprKind::App { func, arg, .. } if matches!(&func.kind, ExprKind::Con(c) if names::native(self.options.lang, c) == Some(names::Native::Some)) => {
                self.expr(arg)
            }
            ExprKind::Global { module, name, .. }
                if module == self.module && self.hoisted_somes.contains_key(name) =>
            {
                let payload = self.hoisted_somes[name].clone();
                self.expr(&payload)
            }
            ExprKind::Local(l) if passthrough == Some(l.as_str()) => self.leaf(&names::ident(l)),
            _ => unreachable!("verified by ends_in_option"),
        }
    }

    pub(super) fn emit_unboxed_option_match(
        &mut self,
        local: &str,
        arms: &[Arm],
        passthrough: Option<&str>,
    ) -> Option<Js<'d>> {
        let a = self.a;
        let js_local = names::ident(local);
        if !self.unboxed_options.contains(&js_local) {
            return None;
        }
        let [arm_a, arm_b] = arms else {
            return None;
        };
        if arm_a.guard.is_some() || arm_b.guard.is_some() {
            return None;
        }
        let is_none = |p: &Pat| matches!(p, Pat::Con(c, args) if args.is_empty() && names::native(self.options.lang, c) == Some(names::Native::None));
        let (none_body, some_pat, some_body) = if is_none(&arm_a.pat) {
            (&arm_a.body, &arm_b.pat, &arm_b.body)
        } else if is_none(&arm_b.pat) {
            (&arm_b.body, &arm_a.pat, &arm_a.body)
        } else {
            return None;
        };
        let (mut ns, nv) = self.block(|g| g.emit_unboxed_option_expr(none_body, passthrough));
        let (mut ss, sv) = self.block(|g| {
            if let Pat::Con(c, args) = some_pat
                && args.len() == 1
                && names::native(g.options.lang, c) == Some(names::Native::Some)
                && let Pat::Bind(bind) = &args[0]
            {
                let id = names::ident(bind);
                g.buf.push(g.constant(&id, g.leaf(&js_local)));
            }
            g.emit_unboxed_option_expr(some_body, passthrough)
        });
        if ns.is_empty() && ss.is_empty() {
            let doc = docvec![
                a,
                "(",
                a.alloc_str(&js_local),
                " === null ? ",
                nv.at(a, Before::Other, After::Other),
                " : ",
                sv.at(a, Before::Delimiter, After::Delimiter),
                ")"
            ];
            return Some(Js::code(doc, Head::Paren, &[nv, sv]));
        }
        let r = self.temp();
        let decl = self.declare(&r);
        ns.push(self.assign(&r, nv));
        ss.push(self.assign(&r, sv));
        let then_b = block_js(a, &ns);
        let else_b = block_js(a, &ss);
        let doc = docvec![
            a,
            decl.doc,
            a.line(),
            "if (",
            a.alloc_str(&js_local),
            " === null) ",
            then_b.doc,
            " else ",
            else_b.doc
        ];
        self.buf
            .push(Stmt::new(doc, decl.flags | then_b.flags | else_b.flags));
        Some(self.leaf(&r))
    }
}
