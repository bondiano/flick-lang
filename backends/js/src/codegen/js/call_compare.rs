//! Primitive `Ord`, `Eq`, `Hash`, and `Show` dictionary classification and
//! release-mode emission for `List.sort_by`, `Ord.compare`, and `Show.show`.

use std::mem;

use flick_pretty::docvec;

use super::call::uncurriable_lambda;
use super::doc::{After, Before, Head, Js, Stmt, block_js, call};
use super::{Gen, names};
use crate::codegen::Known;
use crate::ir::{Expr, ExprKind, Lit, Param, Pat, Stage};
use flick_ir::{Dict, Lang};

impl<'d> Gen<'_, 'd> {
    pub(super) fn emit_list_sort_by(&mut self, cmp: &Expr, xs: &Expr) -> Option<Js<'d>> {
        if let ExprKind::Method { dict, name: m, .. } = &cmp.kind
            && m == "compare"
            && let Some(kind) = prim_ord_kind(dict, self.options.lang)
        {
            let xs = self.expr(xs);
            let sort = self.rt(kind.list_sort_helper());
            return Some(call(self.a, sort, &[xs]));
        }
        let (params, body) = uncurriable_lambda(cmp, 2)?;
        let cmp_tree = parse_numeric_cmp(body, self.options.lang)?;
        let xs = self.expr(xs);
        let comparator = self.numeric_compare_lambda(&params, &cmp_tree);
        let sort = self.rt("listSortByNum");
        Some(call(self.a, sort, &[comparator, xs]))
    }

    pub(super) fn emit_prim_compare(&mut self, kind: PrimOrd, lhs: &Expr, rhs: &Expr) -> Js<'d> {
        let js = self.ordered(&[lhs, rhs]);
        let cmp = self.rt("compare");
        match kind {
            PrimOrd::Float => call(self.a, cmp, &js),
            PrimOrd::SafeInt | PrimOrd::Ordered => {
                let l = self.spill(js[0]);
                let r = self.spill(js[1]);
                let lt = self.rt("LT");
                let gt = self.rt("GT");
                let eq = self.rt("EQ");
                let a = self.a;
                let doc = docvec![
                    a,
                    "(",
                    l.at(a, Before::Other, After::Other),
                    " < ",
                    r.at(a, Before::Other, After::Other),
                    " ? ",
                    lt.at(a, Before::Other, After::Other),
                    " : ",
                    l.at(a, Before::Other, After::Other),
                    " > ",
                    r.at(a, Before::Other, After::Other),
                    " ? ",
                    gt.at(a, Before::Other, After::Other),
                    " : ",
                    eq.at(a, Before::Other, After::Other),
                    ")"
                ];
                Js::code(doc, Head::Paren, &[l, r, lt, gt, eq])
            }
        }
    }

    pub(super) fn emit_prim_show(&mut self, kind: PrimShow, x: &Expr) -> Js<'d> {
        let x = self.expr(x);
        let a = self.a;
        match kind {
            PrimShow::IntLike => {
                let string_fn = self.js_global("String");
                call(a, self.leaf(&string_fn), &[x])
            }
            PrimShow::Bool => {
                let doc = docvec![
                    a,
                    "(",
                    x.at(a, Before::Other, After::Other),
                    " ? \"true\" : \"false\")"
                ];
                Js::code(doc, Head::Paren, &[x])
            }
            PrimShow::BigInt => {
                let string_fn = self.js_global("String");
                let str_x = call(a, self.leaf(&string_fn), &[x]);
                let doc = docvec![
                    a,
                    "(",
                    str_x.at(a, Before::Other, After::Other),
                    " + \"n\")"
                ];
                Js::code(doc, Head::Paren, &[str_x])
            }
        }
    }

    fn numeric_compare_lambda(&mut self, params: &[Param], cmp: &NumericCmp<'_>) -> Js<'d> {
        let a = self.a;
        let saved = (
            mem::take(&mut self.buf),
            self.generator,
            self.sync,
            self.tail.take(),
        );
        self.generator = false;
        self.sync = false;
        let mut heads = Vec::with_capacity(2);
        let mut destructure = Vec::new();
        for (i, p) in params.iter().enumerate() {
            let name = match &p.pat {
                Pat::Bind(n) => names::ident(n),
                Pat::Wild | Pat::Lit(Lit::Unit) => {
                    if heads.iter().any(|h| h == "$_") {
                        format!("$_{i}")
                    } else {
                        "$_".to_owned()
                    }
                }
                pat => {
                    let t = self.temp();
                    destructure.push((pat.clone(), t.clone()));
                    t
                }
            };
            heads.push(name);
        }
        let (stmts, result) = self.block(|g| {
            for (pat, t) in &destructure {
                g.destructure(pat, t);
            }
            g.emit_numeric_cmp(cmp)
        });
        let body = if stmts.is_empty() {
            result
        } else {
            let mut all = stmts;
            all.push(Stmt::ret(a, None, result));
            block_js(a, &all)
        };
        let lambda = self.lambda_of(&heads.join(", "), body);
        (self.buf, self.generator, self.sync, self.tail) = saved;
        lambda
    }

    fn emit_numeric_cmp(&mut self, cmp: &NumericCmp<'_>) -> Js<'d> {
        let a = self.a;
        match cmp {
            NumericCmp::If(cond, then_cmp, else_cmp) => {
                let c = self.expr(cond);
                let (mut ts, tv) = self.block(|g| g.emit_numeric_cmp(then_cmp));
                let (mut fs, fv) = self.block(|g| g.emit_numeric_cmp(else_cmp));
                if ts.is_empty() && fs.is_empty() {
                    let doc = docvec![
                        a,
                        "(",
                        c.at(a, Before::Delimiter, After::Other),
                        " ? (",
                        tv.at(a, Before::Delimiter, After::Delimiter),
                        ") : (",
                        fv.at(a, Before::Delimiter, After::Delimiter),
                        "))"
                    ];
                    return Js::code(doc, Head::Paren, &[c, tv, fv]);
                }
                let r = self.temp();
                let declare = self.declare(&r);
                ts.push(self.assign(&r, tv));
                fs.push(self.assign(&r, fv));
                let then = block_js(a, &ts);
                let otherwise = block_js(a, &fs);
                let doc = docvec![
                    a,
                    declare.doc,
                    a.line(),
                    "if (",
                    c.at(a, Before::Delimiter, After::Delimiter),
                    ") ",
                    then.doc,
                    " else ",
                    otherwise.doc
                ];
                let flags = declare.flags | c.flags | then.flags | otherwise.flags;
                self.buf.push(Stmt::new(doc, flags));
                self.leaf(&r)
            }
            NumericCmp::Compare(kind, lhs, rhs) => {
                let js = self.ordered(&[lhs, rhs]);
                match kind {
                    PrimOrd::SafeInt => {
                        let doc = docvec![
                            a,
                            js[0].at(a, Before::Other, After::Other),
                            " - ",
                            js[1].at(a, Before::Other, After::Other)
                        ];
                        Js::code(doc, Head::Other, &js)
                    }
                    PrimOrd::Ordered => {
                        let l = self.spill(js[0]);
                        let r = self.spill(js[1]);
                        let doc = docvec![
                            a,
                            l.at(a, Before::Other, After::Other),
                            " < ",
                            r.at(a, Before::Other, After::Other),
                            " ? -1 : ",
                            l.at(a, Before::Other, After::Other),
                            " > ",
                            r.at(a, Before::Other, After::Other),
                            " ? 1 : 0"
                        ];
                        Js::code(doc, Head::Other, &[l, r])
                    }
                    PrimOrd::Float => {
                        let l = self.spill(js[0]);
                        let r = self.spill(js[1]);
                        let num = self.js_global("Number");
                        let doc = docvec![
                            a,
                            l.at(a, Before::Other, After::Other),
                            " < ",
                            r.at(a, Before::Other, After::Other),
                            " ? -1 : ",
                            l.at(a, Before::Other, After::Other),
                            " > ",
                            r.at(a, Before::Other, After::Other),
                            " ? 1 : ",
                            l.at(a, Before::Other, After::Other),
                            " === ",
                            r.at(a, Before::Other, After::Other),
                            " ? 0 : ",
                            a.alloc_str(&num),
                            ".isNaN(",
                            l.at(a, Before::Delimiter, After::Delimiter),
                            ") ? (",
                            a.alloc_str(&num),
                            ".isNaN(",
                            r.at(a, Before::Delimiter, After::Delimiter),
                            ") ? 0 : 1) : -1"
                        ];
                        Js::code(doc, Head::Other, &[l, r])
                    }
                }
            }
        }
    }
}

enum NumericCmp<'e> {
    Compare(PrimOrd, &'e Expr, &'e Expr),
    If(&'e Expr, Box<NumericCmp<'e>>, Box<NumericCmp<'e>>),
}

fn parse_numeric_cmp<'e>(body: &'e Expr, lang: &Known<'_>) -> Option<NumericCmp<'e>> {
    if let ExprKind::If(cond, then_br, else_br) = &body.kind {
        return Some(NumericCmp::If(
            cond,
            Box::new(parse_numeric_cmp(then_br, lang)?),
            Box::new(parse_numeric_cmp(else_br, lang)?),
        ));
    }
    let (kind, lhs, rhs) = primitive_compare_call(body, lang)?;
    Some(NumericCmp::Compare(kind, lhs, rhs))
}

#[derive(Clone, Copy)]
pub(super) enum PrimShow {
    IntLike,
    Bool,
    BigInt,
}

pub(super) fn prim_show_kind(dict: &Dict, lang: &Known<'_>) -> Option<PrimShow> {
    let Dict::Instance { module, name, args } = dict else {
        return None;
    };
    if !args.is_empty() || lang.get(Lang::Instances).is_none_or(|(m, _)| m != module) {
        return None;
    }
    let (class_name, type_name) = name.split_once(' ')?;
    if lang.get(Lang::Show).is_none_or(|(_, n)| n != class_name) {
        return None;
    }
    if [
        Lang::Int,
        Lang::Int8,
        Lang::Int16,
        Lang::UInt8,
        Lang::UInt16,
        Lang::UInt32,
    ]
    .into_iter()
    .any(|p| lang.get(p).is_some_and(|(_, n)| n == type_name))
    {
        return Some(PrimShow::IntLike);
    }
    if lang.get(Lang::Bool).is_some_and(|(_, n)| n == type_name) {
        return Some(PrimShow::Bool);
    }
    if lang.get(Lang::BigInt).is_some_and(|(_, n)| n == type_name) {
        return Some(PrimShow::BigInt);
    }
    None
}

#[derive(Clone, Copy)]
pub(super) enum PrimOrd {
    SafeInt,
    Float,
    Ordered,
}

impl PrimOrd {
    pub(super) const fn list_sort_helper(self) -> &'static str {
        match self {
            Self::SafeInt => "listSortInt",
            Self::Float => "listSortFloat",
            Self::Ordered => "listSortOrd",
        }
    }
}

pub(super) fn prim_ord_kind(dict: &Dict, lang: &Known<'_>) -> Option<PrimOrd> {
    let Dict::Instance { module, name, args } = dict else {
        return None;
    };
    if !args.is_empty() || lang.get(Lang::Instances).is_none_or(|(m, _)| m != module) {
        return None;
    }
    let (class_name, type_name) = name.split_once(' ')?;
    if lang.get(Lang::Ord).is_none_or(|(_, n)| n != class_name) {
        return None;
    }
    let safe_ints = [
        Lang::Int,
        Lang::Int8,
        Lang::Int16,
        Lang::UInt8,
        Lang::UInt16,
        Lang::UInt32,
    ];
    if safe_ints
        .into_iter()
        .any(|p| lang.get(p).is_some_and(|(_, n)| n == type_name))
    {
        return Some(PrimOrd::SafeInt);
    }
    if [Lang::Float, Lang::Float32]
        .into_iter()
        .any(|p| lang.get(p).is_some_and(|(_, n)| n == type_name))
    {
        return Some(PrimOrd::Float);
    }
    if [
        Lang::Int64,
        Lang::UInt64,
        Lang::BigInt,
        Lang::String,
        Lang::Bool,
    ]
    .into_iter()
    .any(|p| lang.get(p).is_some_and(|(_, n)| n == type_name))
    {
        return Some(PrimOrd::Ordered);
    }
    None
}

pub(super) fn is_string_hash(dict: &Dict, lang: &Known<'_>) -> bool {
    let Dict::Instance { module, name, args } = dict else {
        return false;
    };
    if !args.is_empty() || lang.get(Lang::Instances).is_none_or(|(m, _)| m != module) {
        return false;
    }
    let Some((class_name, type_name)) = name.split_once(' ') else {
        return false;
    };
    lang.get(Lang::Hash).is_some_and(|(_, n)| n == class_name)
        && lang.get(Lang::String).is_some_and(|(_, n)| n == type_name)
}

pub(super) fn is_prim_eq(dict: &Dict, lang: &Known<'_>) -> bool {
    is_prim_class_dict(dict, lang, Lang::Eq)
}

pub(super) fn is_prim_hash(dict: &Dict, lang: &Known<'_>) -> bool {
    is_prim_class_dict(dict, lang, Lang::Hash)
}

fn is_prim_class_dict(dict: &Dict, lang: &Known<'_>, class: Lang) -> bool {
    let Dict::Instance { module, name, args } = dict else {
        return false;
    };
    if !args.is_empty() || lang.get(Lang::Instances).is_none_or(|(m, _)| m != module) {
        return false;
    }
    let Some((class_name, type_name)) = name.split_once(' ') else {
        return false;
    };
    if lang.get(class).is_none_or(|(_, n)| n != class_name) {
        return false;
    }
    [
        Lang::Int,
        Lang::Int8,
        Lang::Int16,
        Lang::Int64,
        Lang::UInt8,
        Lang::UInt16,
        Lang::UInt32,
        Lang::UInt64,
        Lang::Float,
        Lang::Float32,
        Lang::BigInt,
        Lang::String,
        Lang::Bool,
    ]
    .into_iter()
    .any(|p| lang.get(p).is_some_and(|(_, n)| n == type_name))
}

fn primitive_compare_call<'e>(
    body: &'e Expr,
    lang: &Known<'_>,
) -> Option<(PrimOrd, &'e Expr, &'e Expr)> {
    let ExprKind::App {
        func,
        arg: rhs,
        stage: Stage::Pure,
        arg_first: false,
    } = &body.kind
    else {
        return None;
    };
    let ExprKind::App {
        func: method,
        arg: lhs,
        stage: Stage::Pure,
        arg_first: false,
    } = &func.kind
    else {
        return None;
    };
    let ExprKind::Method { dict, name, .. } = &method.kind else {
        return None;
    };
    if name != "compare" {
        return None;
    }
    let kind = prim_ord_kind(dict, lang)?;
    Some((kind, lhs, rhs))
}
