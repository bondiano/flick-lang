//! Release-mode constructor inlining and built-in/primitive call dispatch:
//! tagged constructor object literals, primitive `Ord`/`Hash`/`Show`/`Eq` calls,
//! `Int`/`Float`/`Option`/`List` helpers, and fused `List.range` loops.

use flick_pretty::docvec;

use super::call::{list_range_call, pure_call_parts, uncurriable_lambda};
use super::call_compare::{
    is_prim_eq, is_prim_hash, is_string_hash, prim_ord_kind, prim_show_kind,
};
use super::doc::{After, Before, Head, Js, call, object};
use super::{Gen, names};
use crate::ir::{Expr, ExprKind, Stage};
use flick_ir::{Dict, Lang, Rep};

impl<'d> Gen<'_, 'd> {
    /// Release: a tagged constructor applied to all its fields, as the
    /// object it builds, `{ _tag: "Rect#…", _0: 3, _1: 4 }`.
    pub(super) fn constructed(&mut self, e: &Expr) -> Option<Js<'d>> {
        if !self.options.release {
            return None;
        }
        let mut args = Vec::new();
        let mut head = e;
        while let ExprKind::App {
            func,
            arg,
            stage: Stage::Pure,
            arg_first: false,
        } = &head.kind
        {
            args.push(&**arg);
            head = func;
        }
        let ExprKind::Con(c) = &head.kind else {
            return None;
        };
        if c.rep != Rep::Tagged || args.len() != c.arity {
            return None;
        }
        if names::native(self.options.lang, c).is_some() {
            if !self.kernel || self.options.typescript() || args.len() != 1 {
                return None;
            }
            let (tag, field) = if self.options.lang.is(Lang::Some, &c.module, &c.name) {
                ("\"Some\"", "value")
            } else if self.options.lang.is(Lang::Ok, &c.module, &c.name) {
                ("\"Success\"", "success")
            } else if self.options.lang.is(Lang::Err, &c.module, &c.name) {
                ("\"Failure\"", "failure")
            } else {
                return None;
            };
            let v = self.expr(args[0]);
            let a = self.a;
            let entries = vec![
                docvec![a, "_tag: ", tag],
                docvec![a, field, ": ", v.at(a, Before::Delimiter, After::Delimiter)],
            ];
            return Some(object(a, &entries, &[v]).marked_by(a, mark!(self, e.span)));
        }
        args.reverse();
        let js = self.ordered(&args);
        let package = self.options.package(&c.module);
        let tag = self.string(&names::tag(c, package));
        let a = self.a;
        let mut entries = vec![docvec![a, "_tag: ", tag.doc]];
        entries.extend(js.iter().enumerate().map(|(i, v)| {
            docvec![
                a,
                "_",
                i,
                ": ",
                v.at(a, Before::Delimiter, After::Delimiter)
            ]
        }));
        let object = object(a, &entries, &js);
        let object = if self.options.typescript() {
            Js::code(
                docvec![
                    a,
                    object.at(a, Before::Delimiter, After::Delimiter),
                    " as any"
                ],
                Head::Brace,
                &[object],
            )
            .in_parens()
        } else {
            object
        };
        Some(object.marked_by(a, mark!(self, e.span)))
    }

    /// Release (#1071): lowers `List.sort` / `List.sort_by` at a primitive `Ord`
    /// comparator to a numeric-comparator runtime sort, lowers direct calls
    /// to primitive `Ord.compare`, `Hash.hash`, `Show.show`, `Int.to_float`,
    /// `Float.{abs,floor,ceil,round,trunc}`, `Option.all`, `Option.with_default`,
    /// `.length`, and fused `List.{map,fold_left} ... (List.range ...)`.
    pub(super) fn primitive_sort_or_method(&mut self, e: &Expr) -> Option<Js<'d>> {
        if !self.options.release {
            return None;
        }
        let (head, args, piped) = pure_call_parts(e, self.options.lang)?;
        let out = match (&head.kind, args.as_slice()) {
            // `List.sort [Ord Prim] xs`
            (ExprKind::Dicts(inner, ds), [xs])
                if ds.len() == 1
                    && matches!(
                        &inner.kind,
                        ExprKind::Global { module, name, .. }
                            if matches!(module.as_str(), "List.Core" | "List") && name == "sort"
                    ) =>
            {
                let kind = prim_ord_kind(&ds[0], self.options.lang)?;
                let xs = self.expr(xs);
                let sort = self.rt(kind.list_sort_helper());
                call(self.a, sort, &[xs])
            }
            // `List.contains [Eq Prim] x xs` -> `xs.includes(x)` (SameValueZero)
            (ExprKind::Dicts(inner, ds), [x, xs])
                if !self.options.typescript()
                    && ds.len() == 1
                    && matches!(
                        &inner.kind,
                        ExprKind::Global { module, name, .. }
                            if matches!(module.as_str(), "List.Core" | "List")
                                && name == "contains"
                    )
                    && is_prim_eq(&ds[0], self.options.lang) =>
            {
                let (x, xs) = if piped {
                    let v = self.ordered(&[xs, x]);
                    (v[1], v[0])
                } else {
                    let v = self.ordered_spilled(&[x, xs]);
                    (v[0], v[1])
                };
                let includes = self.field(xs, "includes");
                call(self.a, includes, &[x])
            }
            (ExprKind::Global { module, name, .. }, args) => {
                self.primitive_global_call(module, name, args, piped)?
            }
            // Direct `compare a b` of a primitive `Ord`
            (ExprKind::Method { dict, name, .. }, [lhs, rhs]) if !piped && name == "compare" => {
                let kind = prim_ord_kind(dict, self.options.lang)?;
                self.emit_prim_compare(kind, lhs, rhs)
            }
            // Direct `hash x` of a primitive `Hash`
            (ExprKind::Method { dict, name, .. }, [x])
                if name == "hash" && is_prim_hash(dict, self.options.lang) =>
            {
                let x = self.expr(x);
                let hash = if self.kernel && is_string_hash(dict, self.options.lang) {
                    self.rt_only("hashString")
                } else {
                    self.rt("hash")
                };
                call(self.a, hash, &[x])
            }
            // Direct `show x` of primitive `Int`/`Bool`/`BigInt` when `Instances` exposes direct methods
            (ExprKind::Method { dict, name, .. }, [x]) if name == "show" => {
                let kind = prim_show_kind(dict, self.options.lang)?;
                let Dict::Instance {
                    module, name: inst, ..
                } = dict
                else {
                    return None;
                };
                if !self.options.is_direct(module, inst, "show") {
                    return None;
                }
                self.emit_prim_show(kind, x)
            }
            _ => return None,
        };
        Some(out.marked_by(self.a, mark!(self, e.span)))
    }

    fn primitive_global_call(
        &mut self,
        module: &str,
        name: &str,
        args: &[&Expr],
        piped: bool,
    ) -> Option<Js<'d>> {
        if let Some(loop_js) = self.inline_list_or_option_loop(module, name, args, piped) {
            return Some(loop_js);
        }
        match args {
            // `List.sort_by compare xs` or `List.sort_by (fun a b -> ...) xs`
            [cmp, xs] if !piped && matches!(module, "List.Core" | "List") && name == "sort_by" => {
                self.emit_list_sort_by(cmp, xs)
            }
            // `Option.all xs` -> single-pass runtime `optionAll`
            [xs] if name == "all" && self.is_lang_module(Lang::OptionBind, module) => {
                let xs = self.expr(xs);
                let helper = self.rt("optionAll");
                Some(call(self.a, helper, &[xs]))
            }
            // `Option.with_default fallback value`
            [fb, val]
                if name == "with_default" && self.is_lang_module(Lang::OptionBind, module) =>
            {
                Some(self.emit_with_default(fb, val, piped))
            }
            // `Option.is_some` / `Option.is_none`
            [o] if self.kernel
                && matches!(name, "is_some" | "is_none")
                && self.is_lang_module(Lang::OptionBind, module) =>
            {
                let unboxed = matches!(&o.kind, ExprKind::Local(l) if self.unboxed_options.contains(&names::ident(l)));
                let o = self.expr(o);
                let a = self.a;
                let doc = if unboxed {
                    let op = if name == "is_some" {
                        " !== null)"
                    } else {
                        " === null)"
                    };
                    docvec![a, "(", o.at(a, Before::Other, After::Other), op]
                } else {
                    let tag = if name == "is_some" {
                        "\"Some\""
                    } else {
                        "\"None\""
                    };
                    docvec![
                        a,
                        "(",
                        o.at(a, Before::Other, After::Other),
                        "._tag === ",
                        tag,
                        ")"
                    ]
                };
                Some(Js::code(doc, Head::Paren, &[o]))
            }
            // `Int.max` / `Int.min`
            [lhs, rhs] if self.kernel && module == "Int" && matches!(name, "max" | "min") => {
                Some(self.emit_int_minmax(lhs, rhs, name == "max", piped))
            }
            // `String.length s` / `List.Core.length xs` -> `.length` in rt release builds
            [x] if self.kernel
                && name == "length"
                && (module == "String" || matches!(module, "List.Core" | "List")) =>
            {
                let x = self.expr(x);
                Some(self.field(x, "length"))
            }
            // `List.map f (List.range a b)` -> single-pass `$rt_listMapRange(f, a, b)`
            [f, xs]
                if matches!(module, "List.Core" | "List")
                    && matches!(name, "map" | "map_pure")
                    && list_range_call(xs, self.options.lang).is_some() =>
            {
                let (from, until, range_piped) = list_range_call(xs, self.options.lang)?;
                Some(self.emit_list_map_range(f, from, until, piped, range_piped))
            }
            // `List.fold_left (fun acc i -> ...) init (List.range a b)` -> `$rt_listFoldRange`
            [f, init, xs]
                if matches!(module, "List.Core" | "List")
                    && matches!(name, "fold_left" | "fold_left_pure")
                    && list_range_call(xs, self.options.lang).is_some() =>
            {
                let (from, until, range_piped) = list_range_call(xs, self.options.lang)?;
                self.emit_list_fold_range(f, init, from, until, piped, range_piped)
            }
            // `Int.to_float x` -> `x` (Int is already a JS number)
            [x] if module == "Int" && name == "to_float" => Some(self.expr(x)),
            // `Float.{abs,floor,ceil,round,trunc} x` -> `Math.<op>(x)`
            [x] if self.is_lang_module(Lang::FloatInfinity, module)
                && matches!(name, "abs" | "floor" | "ceil" | "round" | "trunc") =>
            {
                let x = self.expr(x);
                let math = self.js_global("Math");
                let callee = self.leaf(&format!("{math}.{name}"));
                Some(call(self.a, callee, &[x]))
            }
            _ => self.codec_json_call(module, name, args, piped),
        }
    }

    fn emit_int_minmax(&mut self, lhs: &Expr, rhs: &Expr, is_max: bool, piped: bool) -> Js<'d> {
        let js = if piped {
            let v = self.ordered_spilled(&[rhs, lhs]);
            (v[1], v[0])
        } else {
            let v = self.ordered(&[lhs, rhs]);
            (v[0], v[1])
        };
        let l = self.spill(js.0);
        let r = self.spill(js.1);
        let op = if is_max { " >= " } else { " <= " };
        let a = self.a;
        let doc = docvec![
            a,
            "(",
            l.at(a, Before::Other, After::Other),
            op,
            r.at(a, Before::Other, After::Other),
            " ? ",
            l.at(a, Before::Other, After::Other),
            " : ",
            r.at(a, Before::Other, After::Other),
            ")"
        ];
        Js::code(doc, Head::Paren, &[l, r])
    }

    pub(super) fn is_lang_module(&self, role: Lang, module: &str) -> bool {
        self.options
            .lang
            .get(role)
            .is_some_and(|(m, _)| m == module)
    }

    fn emit_list_map_range(
        &mut self,
        f: &Expr,
        from: &Expr,
        until: &Expr,
        outer_piped: bool,
        range_piped: bool,
    ) -> Js<'d> {
        let (f_js, from_js, until_js) = match (outer_piped, range_piped) {
            (false, false) => {
                let v = self.ordered(&[f, from, until]);
                (v[0], v[1], v[2])
            }
            (false, true) => {
                let v = self.ordered(&[f, until, from]);
                let f_js = self.spill(v[0]);
                let until_js = self.spill(v[1]);
                let from_js = self.spill(v[2]);
                (f_js, from_js, until_js)
            }
            (true, false) => {
                let v = self.ordered(&[from, until, f]);
                let from_js = self.spill(v[0]);
                let until_js = self.spill(v[1]);
                let f_js = self.spill(v[2]);
                (f_js, from_js, until_js)
            }
            (true, true) => {
                let v = self.ordered(&[until, from, f]);
                let until_js = self.spill(v[0]);
                let from_js = self.spill(v[1]);
                let f_js = self.spill(v[2]);
                (f_js, from_js, until_js)
            }
        };
        let helper = self.rt("listMapRange");
        call(self.a, helper, &[f_js, from_js, until_js])
    }

    fn emit_list_fold_range(
        &mut self,
        f: &Expr,
        init: &Expr,
        from: &Expr,
        until: &Expr,
        outer_piped: bool,
        range_piped: bool,
    ) -> Option<Js<'d>> {
        let (params, body) = uncurriable_lambda(f, 2)?;
        let f_js = self.lambda(&params, body, None, true);
        let (init_js, from_js, until_js) = match (outer_piped, range_piped) {
            (false, false) => {
                let v = self.ordered(&[init, from, until]);
                (v[0], v[1], v[2])
            }
            (false, true) => {
                let v = self.ordered(&[init, until, from]);
                let init_js = self.spill(v[0]);
                let until_js = self.spill(v[1]);
                let from_js = self.spill(v[2]);
                (init_js, from_js, until_js)
            }
            (true, false) => {
                let v = self.ordered(&[from, until, init]);
                let from_js = self.spill(v[0]);
                let until_js = self.spill(v[1]);
                let init_js = self.spill(v[2]);
                (init_js, from_js, until_js)
            }
            (true, true) => {
                let v = self.ordered(&[until, from, init]);
                let until_js = self.spill(v[0]);
                let from_js = self.spill(v[1]);
                let init_js = self.spill(v[2]);
                (init_js, from_js, until_js)
            }
        };
        let helper = self.rt("listFoldRange");
        Some(call(self.a, helper, &[f_js, init_js, from_js, until_js]))
    }
}
