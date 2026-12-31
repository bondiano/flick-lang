//! Direct bounds-checked `match` lowering for `List.get`, `String.code_at` and
//! `Local.Array.get_option` in JS release builds.

use flick_ir::Lit;
use flick_pretty::docvec;

use super::Gen;
use super::call::pure_call_parts;
use super::doc::{After, Before, Head, Js, Stmt, block_js};
use super::names;
use crate::codegen::Known;
use crate::ir::{Arm, Expr, ExprKind, Pat};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Indexed {
    List,
    StringCode,
    /// Its elements change: a read stays before every later write.
    Array,
}

/// A read of the element `idx` of `src`, if it has one.
#[derive(Clone, Copy)]
pub(super) struct DirectGet<'e> {
    pub(super) of: Indexed,
    pub(super) idx: &'e Expr,
    pub(super) src: &'e Expr,
    /// Whether `src` is evaluated before `idx`.
    pub(super) src_first: bool,
}

pub(super) fn direct_get_call<'e>(e: &'e Expr, lang: &Known<'_>) -> Option<DirectGet<'e>> {
    if let (head, spine) = e.spine()
        && let (ExprKind::Global { module, name, .. }, [(src, _), (idx, _)]) =
            (&head.kind, spine.as_slice())
        && module == "Local.Array"
        && name == "get_option"
        && lang.builtin(module)
    {
        return Some(DirectGet {
            of: Indexed::Array,
            idx,
            src,
            src_first: true,
        });
    }
    let (head, args, src_first) = pure_call_parts(e, lang)?;
    let (ExprKind::Global { module, name, .. }, [idx, src]) = (&head.kind, args.as_slice()) else {
        return None;
    };
    let of = match (module.as_str(), name.as_str()) {
        ("List.Core" | "List", "at") => Indexed::List,
        ("String", "char_code_at") => Indexed::StringCode,
        _ => return None,
    };
    Some(DirectGet {
        of,
        idx,
        src,
        src_first,
    })
}

impl<'d> Gen<'_, 'd> {
    fn eval_direct_get_parts(&mut self, get: DirectGet<'_>) -> (Js<'d>, Js<'d>, bool) {
        let (idx_js, src_js) = if get.src_first {
            let v = self.ordered_spilled(&[get.src, get.idx]);
            (v[1], v[0])
        } else {
            let v = self.ordered(&[get.idx, get.src]);
            (v[0], v[1])
        };
        let i = self.spill(idx_js);
        let s = self.spill(src_js);
        (i, s, get.of == Indexed::StringCode)
    }

    fn direct_get_cond_and_read(&self, i: Js<'d>, s: Js<'d>, is_string: bool) -> (Js<'d>, Js<'d>) {
        let a = self.a;
        let cond_doc = docvec![
            a,
            i.at(a, Before::Other, After::Other),
            " >= 0 && ",
            i.at(a, Before::Other, After::Other),
            " < ",
            s.at(a, Before::Other, After::Other),
            ".length"
        ];
        let cond = Js::code(cond_doc, Head::Other, &[i, s]);
        let read_doc = if is_string {
            docvec![
                a,
                s.at(a, Before::Other, After::Other),
                ".charCodeAt(",
                i.at(a, Before::Delimiter, After::Delimiter),
                ")"
            ]
        } else {
            docvec![
                a,
                s.at(a, Before::Other, After::Other),
                "[",
                i.at(a, Before::Delimiter, After::Delimiter),
                "]"
            ]
        };
        let read = Js::code(read_doc, Head::Other, &[i, s]);
        (cond, read)
    }

    fn bind_direct_get_pat(&mut self, pat: &Pat, read: Js<'d>) {
        match pat {
            Pat::Wild | Pat::Lit(Lit::Unit) => {}
            Pat::Bind(name) => {
                let ident = names::ident(name);
                self.buf.push(self.constant(&ident, read));
            }
            _ => {
                let t = self.temp();
                self.buf.push(self.constant(&t, read));
                self.destructure(pat, &t);
            }
        }
    }

    pub(super) fn match_direct_get_expr(
        &mut self,
        scrutinee: &Expr,
        arms: &[Arm],
        into: Option<&str>,
    ) -> Option<Js<'d>> {
        if !self.optimize_body() {
            return None;
        }
        let get = direct_get_call(scrutinee, self.options.lang)?;
        let (some_pat, some_body, none_body) = extract_some_none_arms(arms, self.options.lang)?;
        let (i, s, is_string) = self.eval_direct_get_parts(get);
        let (cond, read) = self.direct_get_cond_and_read(i, s, is_string);
        let (mut ts, tv) = self.block(|g| {
            g.bind_direct_get_pat(some_pat, read);
            g.expr(some_body)
        });
        let (mut fs, fv) = self.block(|g| g.expr(none_body));
        let a = self.a;
        if ts.is_empty() && fs.is_empty() {
            let doc = docvec![
                a,
                cond.at(a, Before::Delimiter, After::Other),
                " ? ",
                tv.at(a, Before::Other, After::Other),
                " : ",
                fv.at(a, Before::Delimiter, After::Delimiter)
            ];
            return Some(cond.starting(doc, &[cond, tv, fv]).in_parens());
        }
        let r = into.map_or_else(|| self.temp(), str::to_owned);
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
            cond.at(a, Before::Delimiter, After::Delimiter),
            ") ",
            then.doc,
            " else ",
            otherwise.doc
        ];
        let flags = declare.flags | cond.flags | then.flags | otherwise.flags;
        self.buf.push(Stmt::new(doc, flags));
        Some(self.leaf(&r))
    }

    pub(super) fn match_direct_get_tail(&mut self, scrutinee: &Expr, arms: &[Arm]) -> bool {
        if !self.optimize_body() {
            return false;
        }
        let Some(get) = direct_get_call(scrutinee, self.options.lang) else {
            return false;
        };
        let Some((some_pat, some_body, none_body)) =
            extract_some_none_arms(arms, self.options.lang)
        else {
            return false;
        };
        let (i, s, is_string) = self.eval_direct_get_parts(get);
        let (cond, read) = self.direct_get_cond_and_read(i, s, is_string);
        let (ts, ()) = self.block(|g| {
            g.bind_direct_get_pat(some_pat, read);
            g.tail_expr(some_body);
        });
        let (fs, ()) = self.block(|g| g.tail_expr(none_body));
        let stmt = self.if_else(cond, &ts, &fs);
        self.buf.push(stmt);
        true
    }

    pub(super) fn match_direct_get_discard(&mut self, scrutinee: &Expr, arms: &[Arm]) -> bool {
        if !self.optimize_body() {
            return false;
        }
        let Some(get) = direct_get_call(scrutinee, self.options.lang) else {
            return false;
        };
        let Some((some_pat, some_body, none_body)) =
            extract_some_none_arms(arms, self.options.lang)
        else {
            return false;
        };
        let (i, s, is_string) = self.eval_direct_get_parts(get);
        let (cond, read) = self.direct_get_cond_and_read(i, s, is_string);
        let (ts, ()) = self.block(|g| {
            g.bind_direct_get_pat(some_pat, read);
            g.discard(some_body);
        });
        let (fs, ()) = self.block(|g| g.discard(none_body));
        let stmt = if fs.is_empty() {
            self.if_then(cond, &ts)
        } else {
            self.if_else(cond, &ts, &fs)
        };
        self.buf.push(stmt);
        true
    }
}

/// Matches a 2-arm guardless `Option` match whose `Some` inner pattern is irrefutable.
fn extract_some_none_arms<'a>(
    arms: &'a [Arm],
    lang: &Known<'_>,
) -> Option<(&'a Pat, &'a Expr, &'a Expr)> {
    let [a, b] = arms else {
        return None;
    };
    if a.guard.is_some() || b.guard.is_some() {
        return None;
    }
    let is_none_or_wild = |pat: &Pat| match pat {
        Pat::Wild => true,
        Pat::Con(c, args) if args.is_empty() => names::native(lang, c) == Some(names::Native::None),
        _ => false,
    };
    let some_inner = |pat: &'a Pat| match pat {
        Pat::Con(c, args)
            if args.len() == 1
                && names::native(lang, c) == Some(names::Native::Some)
                && args[0].irrefutable() =>
        {
            Some(&args[0])
        }
        _ => None,
    };
    if let Some(inner) = some_inner(&a.pat)
        && is_none_or_wild(&b.pat)
    {
        return Some((inner, &a.body, &b.body));
    }
    if is_none_or_wild(&a.pat)
        && let Some(inner) = some_inner(&b.pat)
    {
        return Some((inner, &b.body, &a.body));
    }
    None
}
