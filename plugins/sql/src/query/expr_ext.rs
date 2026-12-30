//! Elaboration for extensible `Sql.Fn` calls (`$fn(a, b)`), `case ... end`,
//! correlated scalar subqueries, disjoint `$(e)` expression splices, and
//! `like` / `ilike`.

use flick_plugin::Span;

use super::expr::value;
use super::filters::target_tables;
use super::null::{Null, NullAtom};
use super::parse::{E, Query as ParseQuery};
use super::projection::placeholder_proxy;
use super::select::{condition, nested_query};
use super::text::{Piece, Sql};
use super::{At, CaptureRole, Cx, Known, Outer, Phase, Scope, Val, W};
use crate::dialect::Dialect;
use crate::table::MALFORMED;

/// Elaborate `$fn(a1, a2, ...)` (`Sql.Fn d n args ret`) with strict argument
/// nullability matching (no automatic NULL propagation) and dialect checking.
pub(super) fn fn_call(
    cx: &mut Cx,
    scope: &Scope,
    inner: Span,
    callee: Span,
    args: &[E],
    span: Span,
    phase: Phase,
) -> Val {
    let fn_k = cx.special_capture(
        CaptureRole::Fn,
        cx.block.text_of(callee).to_owned(),
        callee,
        inner,
    );
    cx.checks.push(W::At(Box::new(W::FnDialect(fn_k)), callee));
    let mut arg_sqls = Vec::with_capacity(args.len());
    let mut arg_ws = Vec::with_capacity(args.len());
    let mut bare = Vec::new();
    let mut expr_splices = Vec::new();
    let mut agg = false;
    for arg in args {
        let v = value(cx, scope, arg, phase);
        agg |= v.agg;
        bare.extend(v.bare.clone());
        expr_splices.extend(v.expr_splices.clone());
        // Strict argument nullability: plain `$x` keeps its exact Flick type
        // (`Option a` vs `a`); nullable SQL expressions wrap as `Option t`;
        // dynamic expressions project via `Sql.ValueOf n t`.
        let arg_w = match v.at {
            Some(At::Capture(k)) if cx.captures[k].role == CaptureRole::Value => {
                if cx.captures[k].guard.is_some() {
                    v.w
                } else {
                    W::At(Box::new(W::Raw(cx.capture_raw(k))), arg.span())
                }
            }
            _ => match &v.null {
                Null::NonNull => v.w,
                Null::Nullable => W::At(Box::new(W::Call("maybe", vec![v.w])), arg.span()),
                Null::Dynamic(_) => W::At(
                    Box::new(W::MaybeBy(v.null.clone(), Box::new(v.w))),
                    arg.span(),
                ),
            },
        };
        arg_sqls.push(v.sql);
        arg_ws.push(arg_w);
    }
    Val {
        sql: Sql(vec![Piece::FnCall {
            capture: fn_k,
            args: arg_sqls,
        }]),
        w: W::At(
            Box::new(W::FnCall {
                capture: fn_k,
                args: arg_ws,
            }),
            span,
        ),
        null: Null::Dynamic(vec![NullAtom::Fn(fn_k)]),
        agg,
        bare,
        expr_splices,
        form: None,
        at: None,
        known: Known::Unknown,
    }
}

/// Elaborate `case when c1 then e1 [when ...] [else e2] end`.
pub(super) fn case_expr(
    cx: &mut Cx,
    scope: &Scope,
    branches: &[(E, E)],
    else_: Option<&E>,
    phase: Phase,
) -> Val {
    let mut sql = Sql::text("(CASE");
    let mut w: Option<W> = None;
    let mut null = if else_.is_some() {
        Null::NonNull
    } else {
        Null::Nullable
    };
    let mut agg = false;
    let mut bare = Vec::new();
    let mut expr_splices = Vec::new();
    let mut known = Known::Unknown;
    let mut first_val: Option<Val> = None;
    for (cond_e, val_e) in branches {
        let c = condition(cx, scope, cond_e, phase);
        let v = value(cx, scope, val_e, phase);
        sql.push(" WHEN ");
        sql.append(c.sql);
        sql.push(" THEN ");
        sql.append(v.sql.clone());
        if cx.dialect == Dialect::Postgres
            && first_val.is_none()
            && v.form.is_none()
            && let Some(proxy) = placeholder_proxy(cx, v.at)
        {
            sql.0.push(Piece::ExtCast("pg_type_cast", proxy));
        }
        agg |= c.agg || v.agg;
        bare.extend(c.bare);
        bare.extend(v.bare.clone());
        expr_splices.extend(c.expr_splices);
        expr_splices.extend(v.expr_splices.clone());
        null = null.join(v.null.clone());
        if known == Known::Unknown {
            known = v.known.clone();
        }
        if let Some(prev) = &first_val {
            cx.adopt(prev, &v);
        } else {
            first_val = Some(v.clone());
        }
        w = Some(match w {
            None => v.w,
            Some(acc) => W::Call("either", vec![acc, v.w]),
        });
    }
    if let Some(else_e) = else_ {
        let v = value(cx, scope, else_e, phase);
        sql.push(" ELSE ");
        sql.append(v.sql.clone());
        agg |= v.agg;
        bare.extend(v.bare.clone());
        expr_splices.extend(v.expr_splices.clone());
        null = null.join(v.null.clone());
        if known == Known::Unknown {
            known = v.known.clone();
        }
        if let Some(prev) = &first_val {
            cx.adopt(prev, &v);
        }
        w = Some(match w {
            None => v.w,
            Some(acc) => W::Call("either", vec![acc, v.w]),
        });
    }
    sql.push(" END)");
    Val {
        sql,
        w: w.unwrap_or(W::Error),
        null,
        agg,
        bare,
        expr_splices,
        form: None,
        at: None,
        known,
    }
}

/// Elaborate a correlated single-column scalar subquery `(sql { ... })`.
pub(super) fn scalar_subquery(cx: &mut Cx, scope: &Scope, q: &ParseQuery) -> Val {
    cx.outer.push(Outer {
        scope: scope.clone(),
        bare: Vec::new(),
    });
    let sub = nested_query(cx, q);
    let outer = cx.outer.pop().expect("the scope pushed for this subquery");
    let Some(sub) = sub else {
        return Val::error();
    };
    if sub.is_write {
        cx.error(
            MALFORMED,
            q.span,
            "a scalar subquery must be a `from` query",
        );
        return Val::error();
    }
    let [only] = &sub.columns[..] else {
        cx.error(
            MALFORMED,
            q.span,
            "a scalar subquery must select exactly one column",
        );
        return Val::error();
    };
    let null = if sub.guaranteed_non_null_scalar {
        Null::NonNull
    } else {
        Null::Nullable
    };
    Val {
        sql: Sql::wrap("(", sub.sql, ")"),
        w: only.w.clone(),
        null,
        agg: false,
        bare: outer.bare,
        expr_splices: Vec::new(),
        form: only.form.clone(),
        at: None,
        known: only.known.clone(),
    }
}

/// Disjoint `$(e)` splice in expression position (`Sql.Expr` or plain value).
pub(super) fn splice_capture(cx: &mut Cx, scope: &Scope, inner: Span, span: Span) -> Val {
    // Keep lone literal captures like `$("x")` as simple static value placeholders.
    let raw_inner = cx.block.text_of(inner).trim();
    let inner_body = raw_inner
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .map_or(raw_inner, str::trim);
    let is_simple_lit =
        (inner_body.starts_with('"') && inner_body.ends_with('"') && inner_body.len() >= 2)
            || matches!(inner_body, "true" | "false")
            || inner_body
                .chars()
                .all(|c| c.is_ascii_digit() || c == '.' || c == '_');
    if is_simple_lit {
        let k = cx.reference(span, inner);
        let mut v = Val::plain(Sql::slot(cx.captures[k].slot), W::Capture(k));
        v.at = Some(At::Capture(k));
        return v;
    }
    // Inside `where_some $(opt), ...` keep guard sharing intact.
    let text = cx.block.text_of(span).to_owned();
    if cx.guards.iter().any(|&g| cx.captures[g].text == text) {
        let k = cx.reference(span, inner);
        let mut v = Val::plain(Sql::slot(cx.captures[k].slot), W::Capture(k));
        v.at = Some(At::Capture(k));
        return v;
    }
    let Some((provided, bound)) = target_tables(cx, scope, None, false) else {
        return Val::error();
    };
    let k = cx.splice_expr_capture(text.clone(), span, inner);
    let slot = cx.captures[k].slot;
    cx.checks.push(W::At(
        Box::new(W::SpliceExpr {
            provided,
            capture: k,
        }),
        span,
    ));
    Val {
        sql: Sql(vec![Piece::SpliceExpr {
            capture: k,
            slot,
            bound,
        }]),
        w: W::ExprBase(k),
        null: Null::Dynamic(vec![NullAtom::Expr(k)]),
        agg: false,
        bare: Vec::new(),
        expr_splices: vec![(text, k, span)],
        form: None,
        at: Some(At::Capture(k)),
        known: Known::Unknown,
    }
}

/// Elaborate `like` / `ilike` (both prefix and infix forms).
pub(super) fn like_expr(
    cx: &mut Cx,
    scope: &Scope,
    ilike: bool,
    lhs: &E,
    rhs: &E,
    span: Span,
    phase: Phase,
) -> Val {
    if ilike && cx.dialect == Dialect::Sqlite {
        cx.unsupported(span, "`ilike`");
        return Val::error();
    }
    let l = value(cx, scope, lhs, phase);
    let r = value(cx, scope, rhs, phase);
    cx.adopt(&l, &r);
    let mut bare = l.bare;
    bare.extend(r.bare);
    let mut expr_splices = l.expr_splices;
    expr_splices.extend(r.expr_splices);
    let kw = if ilike { " ILIKE " } else { " LIKE " };
    let mut sql = Sql::wrap("(", l.sql, kw);
    sql.append(r.sql);
    sql.push(")");
    Val {
        sql,
        w: W::ExtCall("text_match", vec![l.w, r.w]),
        null: l.null.join(r.null),
        agg: l.agg || r.agg,
        bare,
        expr_splices,
        form: None,
        at: None,
        known: Known::Kind("bool".into(), "Bool".into()),
    }
}
