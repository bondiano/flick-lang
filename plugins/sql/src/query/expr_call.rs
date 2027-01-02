//! SQL function calls, nullability tests, subquery membership, and aggregates.

use flick_plugin::Span;

use super::expr::{FUNCTIONS, value};
use super::expr_ext::like_expr;
use super::null::Null;
use super::parse::{E, Tok};
use super::select;
use super::text::{Piece, Sql};
use super::window::is_window_only_fn;
use super::{At, CaptureRole, Cx, Form, Known, MISPLACED, NON_NULL, Outer, Phase, Scope, Val, W};
use crate::dialect::Dialect;
use crate::table::MALFORMED;

pub(super) fn aggregate_allowed(cx: &mut Cx, phase: Phase, span: Span) {
    if phase == Phase::Row {
        let message =
            "an aggregate is computed per group: use it in `select`, `having` or `order_by`";
        cx.error(MISPLACED, span, message);
    }
}

/// Whether `e` is a bare aggregate call (`count_all`, `count`, `sum`, `avg`, `min`, `max`).
pub(super) fn is_aggregate_expr(e: &E) -> bool {
    match unwrap_parens(e) {
        E::Path(words, _) => words.len() == 1 && words[0].text == "count_all",
        E::Apply(name, _, _) => matches!(
            name.text.as_str(),
            "count_all" | "count" | "sum" | "avg" | "min" | "max"
        ),
        _ => false,
    }
}

fn unwrap_parens(mut e: &E) -> &E {
    while let E::Paren(inner, _) = e {
        e = inner;
    }
    e
}

fn null_test(cx: &mut Cx, scope: &Scope, name: &str, arg: &E, phase: Phase) -> Val {
    let errors = cx.wrong.len();
    let v = value(cx, scope, arg, phase);
    if cx.wrong.len() == errors {
        let inner = unwrap_parens(arg);
        if let Some(Form::Poly { column }) = &v.form
            && matches!(inner, E::Path(..))
            && v.at.is_none()
        {
            cx.require_poly_nullable(column);
            cx.checks
                .push(W::At(Box::new(W::PolyNullable(column.clone())), arg.span()));
        } else if let Some(At::Capture(k)) = v.at
            && cx.captures[k].role == CaptureRole::Value
        {
            cx.checks.push(W::At(
                Box::new(W::Call("nullable_value", vec![W::Raw(cx.capture_raw(k))])),
                arg.span(),
            ));
        } else if let Some(At::Param(i)) = v.at {
            cx.params[i].nullable = true;
        } else {
            match &v.null {
                Null::Nullable => {}
                Null::Dynamic(_) => {
                    cx.checks.push(W::At(
                        Box::new(W::RequireNullable(v.null.clone())),
                        arg.span(),
                    ));
                }
                Null::NonNull => {
                    let what = cx.block.text_of(arg.span());
                    let message = format!("`{what}` is `NonNull` and cannot be SQL `NULL`");
                    cx.error(NON_NULL, arg.span(), message);
                }
            }
        }
    }
    let test = if name == "is_null" {
        " IS NULL)"
    } else {
        " IS NOT NULL)"
    };
    Val {
        sql: Sql::wrap("(", v.sql, test),
        w: W::Call("tested", vec![v.w]),
        null: Null::NonNull,
        form: None,
        at: None,
        known: Known::Kind("bool".into(), "Bool".into()),
        ..v
    }
}

pub(super) fn call(
    cx: &mut Cx,
    scope: &Scope,
    name: &Tok,
    args: &[E],
    span: Span,
    phase: Phase,
) -> Val {
    if is_window_only_fn(&name.text) {
        cx.error(
            MALFORMED,
            span,
            format!(
                "`{}` is a window function and requires an `over (…)` clause",
                name.text
            ),
        );
        return Val::error();
    }
    if name.text == "count_all" {
        if !matches!(args, [E::Unit(_)]) {
            cx.error(MALFORMED, span, "`count_all` takes no arguments or `()`");
            return Val::error();
        }
        aggregate_allowed(cx, phase, span);
        let (counted, known) = cx.counted();
        let mut v = Val::plain(Sql::text("COUNT(*)"), W::Call(counted, vec![W::Unit]));
        v.agg = true;
        v.known = known;
        return v;
    }
    let arity = match name.text.as_str() {
        "is_null" | "is_not_null" | "count" | "sum" | "avg" | "min" | "max" | "exists" => 1,
        "is_not_distinct_from" | "coalesce" | "is_in" | "in_list" | "like" | "ilike" => 2,
        _ => {
            let message = format!("`{}` is not a SQL function; known: {FUNCTIONS}", name.text);
            cx.error(MALFORMED, name.span, message);
            return Val::error();
        }
    };
    if args.len() != arity {
        let plural = if arity == 1 { "" } else { "s" };
        let message = format!("`{}` takes {arity} argument{plural}", name.text);
        cx.error(MALFORMED, span, message);
        return Val::error();
    }
    // PostgreSQL's casts give their results the types `Sql.Numeric` says
    if cx.dialect == Dialect::Sqlite && matches!(name.text.as_str(), "sum" | "avg") {
        cx.unsupported(name.span, &format!("`{}`", name.text));
        return Val::error();
    }
    match name.text.as_str() {
        "in_list" => super::list::membership(cx, scope, args, phase),
        "exists" | "is_in" => membership(cx, scope, name, args, phase),
        "is_null" | "is_not_null" => null_test(cx, scope, &name.text, &args[0], phase),
        "like" => like_expr(cx, scope, false, &args[0], &args[1], span, phase),
        "ilike" => like_expr(cx, scope, true, &args[0], &args[1], span, phase),
        "is_not_distinct_from" | "coalesce" => {
            let a = value(cx, scope, &args[0], phase);
            let b = value(cx, scope, &args[1], phase);
            cx.adopt(&a, &b);
            let mut bare = a.bare.clone();
            bare.extend(b.bare.clone());
            let mut expr_splices = a.expr_splices.clone();
            expr_splices.extend(b.expr_splices.clone());
            let agg = a.agg || b.agg;
            if name.text == "coalesce" {
                let known = if a.known == Known::Unknown {
                    b.known.clone()
                } else {
                    a.known.clone()
                };
                let mut sql = Sql::wrap("COALESCE(", a.sql, ", ");
                sql.append(b.sql);
                sql.push(")");
                Val {
                    sql,
                    w: W::Call("either", vec![a.w, b.w]),
                    null: a.null.meet(b.null),
                    agg,
                    bare,
                    expr_splices,
                    form: a.form.or(b.form),
                    at: None,
                    known,
                }
            } else {
                let mut sql = Sql::wrap("(", a.sql, " IS NOT DISTINCT FROM ");
                sql.append(b.sql);
                sql.push(")");
                Val {
                    sql,
                    w: W::Call("equal", vec![a.w, b.w]),
                    null: Null::NonNull,
                    agg,
                    bare,
                    expr_splices,
                    form: None,
                    at: None,
                    known: Known::Kind("bool".into(), "Bool".into()),
                }
            }
        }
        _ => aggregate(cx, scope, &name.text, &args[0], span, phase),
    }
}

/// A template of the program as a subquery, `$(e)` of a
/// `Sql.Template d {} r`: its placeholder, which the runtime replaces with
/// the template's text and values, and the term of its row, whose type
/// `check` reads at the capture.
fn template(cx: &mut Cx, e: &E) -> Option<(Sql, W)> {
    let e = match e {
        E::Paren(inner, _) => inner,
        other => other,
    };
    let E::Capture { inner, span } = e else {
        return None;
    };
    // the runtimes renumber the `$n` of a spliced template only
    if cx.dialect == Dialect::Sqlite {
        cx.unsupported(*span, "a template used as a subquery");
        return Some((Sql::default(), W::Error));
    }
    let text = cx.block.text_of(*span).to_owned();
    let k = cx.template(text, *span, *inner);
    let row = W::Call("subquery", vec![W::Raw(format!("c{k}"))]);
    let row = W::At(Box::new(W::Fact(Box::new(row), *span)), *span);
    Some((Sql::slot(cx.captures[k].slot), W::Call("tested", vec![row])))
}

/// Only an inline `exists` can reference aliases of the enclosing query.
fn membership(cx: &mut Cx, scope: &Scope, word: &Tok, args: &[E], phase: Phase) -> Val {
    let name = word.text.as_str();
    if name == "exists" {
        if let Some((sql, row)) = template(cx, &args[0]) {
            cx.checks.push(row);
            let mut v = Val::plain(Sql::wrap("EXISTS (", sql, ")"), W::Boolean(true));
            v.known = Known::Kind("bool".into(), "Bool".into());
            return v;
        }
        cx.outer.push(Outer {
            scope: scope.clone(),
            bare: Vec::new(),
        });
        let sub = select::nested(cx, &args[0]);
        let outer = cx.outer.pop().expect("the scope pushed for this exists");
        let Some(sub) = sub else {
            return Val::error();
        };
        // EXISTS discards its row, but the selected expressions must still typecheck.
        for column in sub.columns {
            cx.checks.push(W::Call("tested", vec![column.w]));
        }
        let mut v = Val::plain(Sql::wrap("EXISTS (", sub.sql, ")"), W::Boolean(true));
        v.bare = outer.bare;
        v.known = Known::Kind("bool".into(), "Bool".into());
        return v;
    }
    let v = value(cx, scope, &args[0], phase);
    if let Some((sql, row)) = template(cx, &args[1]) {
        cx.checks.push(row);
        // the value's type, at the word, for `check` to compare with the row's
        let fact = W::Fact(Box::new(v.w.clone()), word.span);
        cx.checks.push(W::Call("tested", vec![fact]));
        let mut text = Sql::wrap("(", v.sql, " IN (");
        text.append(sql);
        text.push("))");
        return Val {
            sql: text,
            w: W::Boolean(true),
            // the template's column may be `NULL`
            null: Null::Nullable,
            agg: v.agg,
            bare: v.bare,
            expr_splices: v.expr_splices,
            form: None,
            at: None,
            known: Known::Kind("bool".into(), "Bool".into()),
        };
    }
    let Some(sub) = select::subquery(cx, &args[1]) else {
        return Val::error();
    };
    if let [only] = &sub.columns[..] {
        cx.checks
            .push(W::Call("equal", vec![v.w.clone(), only.w.clone()]));
    } else {
        let message = "the subquery of `is_in` selects exactly one result";
        cx.error(MALFORMED, args[1].span(), message);
    }
    let null = sub
        .columns
        .iter()
        .fold(v.null, |acc, c| acc.join(c.null.clone()));
    let mut sql = Sql::wrap("(", v.sql, " IN (");
    sql.append(sub.sql);
    sql.push("))");
    Val {
        sql,
        w: W::Boolean(true),
        null,
        agg: v.agg,
        bare: v.bare,
        expr_splices: v.expr_splices,
        form: None,
        at: None,
        known: Known::Kind("bool".into(), "Bool".into()),
    }
}

/// `count`, `sum`, `avg`, `min`, `max`: `NULL` over no rows except
/// `count`; sums and averages cast to the type their result has.
fn aggregate(cx: &mut Cx, scope: &Scope, name: &str, arg: &E, span: Span, phase: Phase) -> Val {
    aggregate_allowed(cx, phase, span);
    let (mut val, cast) = aggregate_core(cx, scope, name, arg, span, Phase::Row, true);
    if let Some((method, proxy)) = cast {
        val.sql.0.push(Piece::Cast(method, proxy));
    }
    val
}

/// Shared aggregate elaboration returning `(Val, Option<(cast_method, proxy)>)`
/// so `filter (where …)` and `over (…)` can place SQL clauses before PG casts.
pub(super) fn aggregate_core(
    cx: &mut Cx,
    scope: &Scope,
    name: &str,
    arg: &E,
    span: Span,
    arg_phase: Phase,
    as_aggregate: bool,
) -> (Val, Option<(&'static str, usize)>) {
    if cx.dialect == Dialect::Sqlite && matches!(name, "sum" | "avg") {
        cx.unsupported(span, &format!("`{name}`"));
        return (Val::error(), None);
    }
    let v = value(cx, scope, arg, arg_phase);
    let upper = name.to_uppercase();
    let sql = Sql::wrap(&format!("{upper}("), v.sql, ")");
    let bare = if as_aggregate { Vec::new() } else { v.bare };
    let expr_splices = if as_aggregate {
        Vec::new()
    } else {
        v.expr_splices
    };
    let (w, null, form, known, cast) = match name {
        "count" => {
            let (counted, known) = cx.counted();
            (
                W::Call(counted, vec![v.w]),
                Null::NonNull,
                None,
                known,
                None,
            )
        }
        "min" | "max" => (v.w, Null::Nullable, v.form, v.known, None),
        _ => {
            let known = match &v.known {
                Known::Kind(kind, flick_ty) => {
                    let Some(result) = numeric(name, kind) else {
                        let message = format!(
                            "`{name}` takes `Float`, `BigInt` or `BigDecimal`, not `{flick_ty}`"
                        );
                        cx.error(MALFORMED, arg.span(), message);
                        return (Val::error(), None);
                    };
                    Known::Kind(result.0.into(), result.1.into())
                }
                _ => Known::Unknown,
            };
            let proxy = cx.proxies;
            cx.proxies += 1;
            let cast_name = if name == "sum" {
                "sum_cast"
            } else {
                "avg_cast"
            };
            (
                W::Num(
                    if name == "sum" { "sum" } else { "avg" },
                    proxy,
                    Box::new(v.w),
                ),
                Null::Nullable,
                None,
                known,
                Some((cast_name, proxy)),
            )
        }
    };
    (
        Val {
            sql,
            w,
            null,
            agg: as_aggregate,
            bare,
            expr_splices,
            form,
            at: None,
            known,
        },
        cast,
    )
}

/// The runtime kind and type of `sum` or `avg` over values of `kind`.
fn numeric(name: &str, kind: &str) -> Option<(&'static str, &'static str)> {
    Some(match (name, kind) {
        (_, "int" | "number") => ("number", "Float"),
        ("sum", "bigint") => ("bigint", "BigInt"),
        (_, "bigint" | "numeric") => ("numeric", "BigDecimal"),
        _ => return None,
    })
}
