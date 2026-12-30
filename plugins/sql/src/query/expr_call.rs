//! SQL function calls, nullability tests, subquery membership, and aggregates.

use flick_plugin::Span;

use super::expr::{FUNCTIONS, value};
use super::parse::{E, Tok};
use super::select;
use super::text::{Piece, Sql};
use super::{At, Cx, Form, Known, MISPLACED, NON_NULL, Outer, Phase, Scope, Val, W};
use crate::dialect::Dialect;
use crate::table::MALFORMED;

pub(super) fn aggregate_allowed(cx: &mut Cx, phase: Phase, span: Span) {
    if phase == Phase::Row {
        let message =
            "an aggregate is computed per group: use it in `select`, `having` or `order_by`";
        cx.error(MISPLACED, span, message);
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
        } else if let Some(At::Capture(k)) = v.at {
            cx.checks.push(W::At(
                Box::new(W::Call("nullable_value", vec![W::Raw(cx.capture_raw(k))])),
                arg.span(),
            ));
        } else if let Some(At::Param(i)) = v.at {
            cx.params[i].nullable = true;
        } else if !v.null {
            let what = cx.block.text_of(arg.span());
            let message = format!("`{what}` is `NonNull` and cannot be SQL `NULL`");
            cx.error(NON_NULL, arg.span(), message);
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
        null: false,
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
    let arity = match name.text.as_str() {
        "is_null" | "is_not_null" | "count" | "sum" | "avg" | "min" | "max" | "exists" => 1,
        "is_not_distinct_from" | "coalesce" | "is_in" | "in_list" => 2,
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
        "is_not_distinct_from" | "coalesce" => {
            let a = value(cx, scope, &args[0], phase);
            let b = value(cx, scope, &args[1], phase);
            cx.adopt(&a, &b);
            let mut bare = a.bare.clone();
            bare.extend(b.bare.clone());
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
                    null: a.null && b.null,
                    agg,
                    bare,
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
                    null: false,
                    agg,
                    bare,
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
            null: true,
            agg: v.agg,
            bare: v.bare,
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
    let null = v.null || sub.columns.iter().any(|c| c.null);
    let mut sql = Sql::wrap("(", v.sql, " IN (");
    sql.append(sub.sql);
    sql.push("))");
    Val {
        sql,
        w: W::Boolean(true),
        null,
        agg: v.agg,
        bare: v.bare,
        form: None,
        at: None,
        known: Known::Kind("bool".into(), "Bool".into()),
    }
}

/// `count`, `sum`, `avg`, `min`, `max`: `NULL` over no rows except
/// `count`; sums and averages cast to the type their result has.
fn aggregate(cx: &mut Cx, scope: &Scope, name: &str, arg: &E, span: Span, phase: Phase) -> Val {
    aggregate_allowed(cx, phase, span);
    let v = value(cx, scope, arg, Phase::Row);
    let upper = name.to_uppercase();
    let sql = Sql::wrap(&format!("{upper}("), v.sql, ")");
    let (sql, w, null, form, known) = match name {
        "count" => {
            let (counted, known) = cx.counted();
            (sql, W::Call(counted, vec![v.w]), false, None, known)
        }
        "min" | "max" => (sql, v.w, true, v.form, v.known),
        _ => {
            // a column without a codec says its type: SQL sums only numbers
            let known = match &v.known {
                Known::Kind(kind, base) => {
                    let Some(result) = numeric(name, kind) else {
                        let message = format!(
                            "`{name}` takes `Float`, `BigInt` or `BigDecimal`, not `{base}`"
                        );
                        cx.error(MALFORMED, arg.span(), message);
                        return Val::error();
                    };
                    Known::Kind(result.0.into(), result.1.into())
                }
                _ => Known::Unknown,
            };
            let proxy = cx.proxies;
            cx.proxies += 1;
            let mut sql = sql;
            let cast = if name == "sum" {
                "sum_cast"
            } else {
                "avg_cast"
            };
            sql.0.push(Piece::Cast(cast, proxy));
            (
                sql,
                W::Num(
                    if name == "sum" { "sum" } else { "avg" },
                    proxy,
                    Box::new(v.w),
                ),
                true,
                None,
                known,
            )
        }
    };
    Val {
        sql,
        w,
        null,
        agg: true,
        bare: Vec::new(),
        form,
        at: None,
        known,
    }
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
