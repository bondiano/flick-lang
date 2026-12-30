//! SQL expressions inside `sql { … }`, `sql scope { … }` and `sql order { … }`:
//! columns of the query's aliases (or the polymorphic alias of `sql scope on row`),
//! parameters, captures and literals as placeholders, comparisons in SQL's
//! three-valued logic, strict `is_null` / `is_not_null`, null-safe
//! `is_not_distinct_from`, `coalesce`, aggregates with their phase,
//! correlated `exists` and single-column `is_in` subqueries.

use flick_plugin::{Span, TokenKind};

use super::cte::{cte_column, cte_has_column};
use super::expr_call::{aggregate_allowed, call};
use super::expr_ext::{case_expr, fn_call, like_expr, scalar_subquery, splice_capture};
use super::null::Null;
use super::parse::{E, Op, Tok};
use super::text::{Piece, Sql, quote};
use super::window::{filter_expr, over_expr};
use super::{
    AMBIGUOUS, Alias, AliasSource, AliasSql, At, Cx, Form, Known, NO_COLUMN, NO_TABLE, Phase,
    Scope, Val, W,
};
use crate::table::MALFORMED;

pub(super) const FUNCTIONS: &str = "is_null, is_not_null, is_not_distinct_from, coalesce, like, \
                         ilike, count, count_all, sum, avg, min, max, exists, is_in, in_list, \
                         row_number, rank, dense_rank, lag, lead";

const NOT_SQL: &str =
    "this is not a SQL expression: use columns, parameters, literals, operators and SQL functions";

/// The value of `e`, where aggregates stand as `phase` says; its term
/// stands at `e`, where a type error of it is reported.
pub fn value(cx: &mut Cx, scope: &Scope, e: &E, phase: Phase) -> Val {
    let mut v = value_of(cx, scope, e, phase);
    v.w = W::At(Box::new(v.w), e.span());
    v
}

fn value_of(cx: &mut Cx, scope: &Scope, e: &E, phase: Phase) -> Val {
    match e {
        E::Paren(inner, _) => {
            let mut v = value(cx, scope, inner, phase);
            v.sql = Sql::wrap("(", v.sql, ")");
            v
        }
        E::Literal(t) => literal(cx, t),
        E::Unit(span) => {
            cx.error(
                MALFORMED,
                *span,
                "`()` belongs only after `count_all`, `row_number`, `rank`, `dense_rank`, or a 0-arg `$fn()`",
            );
            Val::error()
        }
        E::Capture { inner, span } => {
            if cx.block.text_of(*span).starts_with("$(") {
                return splice_capture(cx, scope, *inner, *span);
            }
            let k = cx.reference(*span, *inner);
            let mut v = Val::plain(Sql::slot(cx.captures[k].slot), W::Capture(k));
            v.at = Some(At::Capture(k));
            v
        }
        E::Path(words, span) => path(cx, scope, words, *span, phase),
        E::Binary(op, l, r, span) => match op {
            Op::Like => like_expr(cx, scope, false, l, r, *span, phase),
            Op::Ilike => like_expr(cx, scope, true, l, r, *span, phase),
            _ => binary(cx, scope, *op, l, r, phase),
        },
        E::Not(inner, _) => {
            let v = value(cx, scope, inner, phase);
            Val {
                sql: Sql::wrap("(NOT ", v.sql, ")"),
                w: W::Call("truth", vec![v.w]),
                form: None,
                at: None,
                known: Known::Unknown,
                ..v
            }
        }
        E::Neg(inner, _) => {
            let v = value(cx, scope, inner, phase);
            Val {
                sql: Sql::wrap("(-", v.sql, ")"),
                w: W::Fact(Box::new(v.w), inner.span()),
                form: None,
                at: None,
                ..v
            }
        }
        E::Apply(name, args, span) => call(cx, scope, name, args, *span, phase),
        E::FnCall {
            inner,
            callee,
            args,
            span,
        } => fn_call(cx, scope, *inner, *callee, args, *span, phase),
        E::Case {
            branches, else_, ..
        } => case_expr(cx, scope, branches, else_.as_deref(), phase),
        E::Filter { agg, cond, span } => filter_expr(cx, scope, agg, cond, *span, phase),
        E::Over { func, spec, span } => over_expr(cx, scope, func, spec, *span, phase),
        E::Sub(q) => scalar_subquery(cx, scope, q),
        E::Cte { span, .. } | E::Record(_, span) => {
            cx.error(MALFORMED, *span, NOT_SQL);
            Val::error()
        }
    }
}

/// A literal: `true` and `false` inline, anything else a placeholder.
fn literal(cx: &mut Cx, t: &Tok) -> Val {
    if t.kind == TokenKind::Keyword {
        let truth = t.text == "true";
        let mut v = Val::plain(
            Sql::text(if truth { "TRUE" } else { "FALSE" }),
            W::Boolean(truth),
        );
        v.known = Known::Kind("bool".into(), "Bool".into());
        return v;
    }
    let k = cx.literal(t.span);
    let mut v = Val::plain(Sql::slot(cx.literals[k].slot), W::Literal(k));
    v.at = Some(At::Literal(k));
    v
}

/// `count_all`, a column, `alias.column`, `params.name` or `Table.column`
/// in a statement on one table.
fn path(cx: &mut Cx, scope: &Scope, words: &[Tok], span: Span, phase: Phase) -> Val {
    let texts: Vec<&str> = words.iter().map(|w| w.text.as_str()).collect();
    match texts[..] {
        ["count_all"] => {
            aggregate_allowed(cx, phase, span);
            let (counted, known) = cx.counted();
            let mut v = Val::plain(Sql::text("COUNT(*)"), W::Call(counted, vec![W::Unit]));
            v.agg = true;
            v.known = known;
            v
        }
        [name] if name.starts_with(|c: char| c.is_ascii_lowercase()) => {
            resolve_column(cx, scope, None, name, span)
        }
        [target, label]
            if cx.binder.as_deref() == Some(target) && words[0].kind == TokenKind::Ident =>
        {
            let i = cx.param(label, span);
            let p = &cx.params[i];
            if p.list {
                cx.error(MALFORMED, span, "a list parameter belongs in `in_list`");
                return Val::error();
            }
            let mut v = Val::plain(Sql::slot(p.slot), W::Param(i));
            v.null = Null::from_bool(p.nullable);
            v.form.clone_from(&p.form);
            v.at = Some(At::Param(i));
            v
        }
        [alias, column] => resolve_column(cx, scope, Some(alias), column, span),
        _ => {
            cx.error(MALFORMED, span, "this is not a column of the query");
            Val::error()
        }
    }
}

/// Search an unqualified column in the nearest scope containing it. A
/// qualified name picks the table (or polymorphic target alias) first.
fn resolve_column(
    cx: &mut Cx,
    scope: &Scope,
    alias: Option<&str>,
    column: &str,
    span: Span,
) -> Val {
    enum Hit<'a> {
        Concrete(Option<usize>, Vec<&'a Alias>),
        Poly,
    }
    fn has_column(cx: &Cx, a: &Alias, column: &str) -> bool {
        match a.source {
            AliasSource::Table { table, .. } => cx.columns(table).iter().any(|c| c.name == column),
            AliasSource::Cte(cte_idx) => cte_has_column(cx, cte_idx, column),
        }
    }
    fn find_in<'a>(
        cx: &Cx,
        alias: Option<&str>,
        column: &str,
        owner: Option<usize>,
        scope: &'a Scope,
    ) -> Option<Hit<'a>> {
        if let Some(name) = alias {
            if scope.poly.as_ref().is_some_and(|p| p.name == name) {
                return Some(Hit::Poly);
            }
            let matches: Vec<_> = scope.aliases.iter().filter(|a| a.name == name).collect();
            return (!matches.is_empty()).then_some(Hit::Concrete(owner, matches));
        }
        let matches: Vec<_> = scope
            .aliases
            .iter()
            .filter(|a| has_column(cx, a, column))
            .collect();
        if !matches.is_empty() {
            return Some(Hit::Concrete(owner, matches));
        }
        // Only resolve unqualified columns directly inside a polymorphic scope
        // (not across nested subqueries, where typos should still fail Q001).
        if owner.is_none() && scope.poly.is_some() {
            return Some(Hit::Poly);
        }
        None
    }
    let mut found = find_in(cx, alias, column, None, scope);
    if found.is_none() {
        for (i, o) in cx.outer.iter().enumerate().rev() {
            if let Some(hit) = find_in(cx, alias, column, Some(i), &o.scope) {
                found = Some(hit);
                break;
            }
        }
    }
    let Some(hit) = found else {
        if let Some(name) = alias {
            cx.error(NO_TABLE, span, format!("no table `{name}` in this query"));
        } else {
            cx.error(
                NO_COLUMN,
                span,
                format!("no table of this query has a column `{column}`"),
            );
        }
        return Val::error();
    };
    match hit {
        Hit::Poly => poly_column(cx, column),
        Hit::Concrete(owner, matches) => {
            let [a] = &matches[..] else {
                let names: Vec<_> = matches.iter().map(|a| format!("`{}`", a.name)).collect();
                let message = format!(
                    "`{column}` is a column of {}: name the alias",
                    names.join(" and ")
                );
                cx.error(AMBIGUOUS, span, message);
                return Val::error();
            };
            if !has_column(cx, a, column) {
                let message = format!("`{}` has no column `{column}`", a.table_name);
                cx.error(NO_COLUMN, span, message);
                return Val::error();
            }
            let alias_owned = (*a).clone();
            let mut value = match alias_owned.source {
                AliasSource::Table { .. } => column_of(cx, &alias_owned, column),
                AliasSource::Cte(cte_idx) => cte_column(cx, &alias_owned, cte_idx, column, span),
            };
            if let Some(i) = owner {
                cx.outer[i].bare.append(&mut value.bare);
            }
            value
        }
    }
}

/// A column of the polymorphic target table in `sql scope on row` / `sql order on row`.
fn poly_column(cx: &mut Cx, column: &str) -> Val {
    cx.record_poly_column(column);
    Val {
        sql: Sql(vec![
            Piece::TargetAlias,
            Piece::Text(format!(".{}", quote(column))),
        ]),
        w: W::PolyColumn(column.to_owned()),
        null: Null::NonNull,
        agg: false,
        bare: Vec::new(),
        expr_splices: Vec::new(),
        form: Some(Form::Poly {
            column: column.to_owned(),
        }),
        at: None,
        known: Known::Via,
    }
}

/// A column of a table alias that has it.
pub fn column_of(cx: &Cx, alias: &Alias, column: &str) -> Val {
    let (table, var) = alias.table_var().expect("table alias");
    let col = (cx.columns(table).iter())
        .find(|c| c.name == column)
        .expect("the caller found the column");
    let sql = match alias.sql {
        AliasSql::Quoted => format!("{}.{}", quote(&alias.name), quote(column)),
        AliasSql::Excluded => format!("EXCLUDED.{}", quote(column)),
        AliasSql::Unqualified => quote(column),
    };
    Val {
        sql: Sql::text(sql),
        w: W::Column(var, column.to_owned()),
        null: Null::from_bool(col.nullable || alias.nullable),
        agg: false,
        bare: vec![(alias.name.clone(), column.to_owned())],
        expr_splices: Vec::new(),
        form: Some(Form::Table {
            table,
            column: column.to_owned(),
            via: col.via,
        }),
        at: None,
        known: if col.via {
            Known::Via
        } else {
            Known::Kind(col.kind.clone(), col.base.clone())
        },
    }
}

fn binary(cx: &mut Cx, scope: &Scope, op: Op, lhs: &E, rhs: &E, phase: Phase) -> Val {
    let l = value(cx, scope, lhs, phase);
    let r = value(cx, scope, rhs, phase);
    let (sql_op, w, known) = match op {
        Op::And | Op::Or => {
            cx.checks.push(l.w.clone());
            cx.checks.push(r.w.clone());
            let word = if op == Op::And { "AND" } else { "OR" };
            (
                word,
                W::Boolean(true),
                Known::Kind("bool".into(), "Bool".into()),
            )
        }
        Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge => {
            cx.adopt(&l, &r);
            let word = match op {
                Op::Eq => "=",
                Op::Ne => "<>",
                Op::Lt => "<",
                Op::Le => "<=",
                Op::Gt => ">",
                _ => ">=",
            };
            let w = W::Call("equal", vec![l.w.clone(), r.w.clone()]);
            (word, w, Known::Kind("bool".into(), "Bool".into()))
        }
        Op::Concat => {
            let w = W::Call("joined", vec![l.w.clone(), r.w.clone()]);
            ("||", w, Known::Kind("text".into(), "String".into()))
        }
        Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Rem => {
            cx.adopt(&l, &r);
            let fact = W::Fact(Box::new(l.w.clone()), lhs.span());
            let w = W::Call("either", vec![fact, r.w.clone()]);
            (op.text(), w, l.known.clone())
        }
        Op::Like | Op::Ilike => unreachable!("like/ilike handled in value_of"),
    };
    let mut bare = l.bare;
    bare.extend(r.bare);
    let mut expr_splices = l.expr_splices;
    expr_splices.extend(r.expr_splices);
    let mut sql = Sql::wrap("(", l.sql, &format!(" {sql_op} "));
    sql.append(r.sql);
    sql.push(")");
    Val {
        sql,
        w,
        null: l.null.join(r.null),
        agg: l.agg || r.agg,
        bare,
        expr_splices,
        form: None,
        at: None,
        known,
    }
}
