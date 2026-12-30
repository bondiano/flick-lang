//! `SELECT` / `RETURNING` projection, `DISTINCT` / `DISTINCT ON`, and `UNION`
//! column alignment.

use flick_plugin::{Span, TokenKind};

use super::cte::{cte_column, cte_known_column_names};
use super::expr::{column_of, value};
use super::parse::{Clause, E};
use super::select::all;
use super::text::{Piece, Sql, quote};
use super::{AliasSource, At, CaptureRole, Cx, Out, Phase, Scope, TWICE, Val, W};
use crate::dialect::Dialect;
use crate::table::MALFORMED;

pub(super) fn distinct_prefix(
    cx: &mut Cx,
    scope: &Scope,
    clauses: &[Clause],
) -> (Sql, Vec<(Val, Span)>) {
    let distincts: Vec<&Clause> = all(clauses, "distinct").collect();
    let distinct_ons: Vec<&Clause> = all(clauses, "distinct_on").collect();
    if distincts.len() > 1 {
        cx.error(
            TWICE,
            distincts[1].span,
            "a query has at most one `distinct`",
        );
    }
    if distinct_ons.len() > 1 {
        cx.error(
            TWICE,
            distinct_ons[1].span,
            "a query has at most one `distinct_on`",
        );
    }
    if let (Some(_), Some(on_c)) = (distincts.first(), distinct_ons.first()) {
        cx.error(
            MALFORMED,
            on_c.span,
            "cannot combine `distinct` and `distinct_on` in the same query",
        );
    }
    if let Some(on_c) = distinct_ons.first() {
        if cx.dialect == Dialect::Sqlite {
            cx.unsupported(on_c.word.span, "`distinct_on`");
            return (Sql::default(), Vec::new());
        }
        let vals: Vec<(Val, Span)> = on_c
            .items
            .iter()
            .map(|e| (value(cx, scope, e, Phase::Select), e.span()))
            .collect();
        let mut prefix = Sql::text("DISTINCT ON (");
        prefix.append(Sql::join(vals.iter().map(|(v, _)| v.sql.clone()), ", "));
        prefix.push(") ");
        return (prefix, vals);
    }
    if !distincts.is_empty() {
        return (Sql::text("DISTINCT "), Vec::new());
    }
    (Sql::default(), Vec::new())
}

/// Both sides of a union give the same results in the same order.
pub(super) fn union_columns(cx: &mut Cx, left: &mut [Out], right: &[Out], span: Span) {
    let same = left.len() == right.len() && left.iter().zip(right).all(|(l, r)| l.label == r.label);
    if !same {
        let names = |cols: &[Out]| {
            let labels: Vec<&str> = cols.iter().map(|c| c.label.as_str()).collect();
            labels.join(", ")
        };
        let message = format!(
            "both sides of a union select the same results in the same order: {} and {}",
            names(left),
            names(right)
        );
        cx.error(MALFORMED, span, message);
        return;
    }
    for (l, r) in left.iter_mut().zip(right) {
        cx.checks
            .push(W::Call("equal", vec![l.w.clone(), r.w.clone()]));
        l.null = l.null.clone().join(r.null.clone());
    }
}

/// `select { label = e; … }`, `select a.x, b.y` or `select alias`; the same
/// forms after `returning`.
pub(super) fn projection(
    cx: &mut Cx,
    scope: &Scope,
    clause: &Clause,
    phase: Phase,
) -> Vec<(Out, Sql, Val, Span)> {
    projection_opts(cx, scope, clause, phase, false)
}

pub(super) fn projection_opts(
    cx: &mut Cx,
    scope: &Scope,
    clause: &Clause,
    phase: Phase,
    cast_placeholders: bool,
) -> Vec<(Out, Sql, Val, Span)> {
    let mut items: Vec<(String, Val, Span)> = Vec::new();
    for e in &clause.items {
        if let E::Record(fields, _) = e {
            for (label, field) in fields {
                let v = value(cx, scope, field, phase);
                let span = Span {
                    start: label.span.start,
                    end: field.span().end,
                };
                items.push((label.text.clone(), v, span));
            }
            continue;
        }
        let lone = match e {
            E::Path(words, _) if words.len() == 1 => {
                scope.aliases.iter().find(|a| a.name == words[0].text)
            }
            _ => None,
        };
        if let Some(alias) = lone.cloned() {
            match alias.source {
                AliasSource::Table { table, .. } => {
                    let names: Vec<String> =
                        cx.columns(table).iter().map(|c| c.name.clone()).collect();
                    for name in names {
                        let v = column_of(cx, &alias, &name);
                        items.push((name, v, e.span()));
                    }
                }
                AliasSource::Cte(cte_idx) => {
                    if let Some(names) = cte_known_column_names(cx, cte_idx) {
                        for name in names {
                            let v = cte_column(cx, &alias, cte_idx, &name, e.span());
                            items.push((name, v, e.span()));
                        }
                    } else {
                        cx.error(
                            MALFORMED,
                            e.span(),
                            "list explicit columns (`alias.col`) when selecting from a template CTE",
                        );
                    }
                }
            }
            continue;
        }
        let label = match e {
            E::Path(words, _) if words.len() > 1 || words[0].kind == TokenKind::Ident => {
                words.last().map(|w| w.text.clone())
            }
            _ => None,
        };
        let v = value(cx, scope, e, phase);
        match label {
            Some(label) => items.push((label, v, e.span())),
            None => cx.error(
                MALFORMED,
                e.span(),
                "name this result: `select { label = … }`",
            ),
        }
    }
    let mut out = Vec::new();
    let mut seen: Vec<String> = Vec::new();
    for (label, v, span) in items {
        if seen.contains(&label) {
            let message = format!("two results are named `{label}`: give each its own label");
            cx.error(TWICE, span, message);
            continue;
        }
        seen.push(label.clone());
        let mut sql = v.sql.clone();
        if cast_placeholders
            && cx.dialect == Dialect::Postgres
            && v.form.is_none()
            && let Some(proxy) = placeholder_proxy(cx, v.at)
        {
            sql.0.push(Piece::ExtCast("pg_type_cast", proxy));
        }
        sql.push(&format!(" AS {}", quote(&label)));
        let o = Out {
            label,
            w: v.w.clone(),
            null: v.null.clone(),
            form: v.form.clone(),
            known: v.known.clone(),
        };
        out.push((o, sql, v, span));
    }
    out
}

pub(super) fn placeholder_proxy(cx: &Cx, at: Option<At>) -> Option<usize> {
    let proxy = match at? {
        At::Literal(k) => cx.literals[k].proxy,
        At::Param(i) => cx.params[i].proxy,
        At::Capture(k) if cx.captures[k].role == CaptureRole::Value => cx.captures[k].proxy,
        At::Capture(_) => return None,
    };
    (proxy != usize::MAX).then_some(proxy)
}
