//! Filter clauses (`where`, `where_some`, `where_when`, `where_filter`, `use`)
//! and `order_by` entries (static keys and spliced `Sql.Order` values).

use flick_plugin::{Span, TokenKind};

use super::expr::value;
use super::null::{Null, NullAtom};
use super::parse::{Clause, E, Tok};
use super::select::condition;
use super::text::{BoundTarget, Piece, Sql, quote};
use super::{
    AliasSource, CaptureRole, Cx, DYNAMIC_ORDER, Form, Known, NO_TABLE, NON_NULL, Phase,
    ProvidedAlias, ProvidedTables, Scope, UNFILTERED_WRITE, Val, W,
};
use crate::table::MALFORMED;

pub(super) enum OrderEntry {
    Static(Box<Val>, &'static str, Span),
    Dynamic(Piece),
}

/// Compute the `(ProvidedTables, Option<BoundTarget>)` that `scope` supplies
/// to a spliced `Sql.Scope`, `Sql.Order`, or `Sql.Expr`.
pub(super) fn target_tables(
    cx: &mut Cx,
    scope: &Scope,
    explicit_alias: Option<&Tok>,
    is_write: bool,
) -> Option<(ProvidedTables, Option<BoundTarget>)> {
    if let Some(target) = explicit_alias {
        if let Some(poly) = &scope.poly
            && poly.name == target.text
        {
            return Some((ProvidedTables::Poly, None));
        }
        let Some(a) = scope.aliases.iter().find(|a| a.name == target.text) else {
            cx.error(
                NO_TABLE,
                target.span,
                format!("no table `{}` in this query", target.text),
            );
            return None;
        };
        let Some((table, var)) = a.table_var() else {
            cx.error(
                MALFORMED,
                target.span,
                format!("`{}` is a CTE, not a `sql table`", target.text),
            );
            return None;
        };
        let bound = BoundTarget {
            alias: quote(&a.name),
            table,
        };
        return Some((ProvidedTables::Columns(var), Some(bound)));
    }
    if scope.poly.is_some() && scope.aliases.is_empty() {
        return Some((ProvidedTables::Poly, None));
    }
    if let [only] = &scope.aliases[..]
        && let Some((table, var)) = only.table_var()
    {
        let bound = BoundTarget {
            alias: quote(&only.name),
            table,
        };
        if is_write {
            return Some((ProvidedTables::Columns(var), Some(bound)));
        }
        return Some((
            ProvidedTables::SingleTable {
                var,
                alias: only.name.clone(),
                table,
            },
            Some(bound),
        ));
    }
    let aliases = scope
        .aliases
        .iter()
        .map(|a| match a.source {
            AliasSource::Table { table, var } => ProvidedAlias::Table(a.name.clone(), var, table),
            AliasSource::Cte(cte_idx) => ProvidedAlias::Cte(a.name.clone(), cte_idx),
        })
        .collect();
    Some((ProvidedTables::Aliases(aliases), None))
}

/// Strict `Sql.Expr`-only splice for `group_by $(dim)`, `partition_by $(dim)`,
/// and `order_by asc|desc $(dim)`.
pub(super) fn expr_only_splice(cx: &mut Cx, scope: &Scope, inner: Span, span: Span) -> Val {
    let Some((provided, bound)) = target_tables(cx, scope, None, false) else {
        return Val::error();
    };
    let text = cx.block.text_of(span).to_owned();
    let k = cx.special_capture(CaptureRole::ExprOnly, text.clone(), span, inner);
    cx.checks.push(W::At(
        Box::new(W::UseExpr {
            provided,
            capture: k,
        }),
        span,
    ));
    Val {
        sql: Sql(vec![Piece::ExprOnly { capture: k, bound }]),
        w: W::ExprBase(k),
        null: Null::Dynamic(vec![NullAtom::Expr(k)]),
        agg: false,
        bare: Vec::new(),
        expr_splices: vec![(text, k, span)],
        form: None,
        at: None,
        known: Known::Unknown,
    }
}

/// Check the predicate even when the guard will be None. The guard is
/// evaluated once, and its uses inside this clause share one placeholder.
pub(super) fn guarded(
    cx: &mut Cx,
    scope: &Scope,
    clause: &Clause,
    prefix: &str,
    predicate: &E,
) -> Sql {
    let word = &clause.word.text;
    let [first, second] = &clause.items[..] else {
        let message = format!("`{word}` needs two expressions separated by `,`");
        cx.error(MALFORMED, clause.span, message);
        return Sql::default();
    };
    let guard = if word == "where_some" { first } else { second };
    let E::Capture { inner, span } = guard else {
        let message = format!("the guard of `{word}` must capture an Option with `$`");
        cx.error(MALFORMED, guard.span(), message);
        return Sql::default();
    };
    let k = cx.capture(cx.block.text_of(*span).to_owned(), *span, *inner);
    cx.captures[k].guard = Some(k);
    cx.guards.push(k);
    let value = condition(cx, scope, predicate, Phase::Row);
    cx.guards.pop();
    Sql(vec![Piece::When(k, Sql::wrap(prefix, value.sql, ""))])
}

/// `where_when $cond, pred`: include `pred` only when `$cond : Bool` is `true`.
fn guarded_bool(cx: &mut Cx, scope: &Scope, clause: &Clause) -> Sql {
    let [guard, predicate] = &clause.items[..] else {
        cx.error(
            MALFORMED,
            clause.span,
            "`where_when` needs two expressions separated by `,`",
        );
        return Sql::default();
    };
    let E::Capture { inner, span } = guard else {
        cx.error(
            MALFORMED,
            guard.span(),
            "the guard of `where_when` must capture a `Bool` with `$`",
        );
        return Sql::default();
    };
    let k = cx.special_capture(
        CaptureRole::BoolGuard,
        cx.block.text_of(*span).to_owned(),
        *span,
        *inner,
    );
    cx.checks.push(W::At(
        Box::new(W::Call("truth", vec![W::Raw(format!("c{k}"))])),
        *span,
    ));
    let val = condition(cx, scope, predicate, Phase::Row);
    Sql(vec![Piece::WhenBool(k, val.sql)])
}

/// `where_filter col, $filter`: three-state `Sql.Filter` on a `Sql.Nullable` column.
fn filter_three(cx: &mut Cx, scope: &Scope, clause: &Clause) -> Sql {
    let [col_expr, filter_expr] = &clause.items[..] else {
        cx.error(
            MALFORMED,
            clause.span,
            "`where_filter` needs a column and a `Sql.Filter` capture separated by `,`",
        );
        return Sql::default();
    };
    let errors = cx.wrong.len();
    let col = value(cx, scope, col_expr, Phase::Row);
    let Some(form) = col
        .form
        .clone()
        .filter(|_| matches!(col_expr, E::Path(..)) && col.at.is_none())
    else {
        if cx.wrong.len() == errors {
            cx.error(
                MALFORMED,
                col_expr.span(),
                "`where_filter` expects a column first",
            );
        }
        return Sql::default();
    };
    match &form {
        Form::Poly { column } => {
            cx.require_poly_nullable(column);
            cx.checks.push(W::At(
                Box::new(W::PolyNullable(column.clone())),
                col_expr.span(),
            ));
        }
        Form::Table { .. } => {
            if !col.null.is_nullable() {
                let what = cx.block.text_of(col_expr.span());
                cx.error(
                    NON_NULL,
                    col_expr.span(),
                    format!(
                        "`{what}` is `NonNull`; `where_filter` requires a `Sql.Nullable` column"
                    ),
                );
                return Sql::default();
            }
        }
    }
    let E::Capture { inner, span } = filter_expr else {
        cx.error(
            MALFORMED,
            filter_expr.span(),
            "`where_filter` expects a `Sql.Filter` capture with `$`",
        );
        return Sql::default();
    };
    let k = cx.typed_capture(
        CaptureRole::FilterThree,
        cx.block.text_of(*span).to_owned(),
        *span,
        *inner,
        form,
    );
    cx.checks.push(W::At(
        Box::new(W::Call("filter_of", vec![col.w, W::Raw(format!("c{k}"))])),
        *span,
    ));
    let slot = cx.captures[k].slot;
    Sql(vec![Piece::FilterThree {
        capture: k,
        column: col.sql,
        slot,
    }])
}

/// `use $(scope)` or `use alias with $(scope)`.
fn splice_scope(
    cx: &mut Cx,
    scope: &Scope,
    clause: &Clause,
    pred_only: bool,
    is_write: bool,
) -> Option<(usize, Piece, Piece)> {
    let [item] = &clause.items[..] else {
        cx.error(
            MALFORMED,
            clause.span,
            "`use` takes one scope capture: `use $(scope)` or `use alias with $(scope)`",
        );
        return None;
    };
    let item = match item {
        E::Paren(inner, _) => inner,
        other => other,
    };
    let E::Capture { inner, span } = item else {
        cx.error(
            MALFORMED,
            item.span(),
            "`use` splices a scope capture: `use $(scope)` or `use alias with $(scope)`",
        );
        return None;
    };
    let (provided, bound) = target_tables(cx, scope, clause.alias.as_ref(), is_write)?;
    let k = cx.special_capture(
        CaptureRole::Scope,
        cx.block.text_of(*span).to_owned(),
        *span,
        *inner,
    );
    cx.checks.push(W::At(
        Box::new(W::UseScope {
            pred_only,
            provided,
            capture: k,
        }),
        clause.span,
    ));
    Some((
        k,
        Piece::ScopeJoins {
            capture: k,
            bound: bound.clone(),
        },
        Piece::ScopePreds { capture: k, bound },
    ))
}

/// Collect joins from `use` clauses, predicate entries in source order, and
/// scope capture indices spliced via `use`.
pub(super) fn collect_filters(
    cx: &mut Cx,
    scope: &Scope,
    clauses: &[Clause],
    pred_only: bool,
    is_write: bool,
) -> (Sql, Vec<Sql>, Vec<usize>, bool) {
    let mut extra_joins = Sql::default();
    let mut conditions = Vec::new();
    let mut used_scopes = Vec::new();
    let mut optional = false;
    for clause in clauses {
        match clause.word.text.as_str() {
            "where" => conditions.extend(
                clause
                    .items
                    .iter()
                    .map(|e| condition(cx, scope, e, Phase::Row).sql),
            ),
            "where_some" => {
                optional = true;
                if let Some(predicate) = clause.items.last() {
                    conditions.push(guarded(cx, scope, clause, "", predicate));
                }
            }
            "where_when" => {
                optional = true;
                conditions.push(guarded_bool(cx, scope, clause));
            }
            "where_filter" => {
                optional = true;
                conditions.push(filter_three(cx, scope, clause));
            }
            "use" => {
                optional = true;
                if let Some((capture, joins, preds)) =
                    splice_scope(cx, scope, clause, pred_only, is_write)
                {
                    used_scopes.push(capture);
                    if !pred_only {
                        extra_joins.0.push(joins);
                    }
                    conditions.push(Sql(vec![preds]));
                }
            }
            _ => {}
        }
    }
    (extra_joins, conditions, used_scopes, optional)
}

/// Preserve source order across mandatory, conditional, and spliced predicates.
/// Returns `(scope_joins, where_sql, used_scopes)`.
pub(super) fn filters(
    cx: &mut Cx,
    scope: &Scope,
    clauses: &[Clause],
    is_write: bool,
) -> (Sql, Sql, Vec<usize>) {
    let (extra_joins, conditions, used_scopes, optional) =
        collect_filters(cx, scope, clauses, is_write, is_write);
    let where_sql = if optional {
        Sql(vec![Piece::Where(conditions)])
    } else if conditions.is_empty() {
        Sql::default()
    } else {
        Sql::wrap(" WHERE ", Sql::join(conditions, " AND "), "")
    };
    (extra_joins, where_sql, used_scopes)
}

/// Checked filter clauses for `update` and `delete_from`:
/// - rejects unfiltered writes with `std/Q017` unless `where`, a dynamic
///   filter (`where_some`, `where_when`, `where_filter`, `use $(scope)`), or
///   explicit `where_all` is present;
/// - rejects `where_all` combined with any filter clause;
/// - when only dynamic filters are present (no static `where` and no
///   `where_all`), emits `Piece::WhereSafe` (`WHERE FALSE` if all evaluate
///   empty at runtime).
pub(super) fn write_filters(cx: &mut Cx, scope: &Scope, clauses: &[Clause]) -> (Sql, Vec<usize>) {
    let word = clauses[0].word.text.as_str();
    let where_all = clauses.iter().find(|c| c.word.text == "where_all");
    let has_static_where = clauses.iter().any(|c| c.word.text == "where");
    let has_dynamic = clauses.iter().any(|c| {
        matches!(
            c.word.text.as_str(),
            "where_some" | "where_when" | "where_filter" | "use"
        )
    });
    if let Some(all_clause) = where_all {
        if has_static_where || has_dynamic {
            cx.error(
                MALFORMED,
                all_clause.span,
                "`where_all` cannot be combined with `where`, dynamic filters, or `use`",
            );
        }
        return (Sql::default(), Vec::new());
    }
    if !has_static_where && !has_dynamic {
        let effect = if word == "update" { "modify" } else { "delete" };
        cx.error(
            UNFILTERED_WRITE,
            clauses[0].span,
            format!(
                "`{word}` without a `where` clause would {effect} every row; add `where`, a filter clause, `use $(scope)`, or explicit `where_all`"
            ),
        );
        return (Sql::default(), Vec::new());
    }
    let (_, conditions, used_scopes, optional) = collect_filters(cx, scope, clauses, true, true);
    let sql = if !has_static_where && has_dynamic {
        Sql(vec![Piece::WhereSafe(conditions)])
    } else if optional {
        Sql(vec![Piece::Where(conditions)])
    } else if conditions.is_empty() {
        Sql::default()
    } else {
        Sql::wrap(" WHERE ", Sql::join(conditions, " AND "), "")
    };
    (sql, used_scopes)
}

/// Whether `e` is a bare constant value (parameter, bare capture, or literal)
/// that would silently bind `ORDER BY $1` in SQL.
fn is_constant_order(cx: &Cx, e: &E, reject_spliced: bool) -> bool {
    match e {
        E::Paren(inner, _) => is_constant_order(cx, inner, reject_spliced),
        E::Literal(_) => true,
        E::Path(words, _)
            if words.len() == 2
                && words[0].kind == TokenKind::Ident
                && cx.binder.as_deref() == Some(words[0].text.as_str()) =>
        {
            true
        }
        E::Capture { span, .. } => reject_spliced || !cx.block.text_of(*span).starts_with("$("),
        _ => false,
    }
}

/// `order_by e`, `order_by asc e`, `order_by desc e`, or `order_by $(sort)`.
pub(super) fn order_entry(
    cx: &mut Cx,
    scope: &Scope,
    e: &E,
    phase: Phase,
    is_write: bool,
) -> OrderEntry {
    if let E::Capture { inner, span } = e
        && cx.block.text_of(*span).starts_with("$(")
    {
        if let Some((provided, bound)) = target_tables(cx, scope, None, is_write) {
            let k = cx.special_capture(
                CaptureRole::Order,
                cx.block.text_of(*span).to_owned(),
                *span,
                *inner,
            );
            cx.checks.push(W::At(
                Box::new(W::UseOrder {
                    provided,
                    capture: k,
                }),
                *span,
            ));
            return OrderEntry::Dynamic(Piece::OrderItems { capture: k, bound });
        }
        return OrderEntry::Static(Box::new(Val::error()), "", *span);
    }
    if is_constant_order(cx, e, false) {
        cx.error(
            DYNAMIC_ORDER,
            e.span(),
            "a parameter, bare capture, or literal in `order_by` binds a constant, not a column; splice a checked `Sql.Order` with `order_by $(sort)` instead",
        );
        return OrderEntry::Static(Box::new(Val::error()), "", e.span());
    }
    if let E::Apply(head, args, span) = e
        && let [arg] = &args[..]
        && (head.text == "asc" || head.text == "desc")
    {
        let dir = if head.text == "asc" { " ASC" } else { " DESC" };
        if let E::Capture {
            inner,
            span: cap_span,
        } = arg
            && cx.block.text_of(*cap_span).starts_with("$(")
        {
            let v = expr_only_splice(cx, scope, *inner, *cap_span);
            return OrderEntry::Static(Box::new(v), dir, *span);
        }
        if is_constant_order(cx, arg, true) {
            cx.error(
                DYNAMIC_ORDER,
                *span,
                "a parameter, capture, or literal in `order_by` binds a constant, not a column; splice a checked `Sql.Order` with `order_by $(sort)` instead",
            );
            return OrderEntry::Static(Box::new(Val::error()), "", *span);
        }
        let v = value(cx, scope, arg, phase);
        return OrderEntry::Static(Box::new(v), dir, *span);
    }
    OrderEntry::Static(Box::new(value(cx, scope, e, phase)), "", e.span())
}
