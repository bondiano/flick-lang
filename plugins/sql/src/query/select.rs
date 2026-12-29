//! The clauses of a `SELECT`, `INSERT`, `UPDATE`, `DELETE`, `sql scope` and
//! `sql order`. Clauses may be written in any order after the first; they
//! are checked in SQL's order: tables, `where`, `group_by`, `select`,
//! `having`, `order_by`, `limit`, `offset`, then `union`.

use std::mem;

use flick_plugin::{Span, TokenKind};

use super::cte::leading_with;
use super::expr::value;
use super::filters::{OrderEntry, expr_only_splice, filters, guarded, order_entry};
use super::parse::{self, Clause, E};
use super::projection::{distinct_prefix, projection_opts};
pub(super) use super::projection::{projection, union_columns};
use super::text::{Piece, Sql, quote};
use super::write::write;
use super::{
    Alias, AliasSource, AliasSql, Cx, Out, Phase, Query, Scope, TWICE, Table, UNGROUPED, Val, W,
};
use crate::dialect::Dialect;
use crate::shown::Shown;
use crate::table::MALFORMED;

/// The clauses of one word.
pub(super) fn all<'a>(
    clauses: &'a [Clause],
    word: &'a str,
) -> impl Iterator<Item = &'a Clause> + 'a {
    clauses.iter().filter(move |c| c.word.text == word)
}

/// A whole query or statement, nested or not.
pub fn statement(cx: &mut Cx, q: &parse::Query) -> Option<Query> {
    select_core(cx, &q.clauses, false)
}

/// Core statement elaborator (`in_cte = true` avoids outer parens around `UNION`).
pub(super) fn select_core(cx: &mut Cx, clauses: &[Clause], in_cte: bool) -> Option<Query> {
    let Some(first) = clauses.first() else {
        cx.error(MALFORMED, cx.block.whole(), "an empty `sql` block");
        return None;
    };
    let saved_ctes = cx.ctes.len();
    let (with_sql, start) = leading_with(cx, clauses);
    let rest = &clauses[start..];
    let Some(head) = rest.first() else {
        cx.error(
            MALFORMED,
            first.span,
            "`with` must be followed by a `from`, `insert_into`, `update`, or `delete_from` query",
        );
        cx.ctes.truncate(saved_ctes);
        return None;
    };
    let mut query = match head.word.text.as_str() {
        "from" => select(cx, rest, in_cte),
        "insert_into" | "update" | "delete_from" => write(cx, rest),
        other => {
            let message = format!(
                "a query starts with `from`, `with`, `insert_into`, `update` or `delete_from`, not `{other}`"
            );
            cx.error(MALFORMED, head.span, message);
            None
        }
    };
    cx.ctes.truncate(saved_ctes);
    if !with_sql.0.is_empty()
        && let Some(ref mut q) = query
    {
        let mut full = with_sql;
        full.append(mem::take(&mut q.sql));
        q.sql = full;
    }
    query
}

/// `is_in` and `union` share parameters, but no aliases, with their query.
pub fn subquery(cx: &mut Cx, e: &E) -> Option<Query> {
    let outer = mem::take(&mut cx.outer);
    let query = nested(cx, e);
    cx.outer = outer;
    query
}

/// An inline query with the enclosing scopes its caller made visible.
pub(super) fn nested(cx: &mut Cx, e: &E) -> Option<Query> {
    let inner = match e {
        E::Paren(inner, _) => inner,
        other => other,
    };
    let E::Sub(q) = inner else {
        cx.error(MALFORMED, inner.span(), "expected a subquery `sql { … }`");
        return None;
    };
    nested_query(cx, q)
}

pub(super) fn nested_query(cx: &mut Cx, q: &parse::Query) -> Option<Query> {
    if q.binder.is_some() {
        let message = "a subquery uses the parameters of its query and names none of its own";
        cx.error(MALFORMED, q.span, message);
    }
    statement(cx, q)
}

/// Look up a published `sql table` by its written module path.
pub(super) fn lookup_table(
    cx: &mut Cx,
    alias: &str,
    written: String,
    table_name: String,
    span: Span,
) -> Option<Alias> {
    let published = cx.compiler.published(&written);
    let shown: Option<Shown> = published.and_then(|d| Shown::from_bytes(&d));
    let Some(shown) = shown else {
        cx.error(
            MALFORMED,
            span,
            format!("`{table_name}` is not a `sql table`"),
        );
        return None;
    };
    cx.tables.push(Table {
        written,
        at: span,
        shown,
    });
    cx.vars.push(cx.tables.len() - 1);
    Some(Alias {
        name: alias.to_owned(),
        table_name,
        source: AliasSource::Table {
            table: cx.tables.len() - 1,
            var: cx.vars.len() - 1,
        },
        nullable: false,
        sql: AliasSql::Quoted,
    })
}

/// The table or CTE of `from x in T`: a `with` CTE, a `sql table`, or a
/// table of migrations, as the module names it.
pub(super) fn table_alias(cx: &mut Cx, alias: &str, table: &E) -> Option<Alias> {
    let span = table.span();
    if let E::Path(words, _) = table
        && let [single] = words.as_slice()
        && let Some(cte_idx) = cx.ctes.iter().rposition(|c| c.name == single.text)
    {
        return Some(Alias {
            name: alias.to_owned(),
            table_name: single.text.clone(),
            source: AliasSource::Cte(cte_idx),
            nullable: false,
            sql: AliasSql::Quoted,
        });
    }
    let named = match table {
        E::Path(words, _) if words.last().is_some_and(|w| w.kind == TokenKind::Con) => Some(words),
        _ => None,
    };
    let Some(words) = named else {
        let message = "a query reads a table by its name: a `sql table`, a table of migrations, or a `with` CTE";
        cx.error(MALFORMED, span, message);
        return None;
    };
    let written: Vec<&str> = words.iter().map(|w| w.text.as_str()).collect();
    let written = written.join(".");
    let table_name = words.last().map_or(String::new(), |w| w.text.clone());
    lookup_table(cx, alias, written, table_name, span)
}

pub(super) fn alias_of(cx: &mut Cx, clause: &Clause) -> Option<Alias> {
    let name = clause.alias.as_ref()?;
    if cx.outer.iter().any(|outer| {
        outer.scope.aliases.iter().any(|a| a.name == name.text)
            || outer
                .scope
                .poly
                .as_ref()
                .is_some_and(|p| p.name == name.text)
    }) {
        let message = format!(
            "the alias `{}` shadows a table of the enclosing query",
            name.text
        );
        cx.error(TWICE, name.span, message);
    }
    let mut alias = table_alias(cx, &name.text, clause.items.first()?)?;
    alias.nullable = clause.word.text == "left_join";
    Some(alias)
}

/// `WHERE`-like conditions: a `Bool` without aggregates.
pub(super) fn condition(cx: &mut Cx, scope: &Scope, e: &E, phase: Phase) -> Val {
    let v = value(cx, scope, e, phase);
    cx.checks.push(W::Call("truth", vec![v.w.clone()]));
    v
}

pub(super) fn misplaced(cx: &mut Cx, clauses: &[Clause], allowed: &[&str], what: &str) {
    for c in clauses.iter().skip(1) {
        if !allowed.contains(&c.word.text.as_str()) {
            cx.error(
                MALFORMED,
                c.span,
                format!("`{}` has no place in {what}", c.word.text),
            );
        }
    }
}

fn select(cx: &mut Cx, clauses: &[Clause], in_cte: bool) -> Option<Query> {
    let allowed = [
        "distinct",
        "distinct_on",
        "join",
        "left_join",
        "join_some",
        "on",
        "use",
        "where_some",
        "where_when",
        "where_filter",
        "where",
        "group_by",
        "having",
        "select",
        "order_by",
        "limit",
        "offset",
        "union",
        "union_all",
    ];
    misplaced(cx, clauses, &allowed, "a `from` query");
    let (scope, mut sql) = from(cx, clauses)?;
    let (scope_joins, where_sql, used_scopes) = filters(cx, &scope, clauses, false);
    sql.append(scope_joins);
    sql.append(where_sql);
    let groups: Vec<Val> = (all(clauses, "group_by").flat_map(|c| &c.items))
        .map(|n| {
            if let E::Capture { inner, span } = n
                && cx.block.text_of(*span).starts_with("$(")
            {
                expr_only_splice(cx, &scope, *inner, *span)
            } else {
                value(cx, &scope, n, Phase::Row)
            }
        })
        .collect();
    if !groups.is_empty() {
        sql.push(" GROUP BY ");
        sql.append(Sql::join(groups.iter().map(|g| g.sql.clone()), ", "));
    }
    let selects: Vec<&Clause> = all(clauses, "select").collect();
    let [select] = selects[..] else {
        let at = selects.get(1).map_or(clauses[0].span, |c| c.span);
        cx.error(MALFORMED, at, "a query has exactly one `select`");
        return None;
    };
    let (distinct_sql, distinct_vals) = distinct_prefix(cx, &scope, clauses);
    let items = projection_opts(cx, &scope, select, Phase::Select, in_cte);
    let having: Vec<(Val, Span)> = (all(clauses, "having").flat_map(|c| &c.items))
        .map(|n| (condition(cx, &scope, n, Phase::Having), n.span()))
        .collect();
    let order: Vec<OrderEntry> = (all(clauses, "order_by").flat_map(|c| &c.items))
        .map(|n| order_entry(cx, &scope, n, Phase::Select, false))
        .collect();
    let grouped = !groups.is_empty() || !having.is_empty() || items.iter().any(|i| i.2.agg);
    if grouped {
        let order_static = order.iter().filter_map(|o| match o {
            OrderEntry::Static(v, _, s) => Some((v.as_ref(), *s)),
            OrderEntry::Dynamic(_) => None,
        });
        let checked: Vec<(&Val, Span)> = (items.iter().map(|(_, _, v, s)| (v, *s)))
            .chain(distinct_vals.iter().map(|(v, s)| (v, *s)))
            .chain(having.iter().map(|(v, s)| (v, *s)))
            .chain(order_static)
            .collect();
        for (v, span) in checked {
            in_groups(cx, v, &groups, span);
        }
    }
    let guaranteed_non_null_scalar = groups.is_empty()
        && having.is_empty()
        && all(clauses, "limit").next().is_none()
        && all(clauses, "offset").next().is_none()
        && items.len() == 1
        && items[0].2.agg
        && items[0].0.null.is_non_null();
    let mut text = Sql::text("SELECT ");
    text.append(distinct_sql);
    text.append(Sql::join(items.iter().map(|i| i.1.clone()), ", "));
    text.append(sql);
    if !having.is_empty() {
        text.push(" HAVING ");
        text.append(Sql::join(having.iter().map(|h| h.0.sql.clone()), " AND "));
    }
    append_order_by(&mut text, order);
    let columns = items.into_iter().map(|i| i.0).collect();
    Some(paging(
        cx,
        &scope,
        clauses,
        text,
        columns,
        used_scopes,
        in_cte,
        guaranteed_non_null_scalar,
    ))
}

fn append_order_by(text: &mut Sql, order: Vec<OrderEntry>) {
    if order.is_empty() {
        return;
    }
    let dynamic_order = order.iter().any(|o| matches!(o, OrderEntry::Dynamic(_)));
    if dynamic_order {
        let entries = order
            .into_iter()
            .map(|o| match o {
                OrderEntry::Static(v, d, _) => {
                    let mut key = v.sql;
                    key.push(d);
                    key
                }
                OrderEntry::Dynamic(piece) => Sql(vec![piece]),
            })
            .collect();
        text.0.push(Piece::OrderBy(entries));
    } else {
        text.push(" ORDER BY ");
        let keys = order.into_iter().filter_map(|o| match o {
            OrderEntry::Static(v, d, _) => {
                let mut key = v.sql;
                key.push(d);
                Some(key)
            }
            OrderEntry::Dynamic(_) => None,
        });
        text.append(Sql::join(keys, ", "));
    }
}

fn alias_sql_name<'a>(cx: &'a Cx, alias: &'a Alias) -> &'a str {
    match alias.source {
        AliasSource::Table { table, .. } => &cx.tables[table].shown.sql,
        AliasSource::Cte(cte_idx) => &cx.ctes[cte_idx].name,
    }
}

/// `from` and the joins: the aliases and the `FROM` clause.
fn from(cx: &mut Cx, clauses: &[Clause]) -> Option<(Scope, Sql)> {
    let mut scope = Scope::default();
    let first = alias_of(cx, &clauses[0])?;
    let table = alias_sql_name(cx, &first).to_owned();
    let mut sql = Sql::text(format!(" FROM {} AS {}", quote(&table), quote(&first.name)));
    let mut names = vec![first.name.clone()];
    scope.aliases.push(first);
    for (i, clause) in clauses.iter().enumerate().skip(1) {
        let word = clause.word.text.as_str();
        match word {
            "join" | "left_join" | "join_some" => {
                let Some(alias) = alias_of(cx, clause) else {
                    continue;
                };
                if names.contains(&alias.name) {
                    let message = format!("the query already has a table `{}`", alias.name);
                    cx.error(TWICE, clause.span, message);
                    continue;
                }
                let keyword = if alias.nullable { "LEFT JOIN" } else { "JOIN" };
                let table = alias_sql_name(cx, &alias).to_owned();
                let prefix = format!(" {keyword} {} AS {} ON ", quote(&table), quote(&alias.name));
                names.push(alias.name.clone());
                scope.aliases.push(alias);
                match clauses.get(i + 1) {
                    Some(on) if on.word.text == "on" => {
                        let cond = on.items.first()?;
                        if word == "join_some" {
                            sql.append(guarded(cx, &scope, clause, &prefix, cond));
                        } else {
                            sql.push(&prefix);
                            sql.append(condition(cx, &scope, cond, Phase::Row).sql);
                        }
                    }
                    _ => {
                        let message = format!("`{word}` needs `on` with the join condition");
                        cx.error(MALFORMED, clause.span, message);
                    }
                }
                // Outside this ON, the table need not exist.
                if word == "join_some" {
                    scope.aliases.pop();
                }
            }
            "on" if !matches!(
                clauses[i - 1].word.text.as_str(),
                "join" | "left_join" | "join_some"
            ) =>
            {
                cx.error(MALFORMED, clause.span, "`on` belongs right after a `join`");
            }
            "from" => {
                let message = "a query has one `from`: add tables with `join`";
                cx.error(MALFORMED, clause.span, message);
            }
            _ => {}
        }
    }
    Some((scope, sql))
}

/// `limit`, `offset`, then the unions.
#[allow(clippy::too_many_arguments)]
fn paging(
    cx: &mut Cx,
    scope: &Scope,
    clauses: &[Clause],
    mut text: Sql,
    mut columns: Vec<Out>,
    mut used_scopes: Vec<usize>,
    in_cte: bool,
    guaranteed_non_null_scalar: bool,
) -> Query {
    for word in ["limit", "offset"] {
        for clause in all(clauses, word) {
            let Some(n) = clause.items.first() else {
                continue;
            };
            let v = value(cx, scope, n, Phase::Row);
            cx.checks.push(W::Call("whole", vec![v.w.clone()]));
            text.push(&format!(" {} ", word.to_uppercase()));
            text.append(v.sql);
        }
    }
    let mut has_union = false;
    for clause in clauses.iter().filter(|c| c.word.text.starts_with("union")) {
        has_union = true;
        let Some(sub) = clause.items.first() else {
            continue;
        };
        let Some(right) = subquery(cx, sub) else {
            continue;
        };
        union_columns(cx, &mut columns, &right.columns, sub.span());
        let all = if clause.word.text == "union_all" {
            " ALL"
        } else {
            ""
        };
        if cx.dialect == Dialect::Sqlite || in_cte {
            text.push(&format!(" UNION{all} "));
            text.append(right.sql);
        } else {
            let mut joined = Sql::wrap("(", text, &format!(") UNION{all} ("));
            joined.append(right.sql);
            joined.push(")");
            text = joined;
        }
    }
    if has_union {
        // A union branch may return rows outside the left branch's scopes.
        used_scopes.clear();
    }
    Query {
        sql: text,
        columns,
        is_write: false,
        used_scopes,
        optional_update: None,
        guaranteed_non_null_scalar: guaranteed_non_null_scalar && !has_union,
    }
}

/// In a grouped query a column or spliced `Sql.Expr` outside an aggregate must be grouped.
fn in_groups(cx: &mut Cx, v: &Val, groups: &[Val], span: Span) {
    if groups.iter().any(|g| g.sql == v.sql) {
        return;
    }
    for (expr_text, capture, expr_span) in &v.expr_splices {
        let grouped = groups
            .iter()
            .any(|g| g.expr_splices.iter().any(|(t, _, _)| t == expr_text));
        if !grouped {
            cx.checks.push(W::At(
                Box::new(W::Call(
                    "tested",
                    vec![W::Fact(Box::new(W::Raw(format!("c{capture}"))), *expr_span)],
                )),
                *expr_span,
            ));
        }
    }
    for (alias, column) in &v.bare {
        // Grouping by an expression such as EXISTS groups its result,
        // not every column the expression happens to read.
        let grouped = groups.iter().any(|g| {
            let mut term = &g.w;
            while let W::At(inner, _) = term {
                term = inner;
            }
            matches!(term, W::Column(..) | W::CteColBase(..))
                && g.bare.iter().any(|(a, c)| a == alias && c == column)
        });
        if !grouped {
            let message = format!(
                "`{alias}.{column}` is neither grouped nor aggregated: add it to `group_by` or aggregate it"
            );
            cx.error(UNGROUPED, span, message);
            return;
        }
    }
}
