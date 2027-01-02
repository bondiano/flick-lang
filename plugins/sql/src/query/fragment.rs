//! Elaboration of reusable `sql scope` and `sql order` fragment blocks.

use super::expr::value;
use super::filters::{OrderEntry, collect_filters, guarded, order_entry};
use super::header::{FragmentKind, FragmentTables, declared_fragment_tables};
use super::parse::{self, E};
use super::select::{alias_of, condition, lookup_table};
use super::text::{Sql, quote};
use super::{Cx, ExprDef, FragmentTarget, OrderDef, Phase, PolyAlias, Scope, ScopeDef, TWICE};
use crate::table::MALFORMED;

/// Build the initial `Scope` and `FragmentTarget` for a `sql scope` or `sql order`.
fn fragment_scope(
    cx: &mut Cx,
    kind: FragmentKind,
    tables: &FragmentTables,
) -> Option<(Scope, FragmentTarget)> {
    match tables {
        FragmentTables::Poly(alias) => {
            let scope = Scope {
                aliases: Vec::new(),
                poly: Some(PolyAlias {
                    name: alias.text.clone(),
                }),
            };
            Some((scope, FragmentTarget::Poly))
        }
        FragmentTables::Explicit(bindings) => {
            let mut scope = Scope::default();
            let mut target = Vec::new();
            let mut names = Vec::new();
            for (alias_tok, path, span) in bindings {
                if names.contains(&alias_tok.text) {
                    cx.error(
                        TWICE,
                        alias_tok.span,
                        format!("the fragment already has a table `{}`", alias_tok.text),
                    );
                    continue;
                }
                let written = path
                    .iter()
                    .map(|w| w.text.as_str())
                    .collect::<Vec<_>>()
                    .join(".");
                let table_name = path.last().map_or(String::new(), |w| w.text.clone());
                let Some(alias) = lookup_table(cx, &alias_tok.text, written, table_name, *span)
                else {
                    continue;
                };
                names.push(alias.name.clone());
                let (table, var) = alias.table_var().expect("table alias");
                target.push((alias.name.clone(), var, table));
                scope.aliases.push(alias);
            }
            Some((scope, FragmentTarget::Concrete(target)))
        }
        FragmentTables::FromSignature => {
            let kw = match kind {
                FragmentKind::Scope => "scope",
                FragmentKind::Order => "order",
                FragmentKind::Expr => "expr",
            };
            let ty_name = match kind {
                FragmentKind::Scope => "Sql.Scope",
                FragmentKind::Order => "Sql.Order",
                FragmentKind::Expr => "Sql.Expr",
            };
            let Some(fields) = declared_fragment_tables(cx.block, kind) else {
                cx.error(
                    MALFORMED,
                    cx.block.whole(),
                    format!(
                        "name the tables: `sql {kw} (a in Table) {{ … }}`, `sql {kw} on row {{ … }}`, or give a `{ty_name}` signature"
                    ),
                );
                return None;
            };
            if fields.is_empty() {
                cx.error(
                    MALFORMED,
                    cx.block.whole(),
                    format!("`{ty_name}` signature declares no table aliases"),
                );
                return None;
            }
            let mut scope = Scope::default();
            let mut target = Vec::new();
            for (alias_name, written) in fields {
                let table_name = written.rsplit('.').next().unwrap_or(&written).to_owned();
                let Some(alias) =
                    lookup_table(cx, &alias_name, written, table_name, cx.block.whole())
                else {
                    continue;
                };
                let (table, var) = alias.table_var().expect("table alias");
                target.push((alias.name.clone(), var, table));
                scope.aliases.push(alias);
            }
            Some((scope, FragmentTarget::Concrete(target)))
        }
    }
}

fn scope_joins(cx: &mut Cx, scope: &mut Scope, clauses: &[parse::Clause]) -> Sql {
    let mut joins = Sql::default();
    let mut names: Vec<String> = scope.aliases.iter().map(|a| a.name.clone()).collect();
    if let Some(poly) = &scope.poly {
        names.push(poly.name.clone());
    }
    for (i, clause) in clauses.iter().enumerate() {
        let word = clause.word.text.as_str();
        match word {
            "join" | "left_join" | "join_some" => {
                let Some(alias) = alias_of(cx, clause) else {
                    continue;
                };
                if names.contains(&alias.name) {
                    cx.error(
                        TWICE,
                        clause.span,
                        format!("the scope already has a table `{}`", alias.name),
                    );
                    continue;
                }
                let keyword = if alias.nullable { "LEFT JOIN" } else { "JOIN" };
                let (table_idx, _) = alias.table_var().expect("table alias");
                let table = &cx.tables[table_idx].shown.sql;
                let prefix = format!(" {keyword} {} AS {} ON ", quote(table), quote(&alias.name));
                names.push(alias.name.clone());
                scope.aliases.push(alias);
                match clauses.get(i + 1) {
                    Some(on) if on.word.text == "on" => {
                        if let Some(cond) = on.items.first() {
                            if word == "join_some" {
                                joins.append(guarded(cx, scope, clause, &prefix, cond));
                            } else {
                                joins.push(&prefix);
                                joins.append(condition(cx, scope, cond, Phase::Row).sql);
                            }
                        }
                    }
                    _ => cx.error(
                        MALFORMED,
                        clause.span,
                        format!("`{word}` needs `on` with the join condition"),
                    ),
                }
                if word == "join_some" {
                    scope.aliases.pop();
                }
            }
            "on" if i == 0
                || !matches!(
                    clauses[i - 1].word.text.as_str(),
                    "join" | "left_join" | "join_some"
                ) =>
            {
                cx.error(MALFORMED, clause.span, "`on` belongs right after a `join`");
            }
            _ => {}
        }
    }
    joins
}

/// Elaborate a `sql scope [...] { … }` block.
pub fn scope_block(
    cx: &mut Cx,
    tables: &FragmentTables,
    parsed: &parse::Query,
) -> Option<ScopeDef> {
    if parsed.clauses.is_empty() {
        cx.error(
            MALFORMED,
            parsed.span,
            "an empty `sql scope` block; use `Sql.Scope.empty` instead",
        );
        return None;
    }
    let allowed = [
        "join",
        "left_join",
        "join_some",
        "on",
        "use",
        "where",
        "where_some",
        "where_when",
        "where_filter",
    ];
    for c in &parsed.clauses {
        if !allowed.contains(&c.word.text.as_str()) {
            cx.error(
                MALFORMED,
                c.span,
                format!("`{}` has no place in a `sql scope` block", c.word.text),
            );
        }
    }
    let (mut scope, target) = fragment_scope(cx, FragmentKind::Scope, tables)?;
    let has_joins = parsed
        .clauses
        .iter()
        .any(|c| matches!(c.word.text.as_str(), "join" | "left_join" | "join_some"));
    let mut joins = scope_joins(cx, &mut scope, &parsed.clauses);
    let (extra_joins, predicates, used_scopes, _) =
        collect_filters(cx, &scope, &parsed.clauses, !has_joins, false);
    if has_joins {
        joins.append(extra_joins);
    }
    Some(ScopeDef {
        joins,
        predicates,
        has_joins,
        used_scopes,
        target,
    })
}

/// Elaborate a `sql order [...] { … }` block.
pub fn order_block(cx: &mut Cx, tables: &FragmentTables, items: &[E]) -> Option<OrderDef> {
    let (scope, target) = fragment_scope(cx, FragmentKind::Order, tables)?;
    let mut out = Vec::new();
    for item in items {
        match order_entry(cx, &scope, item, Phase::Row, false) {
            OrderEntry::Static(v, dir, _) => {
                let mut sql = v.sql;
                sql.push(dir);
                out.push(sql);
            }
            OrderEntry::Dynamic(piece) => out.push(Sql(vec![piece])),
        }
    }
    Some(OrderDef { items: out, target })
}

/// Elaborate a `sql expr [...] { … }` block.
pub fn expr_block(cx: &mut Cx, tables: &FragmentTables, expr: &E) -> Option<ExprDef> {
    let (scope, target) = fragment_scope(cx, FragmentKind::Expr, tables)?;
    let val = value(cx, &scope, expr, Phase::Row);
    Some(ExprDef {
        sql: val.sql,
        w: val.w,
        null: val.null,
        target,
    })
}
