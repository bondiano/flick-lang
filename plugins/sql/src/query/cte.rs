//! Common Table Expressions (`with name as (sql { … })`, `with name as $(tpl)`,
//! multiple CTEs, and `with recursive name as (sql { … union[_all] … })`).

use std::mem;

use flick_plugin::Span;

use super::null::{Null, NullAtom};
use super::parse::{Clause, E};
use super::select::{select_core, subquery, union_columns};
use super::text::{Sql, quote};
use super::{Alias, Cx, Known, NO_COLUMN, Out, TWICE, Val, W};
use crate::table::MALFORMED;

/// Columns exposed by a CTE to the enclosing query (and recursive branches).
#[derive(Debug, Clone)]
pub enum CteColumns {
    /// Inline CTE (`with name as (sql { … })`): statically known result columns.
    Known(Vec<Out>),
    /// Spliced template CTE (`with name as $(tpl)`): capture index of `tpl`.
    Template(usize),
}

/// A CTE visible in the current query scope.
#[derive(Debug, Clone)]
pub struct CteEntry {
    pub name: String,
    pub columns: CteColumns,
}

/// Elaborate leading `with` / `with recursive` clauses and return the `WITH … `
/// SQL prefix along with the index of the first non-`with` clause.
pub(super) fn leading_with(cx: &mut Cx, clauses: &[Clause]) -> (Sql, usize) {
    let mut idx = 0;
    let mut any_recursive = false;
    let mut defs: Vec<Sql> = Vec::new();
    let mut seen: Vec<String> = Vec::new();
    while let Some(clause) = clauses.get(idx).filter(|c| c.word.text == "with") {
        idx += 1;
        for item in &clause.items {
            let E::Cte {
                name,
                recursive,
                body,
                span,
            } = item
            else {
                continue;
            };
            if *recursive {
                any_recursive = true;
            }
            if seen.contains(&name.text) {
                cx.error(
                    TWICE,
                    name.span,
                    format!("CTE `{}` is declared twice", name.text),
                );
                continue;
            }
            seen.push(name.text.clone());
            if let Some(cte_sql) = elaborate_cte(cx, &name.text, *recursive, body, *span) {
                let mut part = Sql::text(format!("{} AS (", quote(&name.text)));
                part.append(cte_sql);
                part.push(")");
                defs.push(part);
            }
        }
    }
    if defs.is_empty() {
        return (Sql::default(), idx);
    }
    let keyword = if any_recursive {
        "WITH RECURSIVE "
    } else {
        "WITH "
    };
    let mut out = Sql::text(keyword);
    out.append(Sql::join(defs, ", "));
    out.push(" ");
    (out, idx)
}

fn elaborate_cte(cx: &mut Cx, name: &str, recursive: bool, body: &E, span: Span) -> Option<Sql> {
    let inner = match body {
        E::Paren(inner, _) => inner,
        other => other,
    };
    if let E::Capture {
        inner: cap_inner,
        span: cap_span,
    } = inner
    {
        if recursive {
            cx.error(
                MALFORMED,
                *cap_span,
                "`with recursive` expects an inline `(sql { … union[_all] … })` body",
            );
            return None;
        }
        let text = cx.block.text_of(*cap_span).to_owned();
        let k = cx.template(text, *cap_span, *cap_inner);
        cx.checks.push(W::At(
            Box::new(W::Call("tested", vec![W::CteTemplate(k)])),
            *cap_span,
        ));
        cx.ctes.push(CteEntry {
            name: name.to_owned(),
            columns: CteColumns::Template(k),
        });
        return Some(Sql::slot(cx.captures[k].slot));
    }
    let E::Sub(q) = inner else {
        cx.error(
            MALFORMED,
            inner.span(),
            "expected `(sql { … })` or `$(template)` after `as`",
        );
        return None;
    };
    if q.binder.is_some() {
        cx.error(
            MALFORMED,
            q.span,
            "a CTE uses the parameters of its query and names none of its own",
        );
    }
    if recursive {
        return elaborate_recursive_cte(cx, name, q, span);
    }
    let outer = mem::take(&mut cx.outer);
    let sub = select_core(cx, &q.clauses, true);
    cx.outer = outer;
    let sub = sub?;
    if sub.is_write {
        cx.error(MALFORMED, span, "a CTE body must be a `from` query");
        return None;
    }
    cx.ctes.push(CteEntry {
        name: name.to_owned(),
        columns: CteColumns::Known(sub.columns),
    });
    Some(sub.sql)
}

fn elaborate_recursive_cte(
    cx: &mut Cx,
    name: &str,
    q: &super::parse::Query,
    span: Span,
) -> Option<Sql> {
    let union_pos = q
        .clauses
        .iter()
        .position(|c| matches!(c.word.text.as_str(), "union" | "union_all"));
    let Some(pos) = union_pos else {
        cx.error(
            MALFORMED,
            span,
            "`with recursive` requires a `union` or `union_all` recursive branch",
        );
        return None;
    };
    let outer = mem::take(&mut cx.outer);
    let base = select_core(cx, &q.clauses[..pos], true);
    cx.outer = outer;
    let base = base?;
    let mut columns = base.columns;
    let mut text = base.sql;
    let cte_idx = cx.ctes.len();
    cx.ctes.push(CteEntry {
        name: name.to_owned(),
        columns: CteColumns::Known(columns.clone()),
    });
    for clause in &q.clauses[pos..] {
        if !matches!(clause.word.text.as_str(), "union" | "union_all") {
            cx.error(
                MALFORMED,
                clause.span,
                "only `union` or `union_all` clauses may follow the base query of `with recursive`",
            );
            continue;
        }
        let Some(sub_expr) = clause.items.first() else {
            continue;
        };
        let Some(right) = subquery(cx, sub_expr) else {
            continue;
        };
        union_columns(cx, &mut columns, &right.columns, sub_expr.span());
        let kw = if clause.word.text == "union_all" {
            " UNION ALL "
        } else {
            " UNION "
        };
        text.push(kw);
        text.append(right.sql);
    }
    cx.ctes[cte_idx].columns = CteColumns::Known(columns);
    Some(text)
}

/// Resolve a column `column` on CTE alias `alias` (index `cte_idx`).
pub(super) fn cte_column(
    cx: &mut Cx,
    alias: &Alias,
    cte_idx: usize,
    column: &str,
    span: Span,
) -> Val {
    let sql = Sql::text(format!("{}.{}", quote(&alias.name), quote(column)));
    match cx.ctes[cte_idx].columns.clone() {
        CteColumns::Known(cols) => {
            let Some(col) = cols.iter().find(|c| c.label == column) else {
                cx.error(
                    NO_COLUMN,
                    span,
                    format!("`{}` has no column `{column}`", alias.table_name),
                );
                return Val::error();
            };
            let null = if alias.nullable {
                Null::Nullable
            } else {
                col.null.clone()
            };
            Val {
                sql,
                w: col.w.clone(),
                null,
                agg: false,
                bare: vec![(alias.name.clone(), column.to_owned())],
                expr_splices: Vec::new(),
                form: None,
                at: None,
                known: col.known.clone(),
            }
        }
        CteColumns::Template(cap_k) => {
            let null = if alias.nullable {
                Null::Nullable
            } else {
                Null::Dynamic(vec![NullAtom::CteCol(cap_k, column.to_owned())])
            };
            Val {
                sql,
                w: W::CteColBase(cap_k, column.to_owned()),
                null,
                agg: false,
                bare: vec![(alias.name.clone(), column.to_owned())],
                expr_splices: Vec::new(),
                form: None,
                at: None,
                known: Known::Unknown,
            }
        }
    }
}

/// Whether CTE `cte_idx` has column `column` (always `true` for template CTEs,
/// checked later by Flick's record field lookup).
pub(super) fn cte_has_column(cx: &Cx, cte_idx: usize, column: &str) -> bool {
    match &cx.ctes[cte_idx].columns {
        CteColumns::Known(cols) => cols.iter().any(|c| c.label == column),
        CteColumns::Template(_) => true,
    }
}

/// Known column names of CTE `cte_idx` for whole-alias `select alias`.
pub(super) fn cte_known_column_names(cx: &Cx, cte_idx: usize) -> Option<Vec<String>> {
    match &cx.ctes[cte_idx].columns {
        CteColumns::Known(cols) => Some(cols.iter().map(|c| c.label.clone()).collect()),
        CteColumns::Template(_) => None,
    }
}
