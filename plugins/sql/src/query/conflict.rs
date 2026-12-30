//! `on_conflict [(Table.col, …)] [where pred] do_nothing` and
//! `on_conflict (Table.col, …) [where pred] do_update set { … } [where pred]`
//! for PostgreSQL and SQLite `insert_into` statements.

use std::ops::Range;

use flick_plugin::{Span, TokenKind};

use super::parse::{Clause, E};
use super::select::condition;
use super::text::{Sql, quote};
use super::write::assignments;
use super::{Alias, AliasSql, CONFLICT_TARGET, Cx, NO_COLUMN, NO_TABLE, Phase, Scope, TWICE};
use crate::table::MALFORMED;

/// Validate and render any `on_conflict` clause chain inside an `insert_into`
/// statement. Returns the SQL fragment appended after `VALUES (…)` (before
/// `RETURNING`).
pub(super) fn on_conflict(cx: &mut Cx, scope: &Scope, clauses: &[Clause]) -> Sql {
    let Some(start) = clauses.iter().position(|c| c.word.text == "on_conflict") else {
        reject_misplaced(cx, clauses, 0..0, "belongs inside `on_conflict`");
        return Sql::default();
    };
    if let Some(extra) = clauses[start + 1..]
        .iter()
        .find(|c| c.word.text == "on_conflict")
    {
        cx.error(
            TWICE,
            extra.span,
            "an `insert_into` has at most one `on_conflict` clause",
        );
        return Sql::default();
    }
    let alias = &scope.aliases[0];
    let target_clause = &clauses[start];
    let targets = conflict_targets(cx, alias, target_clause);

    let mut i = start + 1;
    let target_where = target_index_where(cx, alias, &targets, clauses, &mut i);

    let Some(action) = clauses.get(i) else {
        cx.error(
            MALFORMED,
            target_clause.span,
            "`on_conflict` must be followed by `do_nothing` or `do_update set { … }`",
        );
        return Sql::default();
    };
    let mut sql = Sql::text(" ON CONFLICT");
    if !targets.is_empty() {
        let quoted: Vec<String> = targets.iter().map(|c| quote(c)).collect();
        sql.push(&format!(" ({})", quoted.join(", ")));
    }
    if let Some(pred) = target_where {
        sql.push(" WHERE ");
        sql.append(pred);
    }

    match action.word.text.as_str() {
        "do_nothing" => {
            sql.push(" DO NOTHING");
            i += 1;
        }
        "do_update" => {
            i = do_update(cx, alias, &targets, clauses, i, &mut sql);
        }
        _ => {
            cx.error(
                MALFORMED,
                action.span,
                "`on_conflict` must be followed by `do_nothing` or `do_update set { … }`",
            );
            return Sql::default();
        }
    }

    reject_misplaced(cx, clauses, start..i, "has no place here in `insert_into`");
    sql
}

fn reject_misplaced(cx: &mut Cx, clauses: &[Clause], allowed: Range<usize>, msg: &str) {
    for (idx, c) in clauses.iter().enumerate() {
        if !allowed.contains(&idx)
            && matches!(
                c.word.text.as_str(),
                "do_nothing" | "do_update" | "set" | "where"
            )
        {
            cx.error(
                MALFORMED,
                c.span,
                format!("`{}` in `insert_into` {msg}", c.word.text),
            );
        }
    }
}

fn target_index_where(
    cx: &mut Cx,
    alias: &Alias,
    targets: &[String],
    clauses: &[Clause],
    i: &mut usize,
) -> Option<Sql> {
    let c = clauses.get(*i).filter(|c| c.word.text == "where")?;
    *i += 1;
    if targets.is_empty() {
        cx.error(
            MALFORMED,
            c.span,
            "`on_conflict … where` requires conflict target columns: `on_conflict (Table.col, …)`",
        );
        return None;
    }
    let unqual_scope = Scope {
        aliases: vec![Alias {
            sql: AliasSql::Unqualified,
            ..alias.clone()
        }],
        poly: None,
    };
    let preds: Vec<Sql> = c
        .items
        .iter()
        .map(|e| condition(cx, &unqual_scope, e, Phase::Row).sql)
        .collect();
    Some(Sql::join(preds, " AND "))
}

/// Validate and append `DO UPDATE SET … [WHERE …]` to `sql`, returning the
/// index of the first clause after the `do_update` chain.
fn do_update(
    cx: &mut Cx,
    alias: &Alias,
    targets: &[String],
    clauses: &[Clause],
    mut i: usize,
    sql: &mut Sql,
) -> usize {
    let action = &clauses[i];
    if targets.is_empty() {
        cx.error(
            MALFORMED,
            action.span,
            "`do_update` requires conflict target columns: `on_conflict (Table.col, …)`",
        );
    }
    i += 1;
    let Some(set_clause) = clauses.get(i).filter(|c| c.word.text == "set") else {
        cx.error(
            MALFORMED,
            action.span,
            "`do_update` must be followed by `set { … }`",
        );
        return i;
    };
    let update_scope = Scope {
        aliases: vec![
            alias.clone(),
            Alias {
                name: "excluded".to_owned(),
                sql: AliasSql::Excluded,
                ..alias.clone()
            },
        ],
        poly: None,
    };
    let mut seen = Vec::new();
    let given = assignments(cx, &update_scope, set_clause, &mut seen);
    if given.is_empty() && cx.wrong.is_empty() {
        cx.error(
            MALFORMED,
            set_clause.span,
            "`do_update set` must assign at least one column",
        );
    }
    sql.push(" DO UPDATE SET ");
    let parts = given.into_iter().map(|(c, v)| {
        let mut s = Sql::text(format!("{} = ", quote(&c)));
        s.append(v);
        s
    });
    sql.append(Sql::join(parts, ", "));
    i += 1;
    if let Some(where_clause) = clauses.get(i)
        && where_clause.word.text == "where"
    {
        let preds: Vec<Sql> = where_clause
            .items
            .iter()
            .map(|e| condition(cx, &update_scope, e, Phase::Row).sql)
            .collect();
        sql.push(" WHERE ");
        sql.append(Sql::join(preds, " AND "));
        i += 1;
    }
    i
}

/// Extract and validate `on_conflict (Table.col, …)` target columns against
/// the table's columns and declared PK/UNIQUE constraints (when declared).
fn conflict_targets(cx: &mut Cx, alias: &Alias, clause: &Clause) -> Vec<String> {
    if clause.items.is_empty() {
        return Vec::new();
    }
    let mut cols: Vec<String> = Vec::new();
    let mut ok = true;
    for item in &clause.items {
        let Some(col) = target_column(cx, alias, item) else {
            ok = false;
            continue;
        };
        if cols.contains(&col) {
            cx.error(
                TWICE,
                item.span(),
                format!("`{col}` is listed twice in `on_conflict`"),
            );
            ok = false;
            continue;
        }
        cols.push(col);
    }
    if ok && !cols.is_empty() {
        validate_unique_key(cx, alias, &cols, clause.span);
    }
    cols
}

fn target_column(cx: &mut Cx, alias: &Alias, item: &E) -> Option<String> {
    let E::Path(words, span) = item else {
        cx.error(
            MALFORMED,
            item.span(),
            "`on_conflict` expects target columns of the inserted table",
        );
        return None;
    };
    let col = match &words[..] {
        [single] if single.kind == TokenKind::Ident => single.text.as_str(),
        [tbl, col] if col.kind == TokenKind::Ident => {
            if tbl.text != alias.name {
                cx.error(
                    NO_TABLE,
                    tbl.span,
                    format!(
                        "`{}` is not the inserted table `{}`",
                        tbl.text, alias.table_name
                    ),
                );
                return None;
            }
            col.text.as_str()
        }
        _ => {
            cx.error(
                MALFORMED,
                *span,
                "`on_conflict` expects target columns like `Table.column`",
            );
            return None;
        }
    };
    let (table_idx, _) = alias.table_var().expect("insert target is a table");
    if !cx.columns(table_idx).iter().any(|c| c.name == col) {
        cx.error(
            NO_COLUMN,
            *span,
            format!("`{}` has no column `{col}`", alias.table_name),
        );
        return None;
    }
    Some(col.to_owned())
}

fn validate_unique_key(cx: &mut Cx, alias: &Alias, cols: &[String], span: Span) {
    let (table_idx, _) = alias.table_var().expect("insert target is a table");
    let keys = &cx.tables[table_idx].shown.unique_keys;
    if keys.is_empty() {
        return;
    }
    let mut target_sorted: Vec<&str> = cols.iter().map(String::as_str).collect();
    target_sorted.sort_unstable();
    let matched = keys.iter().any(|key| {
        if key.len() != target_sorted.len() {
            return false;
        }
        let mut key_sorted: Vec<&str> = key.iter().map(String::as_str).collect();
        key_sorted.sort_unstable();
        key_sorted == target_sorted
    });
    if !matched {
        let declared: Vec<String> = keys.iter().map(|k| format!("({})", k.join(", "))).collect();
        cx.error(
            CONFLICT_TARGET,
            span,
            format!(
                "`{}` has no `primary key` or `unique` constraint on ({}); declared: {}",
                alias.table_name,
                cols.join(", "),
                declared.join(", ")
            ),
        );
    }
}
