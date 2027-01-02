//! `insert_into T values { … }`, `update T set/set_some/set_patch { … } where …`
//! and `delete_from T where …`, each with an optional `returning`: the table's
//! name is its alias, `Users.id`.

use flick_plugin::{Span, TokenKind};

use super::conflict::on_conflict;
use super::expr::{column_of, value};
use super::filters::write_filters;
use super::parse::{Clause, E};
use super::select::{all, misplaced, projection, table_alias};
use super::text::{Piece, Sql, quote};
use super::{
    Alias, At, CaptureRole, Cx, Form, GENERATED, MISSING, NO_COLUMN, NON_NULL, OptionalUpdate,
    Phase, Query, Scope, TWICE, W,
};
use crate::table::MALFORMED;

/// `insert_into T values { … }`, `update T set { … } where …` and
/// `delete_from T where …`, each with an optional `returning`.
fn write_allowed(word: &str) -> &'static [&'static str] {
    match word {
        "insert_into" => &[
            "values",
            "on_conflict",
            "do_nothing",
            "do_update",
            "set",
            "where",
            "returning",
        ],
        "update" => &[
            "set",
            "set_some",
            "set_patch",
            "where",
            "where_all",
            "where_some",
            "where_when",
            "where_filter",
            "use",
            "returning",
        ],
        _ => &[
            "where",
            "where_all",
            "where_some",
            "where_when",
            "where_filter",
            "use",
            "returning",
        ],
    }
}

#[inline(never)]
pub fn write(cx: &mut Cx, clauses: &[Clause]) -> Option<Query> {
    let (word, head) = (clauses[0].word.text.as_str(), &clauses[0]);
    misplaced(cx, clauses, write_allowed(word), &format!("`{word}`"));
    let table = head.items.first()?;
    let name = match table {
        E::Path(words, _) => (words.iter().rev())
            .find(|w| w.kind == TokenKind::Con)
            .map_or_else(|| "t".to_owned(), |w| w.text.clone()),
        _ => "t".to_owned(),
    };
    let alias = table_alias(cx, &name, table)?;
    let Some((table_idx, _)) = alias.table_var() else {
        cx.error(
            MALFORMED,
            table.span(),
            format!("`{word}` requires a `sql table`, not a CTE"),
        );
        return None;
    };
    let sql_name = &cx.tables[table_idx].shown.sql;
    let target = format!("{} AS {}", quote(sql_name), quote(&alias.name));
    let scope = Scope {
        aliases: vec![alias],
        poly: None,
    };
    if word == "update" {
        return update_statement(cx, clauses, &scope, &target);
    }
    let mut text = match word {
        "insert_into" => {
            let Some(values) = all(clauses, "values").next() else {
                cx.error(MALFORMED, head.span, "`insert_into` needs `values { … }`");
                return None;
            };
            let mut seen = Vec::new();
            let given = assignments(cx, &scope, values, &mut seen);
            required(cx, &scope.aliases[0], &given, values.span);
            let names: Vec<String> = given.iter().map(|(c, _)| quote(c)).collect();
            let mut sql = Sql::text(format!(
                "INSERT INTO {target} ({}) VALUES (",
                names.join(", ")
            ));
            sql.append(Sql::join(given.into_iter().map(|(_, v)| v), ", "));
            sql.push(")");
            sql.append(on_conflict(cx, &scope, clauses));
            sql
        }
        _ => Sql::text(format!("DELETE FROM {target}")),
    };
    let mut used_scopes = Vec::new();
    if word != "insert_into" {
        let (where_sql, scopes) = write_filters(cx, &scope, clauses);
        used_scopes = scopes;
        text.append(where_sql);
    }
    let mut columns = Vec::new();
    if let Some(returning) = all(clauses, "returning").next() {
        let items = projection(cx, &scope, returning, Phase::Row);
        text.push(" RETURNING ");
        text.append(Sql::join(items.iter().map(|i| i.1.clone()), ", "));
        columns = items.into_iter().map(|i| i.0).collect();
    }
    Some(Query {
        sql: text,
        columns,
        is_write: true,
        used_scopes,
        optional_update: None,
        guaranteed_non_null_scalar: false,
    })
}

fn collect_update_sets(
    cx: &mut Cx,
    clauses: &[Clause],
    scope: &Scope,
) -> Option<(Vec<Sql>, usize, usize)> {
    let mut seen: Vec<String> = Vec::new();
    let mut sets: Vec<Sql> = Vec::new();
    let mut has_set_clause = false;
    let mut unconditional = 0usize;
    let mut conditional = 0usize;
    for clause in clauses {
        match clause.word.text.as_str() {
            "set" => {
                has_set_clause = true;
                let given = assignments(cx, scope, clause, &mut seen);
                if given.is_empty() && cx.wrong.is_empty() {
                    cx.error(
                        MALFORMED,
                        clause.span,
                        "`set` must assign at least one column",
                    );
                }
                for (c, v) in given {
                    let mut s = Sql::text(format!("{} = ", quote(&c)));
                    s.append(v);
                    sets.push(s);
                    unconditional += 1;
                }
            }
            "set_some" | "set_patch" => {
                has_set_clause = true;
                let patch = clause.word.text == "set_patch";
                let given = conditional_assignments(cx, scope, clause, &mut seen, patch);
                if given.is_empty() && cx.wrong.is_empty() {
                    cx.error(
                        MALFORMED,
                        clause.span,
                        format!("`{}` must list at least one column", clause.word.text),
                    );
                }
                conditional += given.len();
                sets.extend(given);
            }
            _ => {}
        }
    }
    if !has_set_clause {
        cx.error(
            MALFORMED,
            clauses[0].span,
            "`update` needs `set { … }`, `set_some { … }`, or `set_patch { … }`",
        );
        return None;
    }
    (unconditional > 0 || conditional > 0).then_some((sets, unconditional, conditional))
}

fn update_statement(cx: &mut Cx, clauses: &[Clause], scope: &Scope, target: &str) -> Option<Query> {
    let (sets, unconditional, conditional) = collect_update_sets(cx, clauses, scope)?;
    let (where_sql, used_scopes) = write_filters(cx, scope, clauses);
    let mut suffix = where_sql;
    let mut columns = Vec::new();
    if let Some(returning) = all(clauses, "returning").next() {
        let items = projection(cx, scope, returning, Phase::Row);
        suffix.push(" RETURNING ");
        suffix.append(Sql::join(items.iter().map(|i| i.1.clone()), ", "));
        columns = items.into_iter().map(|i| i.0).collect();
    }
    let prefix = Sql::text(format!("UPDATE {target} SET "));
    if unconditional == 0 {
        return Some(Query {
            sql: Sql::default(),
            columns,
            is_write: true,
            used_scopes,
            optional_update: Some(OptionalUpdate {
                prefix,
                sets,
                suffix,
            }),
            guaranteed_non_null_scalar: false,
        });
    }
    let mut sql = prefix;
    if conditional > 0 {
        sql.0.push(Piece::Sets(sets));
    } else {
        sql.append(Sql::join(sets, ", "));
    }
    sql.append(suffix);
    Some(Query {
        sql,
        columns,
        is_write: true,
        used_scopes,
        optional_update: None,
        guaranteed_non_null_scalar: false,
    })
}

/// Conditional `set_some { col = $opt }` or three-state `set_patch { col = $patch }`.
fn conditional_assignments(
    cx: &mut Cx,
    scope: &Scope,
    clause: &Clause,
    seen: &mut Vec<String>,
    patch: bool,
) -> Vec<Sql> {
    let alias = scope.aliases[0].clone();
    let Some(E::Record(fields, _)) = clause.items.first() else {
        cx.error(
            MALFORMED,
            clause.span,
            "expected a record `{ column = $value; … }`",
        );
        return Vec::new();
    };
    let mut out = Vec::new();
    for (label, value_of) in fields {
        if let Some(piece) = conditional_field(cx, &alias, label, value_of, seen, patch) {
            out.push(Sql(vec![piece]));
        }
    }
    out
}

fn conditional_field(
    cx: &mut Cx,
    alias: &super::Alias,
    label: &super::parse::Tok,
    value_of: &E,
    seen: &mut Vec<String>,
    patch: bool,
) -> Option<Piece> {
    let span = Span {
        start: label.span.start,
        end: value_of.span().end,
    };
    let name = label.text.clone();
    let (table_idx, _) = alias.table_var().expect("write target is a table");
    let Some(col) = cx
        .columns(table_idx)
        .iter()
        .find(|c| c.name == name)
        .cloned()
    else {
        cx.error(
            NO_COLUMN,
            span,
            format!("`{}` has no column `{name}`", alias.table_name),
        );
        return None;
    };
    if seen.contains(&name) {
        cx.error(TWICE, span, format!("`{name}` is given twice"));
        return None;
    }
    seen.push(name.clone());
    if col.write == "Generated" {
        cx.error(
            GENERATED,
            span,
            format!("the database generates `{name}`: it cannot be written"),
        );
        return None;
    }
    if patch && !col.nullable {
        cx.error(
            NON_NULL,
            span,
            format!(
                "`{name}` is `NonNull`; `set_patch` requires a `Sql.Nullable` column (use `set_some` instead)"
            ),
        );
        return None;
    }
    let E::Capture {
        inner,
        span: cap_span,
    } = value_of
    else {
        let msg = if patch {
            "`set_patch` expects a `Sql.Patch` capture with `$`"
        } else {
            "`set_some` expects an `Option` capture with `$`"
        };
        cx.error(MALFORMED, value_of.span(), msg);
        return None;
    };
    let form = Form::Table {
        table: table_idx,
        column: name.clone(),
        via: col.via,
    };
    let role = if patch {
        CaptureRole::SetPatch
    } else {
        CaptureRole::SetOpt
    };
    let k = cx.typed_capture(
        role,
        cx.block.text_of(*cap_span).to_owned(),
        *cap_span,
        *inner,
        form,
    );
    let column = column_of(cx, alias, &name);
    let helper = if patch { "patch_of" } else { "opt_of" };
    cx.checks.push(W::At(
        Box::new(W::Call(helper, vec![column.w, W::Raw(format!("c{k}"))])),
        *cap_span,
    ));
    let slot = cx.captures[k].slot;
    Some(if patch {
        Piece::SetPatch {
            capture: k,
            column: name,
            slot,
        }
    } else {
        Piece::SetOpt {
            capture: k,
            column: name,
            slot,
        }
    })
}

/// The fields of `values { … }` or `set { … }`: each a column the database
/// does not generate, with a value of its type.
pub(super) fn assignments(
    cx: &mut Cx,
    scope: &Scope,
    clause: &Clause,
    seen: &mut Vec<String>,
) -> Vec<(String, Sql)> {
    let alias = scope.aliases[0].clone();
    let Some(E::Record(fields, _)) = clause.items.first() else {
        cx.error(
            MALFORMED,
            clause.span,
            "expected a record `{ column = value; … }`",
        );
        return Vec::new();
    };
    let mut given: Vec<(String, Sql)> = Vec::new();
    for (label, value_of) in fields {
        let span = Span {
            start: label.span.start,
            end: value_of.span().end,
        };
        let name = label.text.clone();
        let (table_idx, _) = alias.table_var().expect("write target is a table");
        let Some(col) = cx
            .columns(table_idx)
            .iter()
            .find(|c| c.name == name)
            .cloned()
        else {
            let message = format!("`{}` has no column `{name}`", alias.table_name);
            cx.error(NO_COLUMN, span, message);
            continue;
        };
        if seen.contains(&name) {
            cx.error(TWICE, span, format!("`{name}` is given twice"));
            continue;
        }
        seen.push(name.clone());
        if col.write == "Generated" {
            let message = format!("the database generates `{name}`: it cannot be written");
            cx.error(GENERATED, span, message);
            continue;
        }
        let v = value(cx, scope, value_of, Phase::Row);
        let column = column_of(cx, &alias, &name);
        cx.checks
            .push(W::Call("equal", vec![column.w, v.w.clone()]));
        let form = Form::Table {
            table: table_idx,
            column: name.clone(),
            via: col.via,
        };
        match v.at {
            Some(At::Param(i)) => {
                cx.params[i].nullable |= col.nullable;
                cx.params[i].form.get_or_insert(form);
            }
            Some(At::Capture(i)) => {
                cx.captures[i].form.get_or_insert(form);
            }
            _ => {}
        }
        given.push((name, v.sql));
    }
    given
}

/// Every required column has a value.
fn required(cx: &mut Cx, alias: &Alias, given: &[(String, Sql)], span: Span) {
    let (table_idx, _) = alias.table_var().expect("write target is a table");
    let missing: Vec<String> = (cx.columns(table_idx).iter())
        .filter(|c| c.write == "Required" && !given.iter().any(|(g, _)| *g == c.name))
        .map(|c| format!("`{}`", c.name))
        .collect();
    if !missing.is_empty() {
        let message = format!(
            "the insert misses the required column {}",
            missing.join(", ")
        );
        cx.error(MISSING, span, message);
    }
}
