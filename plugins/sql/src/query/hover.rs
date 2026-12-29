//! What an editor shows in a query: what a clause word or a function does,
//! and the row of a table, an alias or the type of a column, from the type
//! of `Sql.Derive.columns T.table` the code gives each table it reads.

use flick_plugin::{Block, Fact, Hover, Span};

use super::parse::{self, E, Query, Tok};
use super::{BlockHeader, FragmentKind, FragmentTables, parse_header};

/// The clause words, with what each does.
pub const CLAUSES: [(&str, &str); 33] = [
    (
        "with",
        "Introduces one or more CTEs: `with name as (sql { … })`, `with name as $(tpl)`, or `with recursive name as (sql { … union[_all] … })`.",
    ),
    ("distinct", "Removes duplicate rows from the result set."),
    (
        "distinct_on",
        "PostgreSQL `DISTINCT ON (…)`: keeps the first row for each unique value of the expressions.",
    ),
    ("from", "Introduces a table alias: `from alias in Table`."),
    ("join", "Joins a table; followed by `on condition`."),
    (
        "left_join",
        "Left join: the joined columns may be NULL and read as Option values.",
    ),
    (
        "on",
        "The join condition, checked against the aliases introduced so far.",
    ),
    (
        "use",
        "Splices a checked `Sql.Scope` or `Sql.JoinScope`: `use $(scope)` or `use alias with $(scope)`.",
    ),
    ("where", "Filters rows before grouping."),
    (
        "where_all",
        "Explicit opt-in for an unfiltered `update` or `delete_from` affecting every row.",
    ),
    (
        "where_some",
        "Includes the condition only for Some: `where_some $name, u.name == $name`.",
    ),
    (
        "where_when",
        "Includes the condition only when a Bool capture is true: `where_when $active, u.active`.",
    ),
    (
        "where_filter",
        "Applies a three-state `Sql.Filter` (`Any | IsNull | Equal`) to a nullable column.",
    ),
    (
        "join_some",
        "Joins only for Some: `join_some a in Accounts, $owner on a.user_id == $owner`. The alias is local to `on`.",
    ),
    (
        "select",
        "The result row: `select { label = alias.column }`, columns, or a whole alias.",
    ),
    ("group_by", "Groups rows by these expressions."),
    ("having", "Filters groups; aggregate functions are allowed."),
    (
        "order_by",
        "Orders results; use `asc`/`desc` on columns or splice a typed `Sql.Order` with `order_by $(sort)`.",
    ),
    ("limit", "Limits the number of result rows."),
    ("offset", "Skips result rows."),
    (
        "union",
        "Combines queries with the same result columns, removing duplicates.",
    ),
    (
        "union_all",
        "Combines queries with the same result columns, keeping duplicates.",
    ),
    (
        "insert_into",
        "Inserts into a table with `values { column = value }`.",
    ),
    ("values", "The column values to insert."),
    (
        "on_conflict",
        "Handles unique/primary-key conflicts on `insert_into`: `on_conflict (T.col, …) do_nothing | do_update set { … }`.",
    ),
    ("do_nothing", "Skips conflicting rows inside `on_conflict`."),
    (
        "do_update",
        "Updates conflicting rows inside `on_conflict`; followed by `set { … }` (with `excluded.<col>` in scope).",
    ),
    (
        "update",
        "Updates a table with `set`, `set_some`, or `set_patch`.",
    ),
    ("set", "The unconditional column values to update."),
    (
        "set_some",
        "Updates columns whose captured `Option` values are `Some`.",
    ),
    (
        "set_patch",
        "Applies three-state `Sql.Patch` (`Keep | Set | SetNull`) updates to nullable columns.",
    ),
    ("delete_from", "Deletes rows from a table."),
    (
        "returning",
        "The result row of an insert, update or delete.",
    ),
];

/// The functions a query may call, with what each does.
pub const FUNCTIONS: [(&str, &str); 20] = [
    ("is_null", "Tests whether a SQL value is NULL."),
    ("is_not_null", "Tests whether a SQL value is not NULL."),
    (
        "is_not_distinct_from",
        "Null-safe equality of two SQL values.",
    ),
    ("coalesce", "The first non-NULL value."),
    (
        "like",
        "Case-sensitive SQL `LIKE` pattern match (`like a.title $p` or `a.title like $p`).",
    ),
    (
        "ilike",
        "PostgreSQL case-insensitive `ILIKE` pattern match (`ilike a.title $p` or `a.title ilike $p`).",
    ),
    ("count", "Counts non-NULL values in a group."),
    ("count_all", "Counts all rows in a group; result: BigInt."),
    ("sum", "The sum of a group's values."),
    ("avg", "The average of a group's values."),
    ("min", "The minimum of a group's values."),
    ("max", "The maximum of a group's values."),
    (
        "row_number",
        "Window function: sequential row number within each partition (`row_number () over (…)`).",
    ),
    (
        "rank",
        "Window function: rank with gaps for ties (`rank () over (…)`).",
    ),
    (
        "dense_rank",
        "Window function: rank without gaps for ties (`dense_rank () over (…)`).",
    ),
    (
        "lag",
        "Window function: value from an earlier row in the partition (`lag expr [offset [default]] over (…)`).",
    ),
    (
        "lead",
        "Window function: value from a later row in the partition (`lead expr [offset [default]] over (…)`).",
    ),
    (
        "exists",
        "Tests whether a subquery returns any rows. An inline query may refer to enclosing aliases.",
    ),
    (
        "in_list",
        "Tests a column against a list of its values, using the column's codec.",
    ),
    ("is_in", "Tests membership in a single-column subquery."),
];

fn md(code: &str, lang: &str, note: &str) -> String {
    if note.is_empty() {
        format!("```{lang}\n{code}\n```")
    } else {
        format!("```{lang}\n{code}\n```\n\n{note}")
    }
}

/// An alias of the block: its name, the span of its table and whether a
/// left join makes it nullable.
struct Named<'q> {
    alias: &'q Tok,
    table: Span,
    nullable: bool,
}

pub(super) fn parsed(block: &Block) -> Option<Query> {
    let toks = parse::tokens(block, block.body().rest());
    parse::query(None, &toks, block.whole()).ok()
}

/// Every alias of `q` and its subqueries, and every table it names.
fn aliases<'q>(q: &'q Query, out: &mut Vec<Named<'q>>, tables: &mut Vec<Span>) {
    for c in &q.clauses {
        let writes = matches!(
            c.word.text.as_str(),
            "insert_into" | "update" | "delete_from"
        );
        if let (Some(alias), Some(table)) = (&c.alias, c.items.first()) {
            out.push(Named {
                alias,
                table: table.span(),
                nullable: c.word.text == "left_join",
            });
            tables.push(table.span());
        } else if writes && let Some(E::Path(words, span)) = c.items.first() {
            if let Some(last) = words.last() {
                out.push(Named {
                    alias: last,
                    table: *span,
                    nullable: false,
                });
            }
            tables.push(*span);
        }
        for e in &c.items {
            subqueries(e, out, tables);
        }
    }
}

fn subqueries<'q>(e: &'q E, out: &mut Vec<Named<'q>>, tables: &mut Vec<Span>) {
    match e {
        E::Sub(q) => aliases(q, out, tables),
        E::Paren(inner, _) | E::Not(inner, _) | E::Neg(inner, _) => subqueries(inner, out, tables),
        E::Binary(_, l, r, _) => {
            subqueries(l, out, tables);
            subqueries(r, out, tables);
        }
        E::Apply(_, args, _) | E::FnCall { args, .. } => {
            for a in args {
                subqueries(a, out, tables);
            }
        }
        E::Record(fields, _) => fields.iter().for_each(|(_, v)| subqueries(v, out, tables)),
        E::Case {
            branches, else_, ..
        } => {
            for (c, v) in branches {
                subqueries(c, out, tables);
                subqueries(v, out, tables);
            }
            if let Some(el) = else_ {
                subqueries(el, out, tables);
            }
        }
        E::Filter { agg, cond, .. } => {
            subqueries(agg, out, tables);
            subqueries(cond, out, tables);
        }
        E::Over { func, spec, .. } => {
            subqueries(func, out, tables);
            spec.partition_by
                .iter()
                .for_each(|p| subqueries(p, out, tables));
            spec.order_by
                .iter()
                .for_each(|o| subqueries(o, out, tables));
        }
        E::Cte { body, .. } => subqueries(body, out, tables),
        E::Path(..) | E::Capture { .. } | E::Literal(_) | E::Unit(_) => {}
    }
}

fn walk_paths<'q>(e: &'q E, out: &mut Vec<&'q [Tok]>) {
    match e {
        E::Path(words, _) => out.push(words),
        E::Sub(q) => paths(q, out),
        E::Paren(inner, _) | E::Not(inner, _) | E::Neg(inner, _) => walk_paths(inner, out),
        E::Binary(_, l, r, _) => {
            walk_paths(l, out);
            walk_paths(r, out);
        }
        E::Apply(_, args, _) | E::FnCall { args, .. } => {
            for a in args {
                walk_paths(a, out);
            }
        }
        E::Record(fields, _) => fields.iter().for_each(|(_, v)| walk_paths(v, out)),
        E::Case {
            branches, else_, ..
        } => {
            for (c, v) in branches {
                walk_paths(c, out);
                walk_paths(v, out);
            }
            if let Some(el) = else_ {
                walk_paths(el, out);
            }
        }
        E::Filter { agg, cond, .. } => {
            walk_paths(agg, out);
            walk_paths(cond, out);
        }
        E::Over { func, spec, .. } => {
            walk_paths(func, out);
            spec.partition_by.iter().for_each(|p| walk_paths(p, out));
            spec.order_by.iter().for_each(|o| walk_paths(o, out));
        }
        E::Cte { body, .. } => walk_paths(body, out),
        E::Capture { .. } | E::Literal(_) | E::Unit(_) => {}
    }
}

/// The paths of `q`, with the clause word they stand in.
fn paths<'q>(q: &'q Query, out: &mut Vec<&'q [Tok]>) {
    for c in &q.clauses {
        c.items.iter().for_each(|e| walk_paths(e, out));
    }
}

/// The columns of the table at `span`, from the fact of its columns: each
/// label and the type of its values.
fn columns(facts: &[Fact], span: Span) -> Option<Vec<(String, String)>> {
    let fact = facts.iter().find(|f| f.span == span)?;
    let fields = fact.fields.as_ref()?;
    Some(
        (fields.iter())
            .map(|f| (f.label.clone(), value_type(&f.ty.shown)))
            .collect(),
    )
}

/// `T` of `Column T NonNull w`, `Option T` of `Column T Nullable w`.
fn value_type(column: &str) -> String {
    let inner = column.strip_prefix("Column ").unwrap_or(column);
    let words: Vec<&str> = inner.rsplitn(3, ' ').collect();
    let [_, null, ty] = words[..] else {
        return column.to_owned();
    };
    if null == "Nullable" {
        option(ty)
    } else {
        ty.to_owned()
    }
}

pub(super) fn option(ty: &str) -> String {
    if ty.contains(' ') && !ty.starts_with('(') {
        format!("Option ({ty})")
    } else {
        format!("Option {ty}")
    }
}

pub(super) fn row(columns: &[(String, String)], nullable: bool) -> String {
    let fields: Vec<String> = (columns.iter())
        .map(|(l, t)| {
            let t = if nullable && !t.starts_with("Option ") {
                option(t)
            } else {
                t.clone()
            };
            format!("{l} : {t}")
        })
        .collect();
    format!("{{ {} }}", fields.join("; "))
}

fn push_header_tables<'a>(
    header_tables: &'a FragmentTables,
    named: &mut Vec<Named<'a>>,
    tables: &mut Vec<Span>,
) {
    if let FragmentTables::Explicit(bindings) = header_tables {
        for (alias, _, span) in bindings {
            named.push(Named {
                alias,
                table: *span,
                nullable: false,
            });
            tables.push(*span);
        }
    }
}

/// What the editor shows at `offset` of the query, scope, or order `block`.
pub fn hover(block: &Block, offset: u32, facts: &[Fact]) -> Option<Hover> {
    let header = parse_header(block).ok()?;
    let toks = parse::tokens(block, block.body().rest());
    let t = toks
        .iter()
        .find(|t| t.span.start <= offset && offset < t.span.end)?;
    let at = |markdown: String| {
        Some(Hover {
            markdown,
            span: t.span,
        })
    };
    if let Some((_, doc)) = CLAUSES.iter().find(|(w, _)| *w == t.text) {
        return at(md(&t.text, "sql", doc));
    }
    if let Some((_, doc)) = FUNCTIONS.iter().find(|(w, _)| *w == t.text) {
        return at(md(&t.text, "sql", doc));
    }
    let mut named = Vec::new();
    let mut tables = Vec::new();
    let mut all = Vec::new();
    let order_items;
    let expr_ast;
    let query_ast;
    match &header {
        BlockHeader::Fragment(FragmentKind::Order, header_tables) => {
            push_header_tables(header_tables, &mut named, &mut tables);
            order_items = parse::order_items(&toks, block.whole()).ok()?;
            for e in &order_items {
                walk_paths(e, &mut all);
            }
        }
        BlockHeader::Fragment(FragmentKind::Expr, header_tables) => {
            push_header_tables(header_tables, &mut named, &mut tables);
            expr_ast = parse::expr_body(&toks, block.whole()).ok()?;
            subqueries(&expr_ast, &mut named, &mut tables);
            walk_paths(&expr_ast, &mut all);
        }
        _ => {
            if let BlockHeader::Fragment(_, header_tables) = &header {
                push_header_tables(header_tables, &mut named, &mut tables);
            }
            query_ast = parsed(block)?;
            aliases(&query_ast, &mut named, &mut tables);
            paths(&query_ast, &mut all);
        }
    }
    if let Some(table) = tables.iter().find(|s| s.start <= offset && offset < s.end) {
        let cols = columns(facts, *table)?;
        return at(md(
            &format!("{} : {}", block.text_of(*table), row(&cols, false)),
            "flick",
            "",
        ));
    }
    if let Some(n) = named.iter().find(|n| n.alias.span == t.span) {
        let cols = columns(facts, n.table)?;
        return at(md(
            &format!("{} : {}", t.text, row(&cols, n.nullable)),
            "flick",
            "",
        ));
    }
    let words = all.iter().find(|w| w.iter().any(|x| x.span == t.span))?;
    let binder = match &header {
        BlockHeader::Query(Some(b)) => Some(b.text.as_str()),
        _ => None,
    };
    hover_path(words, t, offset, binder, &named, facts)
}

fn hover_path(
    words: &[Tok],
    t: &Tok,
    offset: u32,
    binder: Option<&str>,
    named: &[Named],
    facts: &[Fact],
) -> Option<Hover> {
    let at = |markdown: String| {
        Some(Hover {
            markdown,
            span: t.span,
        })
    };
    let alias_of = |name: &str| {
        if name == "excluded" {
            return named.first();
        }
        (named.iter())
            .rev()
            .find(|n| n.alias.text == name && n.alias.span.start <= offset)
    };
    match words {
        [b, label] if binder == Some(b.text.as_str()) => {
            let span = Span {
                start: b.span.start,
                end: label.span.end,
            };
            let fact = facts.iter().find(|f| f.span == span)?;
            at(md(
                &format!("{}.{} : {}", b.text, label.text, fact.ty.shown),
                "flick",
                "",
            ))
        }
        [alias, column] if column.span == t.span || alias.span == t.span => {
            let n = alias_of(&alias.text)?;
            let cols = columns(facts, n.table)?;
            if alias.span == t.span {
                return at(md(
                    &format!("{} : {}", alias.text, row(&cols, n.nullable)),
                    "flick",
                    "",
                ));
            }
            let (_, ty) = cols.iter().find(|(l, _)| *l == column.text)?;
            let ty = if n.nullable && !ty.starts_with("Option ") {
                option(ty)
            } else {
                ty.clone()
            };
            at(md(
                &format!("{}.{} : {ty}", alias.text, column.text),
                "flick",
                "",
            ))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::value_type;

    #[test]
    fn a_column_reads_as_its_value_maybe_null() {
        assert_eq!(value_type("Column String NonNull Required"), "String");
        assert_eq!(
            value_type("Column UserId Nullable Defaulted"),
            "Option UserId"
        );
        assert_eq!(
            value_type("Column (List Int) Nullable Defaulted"),
            "Option (List Int)"
        );
    }
}
