//! `sql table` and `sql { … }` of a project whose `[sql] dialect` is
//! SQLite: its column types, `?n` placeholders without casts, and what the
//! first subset refuses.

use flick_core::plugin::testing::{check, expand};
use flick_plugin_sql::{Dialect, Sql};

const SQLITE: Sql = Sql {
    dialect: Dialect::Sqlite,
};

const TABLES: &str = "module App.Main exposing (..)

import Sql exposing (Sqlite)
import Bytes exposing (Bytes)

sql table Notes \"notes\" {
  id : integer primary key as Int64
  body : text not null as String
  score : real as Float
  pinned : boolean not null default as Bool
  raw : blob as Bytes
}
";

/// What the block `block` after the table stands for.
fn last(block: &str) -> Result<String, Vec<String>> {
    let mut found = expand(&SQLITE, &format!("{TABLES}\n{block}\n"));
    found.pop().expect("the block")
}

#[test]
fn a_sqlite_table_reads_the_storage_classes() {
    let mut found = expand(&SQLITE, TABLES);
    let code = (found.pop().expect("the table")).unwrap_or_else(|errors| panic!("{errors:?}"));
    insta::assert_snapshot!(code);
}

#[test]
fn a_sqlite_query_numbers_its_placeholders_and_casts_nothing() {
    let code = last(
        "scores : Option Float -> Sql.Template Sqlite Sql.ReadOnly { since : Int64 } { body : String; score : Option Float }\nlet scores floor =\n  sql p {\n    from n in Notes\n    where n.id >= p.since && (is_null $floor || n.score >= $floor)\n    order_by desc n.id\n    limit 10\n    select { body = n.body; score = n.score }\n  }",
    )
    .unwrap_or_else(|errors| panic!("{errors:?}"));
    assert!(
        code.contains("\"SELECT \\\"n\\\".\\\"body\\\" AS \\\"body\\\""),
        "{code}"
    );
    assert!(code.contains(">= ?1"), "{code}");
    assert!(code.contains("(?2 IS NULL)"), "{code}");
    assert!(!code.contains("CAST("), "{code}");
    assert!(!code.contains("$1"), "{code}");
    assert!(code.contains("Sql.Derive.sqlite_dialect"), "{code}");
    assert!(code.contains("Sql.Derive.read_contract"), "{code}");
    assert!(code.contains("Sql.sqlite_kind_of"), "{code}");
    insta::assert_snapshot!(code);
}

#[test]
fn a_sqlite_write_tells_the_runtime_which_columns_have_codecs() {
    let code = last(
        "add : Sql.Template Sqlite Sql.WriteRows { body : String } { id : Int64 }\nlet add = sql p { insert_into Notes; values { body = p.body }; returning Notes.id }",
    )
    .unwrap_or_else(|errors| panic!("{errors:?}"));
    assert!(code.contains("INSERT INTO \\\"notes\\\""), "{code}");
    assert!(code.contains("VALUES (?1)"), "{code}");
    assert!(code.contains("Sql.Derive.write_rows_contract"), "{code}");
    assert!(code.contains("via = false"), "{code}");
}

#[test]
fn sqlite_counts_in_int64() {
    let code = last("let n = sql { from n in Notes; select { n = count_all } }")
        .unwrap_or_else(|errors| panic!("{errors:?}"));
    assert!(code.contains("Sql.Derive.counted_sqlite"), "{code}");
    assert!(code.contains("sql_kind = \"integer\""), "{code}");
}

#[test]
fn what_the_first_sqlite_subset_leaves_out_is_refused_where_it_is() {
    for (block, expected) in [
        (
            "let q = sql { from n in Notes; select { s = sum n.score } }",
            "Q014 `sum`: `sum` is not supported for SQLite",
        ),
        (
            "let q = sql { from n in Notes; select { a = avg n.score } }",
            "Q014 `avg`: `avg` is not supported for SQLite",
        ),
        (
            "let q = sql { from n in Notes; distinct_on n.body; select n.body }",
            "Q014 `distinct_on`: `distinct_on` is not supported for SQLite",
        ),
        (
            "let q = sql { from n in Notes; where ilike n.body \"%x%\"; select n.body }",
            "Q014 `ilike n.body \"%x%\"`: `ilike` is not supported for SQLite",
        ),
        (
            "let q = sql { from n in Notes; where n.body ilike \"%x%\"; select n.body }",
            "Q014 `n.body ilike \"%x%\"`: `ilike` is not supported for SQLite",
        ),
        (
            "let q t = sql { from n in Notes; where exists $(t); select n.body }",
            "Q014 `$(t)`: a template used as a subquery is not supported for SQLite",
        ),
        (
            "sql migration 1 \"notes\" {\n  create table notes (id integer primary key);\n}",
            "Q014 `migration`: `sql migration` is not supported for SQLite: its DDL is PostgreSQL's",
        ),
        (
            "let q = sql { from n in Notes; select n.title }",
            "Q001 `n.title`: `Notes` has no column `title`",
        ),
    ] {
        let errors = last(block).expect_err(block);
        assert_eq!(errors, [expected], "{block}");
    }
}

/// A column of a type or with an attribute SQLite does not have is left
/// out of its table and reported.
#[test]
fn a_column_sqlite_does_not_have_is_refused() {
    for (column, expected) in [
        (
            "at : timestamp not null as String",
            "Q010 `timestamp not null`: unknown SQL type `timestamp`; known: integer, int, bigint, real, double precision, double, float, text, varchar, blob, boolean",
        ),
        (
            "id : integer generated by default as Int64",
            "Q010 `generated`: unknown column attribute `generated`",
        ),
    ] {
        let source = format!("{TABLES}\nsql table Events \"events\" {{\n  {column}\n}}\n");
        assert_eq!(check(&SQLITE, &source), [expected], "{column}");
    }
    // a migration is refused once, by its expansion
    let migration = format!("{TABLES}\nsql migration 1 \"m\" {{\n  drop table missing;\n}}\n");
    assert!(check(&SQLITE, &migration).is_empty());
}

#[test]
fn a_rowid_is_given_by_sqlite_and_another_key_may_be_null() {
    let code = last(
        "sql table Tags \"tags\" {\n  id : integer primary key as Int64\n  name : text primary key as String\n}",
    )
    .unwrap_or_else(|errors| panic!("{errors:?}"));
    assert!(
        code.contains("id : (Sql.Column Int64 Sql.NonNull Sql.Defaulted)"),
        "{code}"
    );
    assert!(
        code.contains("name : (Sql.Column String Sql.Nullable Sql.Defaulted)"),
        "{code}"
    );
}

#[test]
fn sqlite_list_length_is_known_when_the_capture_is_evaluated() {
    let code = last("let q ids = sql { from n in Notes; where in_list n.id $ids; select n.body }")
        .unwrap_or_else(|errors| panic!("{errors:?}"));
    assert!(code.contains("Sql.Derive.member"), "{code}");
    assert!(code.contains("List.map"), "{code}");
    assert!(!code.contains("list = true"), "{code}");
    assert!(!code.contains("ANY("), "{code}");
    let query = "let q = sql p { from n in Notes; where in_list n.id p.ids; select n.body }";
    assert_eq!(
        last(query).expect_err(query),
        [
            "Q014 `p.ids`: a named `in_list` parameter (use a capture instead) is not supported for SQLite"
        ]
    );
}

#[test]
fn sqlite_supports_scopes_orders_and_partial_updates() {
    let scope = last("let s body = sql scope (n in Notes) { where_some $body, n.body == $body }")
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(scope.contains("Sql.Derive.scope"), "{scope}");
    assert!(!scope.contains("scope_join"), "{scope}");
    assert!(scope.contains("Sql.Derive.sqlite_dialect"), "{scope}");

    let order = last("let o = sql order (n in Notes) { desc n.id, asc n.body }")
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(order.contains("Sql.Derive.order_sqlite"), "{order}");

    let upd = last(
        "let u body score = sql { update Notes; set_some { body = $body }; set_patch { score = $score }; where Notes.id == 1i64 }",
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(upd.contains("Sql.Derive.query_opt"), "{upd}");
    assert!(upd.contains("Sql.Derive.sqlite_dialect"), "{upd}");
    assert!(upd.contains("Sql.Derive.write_contract"), "{upd}");

    for (q, expected) in [
        (
            "let q = sql { from n in Notes; where is_null n.body; select n.id }",
            "Q015 `n.body`: `n.body` is `NonNull` and cannot be SQL `NULL`",
        ),
        (
            "let q c = sql { from n in Notes; order_by $c; select n.id }",
            "Q016 `$c`: a parameter, bare capture, or literal in `order_by` binds a constant, not a column; splice a checked `Sql.Order` with `order_by $(sort)` instead",
        ),
    ] {
        assert_eq!(last(q).expect_err(q), [expected], "{q}");
    }
}

#[test]
fn sqlite_supports_union_cte_case_distinct_like_filter_and_windows() {
    let union_q = last(
        "let q = sql { from n in Notes; select n.body; union_all (sql { from m in Notes; select m.body }) }",
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(union_q.contains("UNION ALL SELECT"), "{union_q}");
    assert!(!union_q.contains("(SELECT"), "{union_q}");

    let rec = last(
        "let q = sql {\n  with recursive seq as (sql {\n    from n in Notes\n    where n.id == 1i64\n    select { id = n.id }\n    union_all (sql {\n      from s in seq\n      where s.id < 3i64\n      select { id = s.id + 1i64 }\n    })\n  })\n  from s in seq\n  distinct\n  select { id = s.id; rn = row_number () over (order_by asc s.id rows between unbounded preceding and current row) }\n}",
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(rec.contains("WITH RECURSIVE"), "{rec}");
    assert!(rec.contains("SELECT DISTINCT"), "{rec}");
    assert!(
        rec.contains("ROW_NUMBER() OVER (ORDER BY \\\"s\\\".\\\"id\\\" ASC ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW)"),
        "{rec}"
    );
}
