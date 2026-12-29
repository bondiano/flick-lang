//! `on_conflict`, table/migration unique keys, unfiltered-write guards (`Q017`),
//! `where_all`, dynamic-only `WHERE FALSE` safety, and statement contracts.

use flick_core::plugin::testing::{check, expand};
use flick_plugin_sql::{Dialect, Sql};

const PG_TABLES: &str = "module App.Main exposing (..)

import Sql exposing (Pg)

sql table Users \"users\" {
  id : bigint primary key generated always as BigInt
  email : text not null unique as String
  name : text not null as String
  active : boolean not null default as Bool
}

sql table Members \"members\" {
  org_id : bigint not null as BigInt
  user_id : bigint not null as BigInt
  role : text not null as String
  primary key (org_id, user_id)
}

sql table Unkeyed \"unkeyed\" {
  code : text not null as String
  label : text not null as String
}
";

const SQLITE_TABLES: &str = "module App.Main exposing (..)

import Sql exposing (Sqlite)

sql table Items \"items\" {
  id : integer primary key as Int64
  slug : text not null unique as String
  title : text not null as String
  unique (slug, title)
}
";

fn pg_last(block: &str) -> Result<String, Vec<String>> {
    let mut found = expand(&Sql::default(), &format!("{PG_TABLES}\n{block}\n"));
    found.pop().expect("the block")
}

fn sqlite_last(block: &str) -> Result<String, Vec<String>> {
    let sql = Sql {
        dialect: Dialect::Sqlite,
    };
    let mut found = expand(&sql, &format!("{SQLITE_TABLES}\n{block}\n"));
    found.pop().expect("the block")
}

#[test]
fn on_conflict_emits_postgres_and_sqlite_sql_with_excluded_and_predicates() {
    let nothing = pg_last(
        "let q = sql p { insert_into Users; values { email = p.email; name = p.name }; on_conflict (Users.email) do_nothing }",
    )
    .unwrap_or_else(|e| panic!("{e:?}"))
    .replace("\\\"", "\"");
    assert!(
        nothing.contains("ON CONFLICT (\"email\") DO NOTHING"),
        "{nothing}"
    );
    assert!(nothing.contains("Sql.Derive.write_contract"), "{nothing}");

    let bare_nothing = pg_last(
        "let q = sql p { insert_into Users; values { email = p.email; name = p.name }; on_conflict do_nothing }",
    )
    .unwrap_or_else(|e| panic!("{e:?}"))
    .replace("\\\"", "\"");
    assert!(
        bare_nothing.contains("ON CONFLICT DO NOTHING"),
        "{bare_nothing}"
    );

    let upsert = pg_last(
        "let q = sql p { insert_into Members; values { org_id = p.org_id; user_id = p.user_id; role = p.role }; on_conflict (Members.org_id, Members.user_id) do_update set { role = excluded.role } where Members.role != excluded.role; returning Members.role }",
    )
    .unwrap_or_else(|e| panic!("{e:?}"))
    .replace("\\\"", "\"");
    assert!(
        upsert.contains("ON CONFLICT (\"org_id\", \"user_id\") DO UPDATE SET \"role\" = EXCLUDED.\"role\" WHERE (\"Members\".\"role\" <> EXCLUDED.\"role\") RETURNING \"Members\".\"role\""),
        "{upsert}"
    );
    assert!(
        upsert.contains("Sql.Derive.write_rows_contract"),
        "{upsert}"
    );

    let partial = pg_last(
        "let q = sql p { insert_into Users; values { email = p.email; name = p.name }; on_conflict (Users.email) where Users.active do_update set { name = excluded.name } }",
    )
    .unwrap_or_else(|e| panic!("{e:?}"))
    .replace("\\\"", "\"");
    assert!(
        partial.contains(
            "ON CONFLICT (\"email\") WHERE \"active\" DO UPDATE SET \"name\" = EXCLUDED.\"name\""
        ),
        "{partial}"
    );

    let unkeyed = pg_last(
        "let q = sql p { insert_into Unkeyed; values { code = p.code; label = p.label }; on_conflict (Unkeyed.code) do_nothing }",
    )
    .unwrap_or_else(|e| panic!("{e:?}"))
    .replace("\\\"", "\"");
    assert!(
        unkeyed.contains("ON CONFLICT (\"code\") DO NOTHING"),
        "{unkeyed}"
    );

    let sqlite_upsert = sqlite_last(
        "let q = sql p { insert_into Items; values { slug = p.slug; title = p.title }; on_conflict (Items.slug) do_update set { title = excluded.title }; returning Items.id }",
    )
    .unwrap_or_else(|e| panic!("{e:?}"))
    .replace("\\\"", "\"");
    assert!(
        sqlite_upsert.contains("ON CONFLICT (\"slug\") DO UPDATE SET \"title\" = EXCLUDED.\"title\" RETURNING \"Items\".\"id\""),
        "{sqlite_upsert}"
    );
    assert!(
        sqlite_upsert.contains("Sql.Derive.sqlite_dialect"),
        "{sqlite_upsert}"
    );
    assert!(
        sqlite_upsert.contains("Sql.Derive.write_rows_contract"),
        "{sqlite_upsert}"
    );
}

#[test]
fn on_conflict_validates_targets_excluded_and_generated_columns() {
    for (query, expected) in [
        (
            "let q = sql p { insert_into Users; values { email = p.email; name = p.name }; on_conflict (Users.name) do_nothing }",
            "Q018 `on_conflict (Users.name)`: `Users` has no `primary key` or `unique` constraint on (name); declared: (id), (email)",
        ),
        (
            "let q = sql p { insert_into Members; values { org_id = p.org_id; user_id = p.user_id; role = p.role }; on_conflict (Members.org_id) do_nothing }",
            "Q018 `on_conflict (Members.org_id)`: `Members` has no `primary key` or `unique` constraint on (org_id); declared: (org_id, user_id)",
        ),
        (
            "let q = sql p { insert_into Users; values { email = p.email; name = p.name }; on_conflict (Users.email) do_update set { id = excluded.id } }",
            "Q008 `id = excluded.id`: the database generates `id`: it cannot be written",
        ),
        (
            "let q = sql p { insert_into Users; values { email = p.email; name = p.name }; on_conflict (Users.email) do_update set { name = excluded.typo } }",
            "Q001 `excluded.typo`: `Users` has no column `typo`",
        ),
        (
            "let q = sql p { insert_into Users; values { email = p.email; name = p.name }; on_conflict do_update set { name = excluded.name } }",
            "Q010 `do_update`: `do_update` requires conflict target columns: `on_conflict (Table.col, …)`",
        ),
        (
            "let q = sql { from u in Users; where u.name == excluded.name; select u.id }",
            "Q002 `excluded.name`: no table `excluded` in this query",
        ),
        (
            "let q = sql { from u in Users; on_conflict do_nothing; select u.id }",
            "Q010 `on_conflict`: `on_conflict` has no place in a `from` query",
        ),
        (
            "let q = sql p { insert_into Users; values { email = p.email; name = p.name }; on_conflict (Users.email) where excluded.active do_nothing }",
            "Q002 `excluded.active`: no table `excluded` in this query",
        ),
    ] {
        let errs = pg_last(query).expect_err(query);
        assert_eq!(errs[0], expected, "{query}: {errs:?}");
    }
}

#[test]
fn unfiltered_update_and_delete_are_refused_unless_guarded_or_where_all() {
    for (query, expected) in [
        (
            "let q = sql { update Users; set { name = \"x\" } }",
            "Q017 `update Users`: `update` without a `where` clause would modify every row; add `where`, a filter clause, `use $(scope)`, or explicit `where_all`",
        ),
        (
            "let q = sql { delete_from Users }",
            "Q017 `delete_from Users`: `delete_from` without a `where` clause would delete every row; add `where`, a filter clause, `use $(scope)`, or explicit `where_all`",
        ),
    ] {
        assert_eq!(pg_last(query).expect_err(query), [expected], "{query}");
    }

    assert_eq!(
        sqlite_last("let q = sql { delete_from Items }").expect_err("sqlite Q017"),
        [
            "Q017 `delete_from Items`: `delete_from` without a `where` clause would delete every row; add `where`, a filter clause, `use $(scope)`, or explicit `where_all`"
        ]
    );

    let all_del = pg_last("let q = sql { delete_from Users; where_all }")
        .unwrap_or_else(|e| panic!("{e:?}"))
        .replace("\\\"", "\"");
    assert!(all_del.contains("DELETE FROM \"users\""), "{all_del}");
    assert!(!all_del.contains("WHERE"), "{all_del}");
    assert!(all_del.contains("Sql.Derive.write_contract"), "{all_del}");

    let dyn_del =
        pg_last("let q name = sql { delete_from Users; where_some $name, Users.name == $name }")
            .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(dyn_del.contains("Sql.Derive.filters_safe"), "{dyn_del}");

    let mixed_del =
        pg_last("let q name = sql { delete_from Users; where Users.active; where_some $name, Users.name == $name }")
            .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(
        !mixed_del.contains("Sql.Derive.filters_safe"),
        "{mixed_del}"
    );
    assert!(mixed_del.contains("(Sql.Derive.filters"), "{mixed_del}");

    let conflicting_where_all = pg_last(
        "let q name = sql { delete_from Users; where_all; where_some $name, Users.name == $name }",
    )
    .expect_err("where_all + dynamic");
    assert_eq!(
        conflicting_where_all,
        [
            "Q010 `where_all`: `where_all` cannot be combined with `where`, dynamic filters, or `use`"
        ]
    );

    let where_all_select = pg_last("let q = sql { from u in Users; where_all; select u.id }")
        .expect_err("where_all on select");
    assert_eq!(
        where_all_select,
        ["Q010 `where_all`: `where_all` has no place in a `from` query"]
    );
}

#[test]
fn migrations_track_primary_keys_unique_constraints_and_unique_indexes() {
    let source = "module App.Schema exposing (..)

import Sql exposing (Pg)

sql migration 1 \"init\" {
  create table tags (
    id bigint primary key generated always as identity,
    name text not null,
    slug text not null,
    unique (name)
  );
  create unique index tags_slug_idx on tags (slug);
  create table pairs (
    a bigint not null,
    b bigint not null,
    primary key (a, b)
  );
}

let upsert_name = sql p {
  insert_into Tags
  values { name = p.name; slug = p.slug }
  on_conflict (Tags.name) do_nothing
}

let upsert_slug = sql p {
  insert_into Tags
  values { name = p.name; slug = p.slug }
  on_conflict (Tags.slug) do_nothing
}

let upsert_pair = sql p {
  insert_into Pairs
  values { a = p.a; b = p.b }
  on_conflict (Pairs.a, Pairs.b) do_nothing
}

let bad_target = sql p {
  insert_into Pairs
  values { a = p.a; b = p.b }
  on_conflict (Pairs.a) do_nothing
}
";
    let blocks = expand(&Sql::default(), source);
    assert_eq!(blocks.len(), 5, "{blocks:?}");
    assert!(blocks[0].is_ok(), "{:?}", blocks[0]);
    assert!(blocks[1].is_ok(), "{:?}", blocks[1]);
    assert!(blocks[2].is_ok(), "{:?}", blocks[2]);
    assert!(blocks[3].is_ok(), "{:?}", blocks[3]);
    assert_eq!(
        blocks[4],
        Err(vec![
            "Q018 `on_conflict (Pairs.a)`: `Pairs` has no `primary key` or `unique` constraint on (a); declared: (a, b)"
                .to_owned()
        ])
    );
}

#[test]
fn table_constraints_reject_unknown_columns() {
    let source = "module App.Main exposing (..)

import Sql

sql table Bad \"bad\" {
  a : bigint not null as BigInt
  primary key (a, missing)
}
";
    assert_eq!(
        check(&Sql::default(), source),
        ["Q001 `missing`: `Bad` has no column `missing`"]
    );
}
