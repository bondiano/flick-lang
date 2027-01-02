//! The code `sql { … }` blocks stand for, and what is wrong with the ones
//! that stand for none.

use flick_core::plugin::testing::expand;
use flick_plugin_sql::Sql;

const TABLES: &str = "module App.Main exposing (..)

import Sql exposing (Pg)
import BigDecimal

sql table Users \"users\" {
  id : bigint primary key generated always as BigInt
  name : text not null as String
  email : text as String
}

sql table Accounts \"accounts\" {
  id : bigint primary key generated always as BigInt
  user_id : bigint not null as BigInt
  balance : numeric not null as BigDecimal.BigDecimal
}
";

/// What the query `query`, the last block of a module with the tables,
/// stands for.
fn last(query: &str) -> Result<String, Vec<String>> {
    let mut found = expand(&Sql::default(), &format!("{TABLES}\n{query}\n"));
    found.pop().expect("the query")
}

#[test]
fn a_query_is_its_text_and_the_function_of_its_types() {
    let code = last(
        "balances : Sql.Template Pg Sql.ReadOnly { user_id : BigInt } { name : String; balance : Option BigDecimal.BigDecimal }\nlet balances =\n  sql params {\n    from user in Users\n    left_join account in Accounts on account.user_id == user.id\n    where user.id == params.user_id && user.name != $(\"x\")\n    select { name = user.name; balance = account.balance }\n  }",
    )
    .unwrap_or_else(|errors| panic!("{errors:?}"));
    insta::assert_snapshot!(code);
}

/// The parameters of a signature broken a field a line, as `flick fmt`
/// writes it, are the ones it declares on one line with `;`.
#[test]
fn parameters_on_lines_of_their_own_are_declared() {
    let query = "let q =\n  sql params {\n    from user in Users\n    where user.id == params.user_id && user.name == params.name\n    select { name = user.name }\n  }";
    let separated = last(&format!(
        "q : Sql.Template Pg Sql.ReadOnly {{ user_id : BigInt; name : String }} {{ name : String }}\n{query}"
    ));
    let lined = last(&format!(
        "q : Sql.Template Pg Sql.ReadOnly {{\n  user_id : BigInt\n  name : String\n}} {{ name : String }}\n{query}"
    ));
    assert!(separated.is_ok(), "{separated:?}");
    assert_eq!(lined, separated);
}

#[test]
fn a_query_that_breaks_a_rule_of_sql_is_refused_where_it_does() {
    for (query, expected) in [
        (
            "let q = sql { from u in Users; select u.nmae }",
            "Q001 `u.nmae`: `Users` has no column `nmae`",
        ),
        (
            "let q = sql { from u in Users; select v.name }",
            "Q002 `v.name`: no table `v` in this query",
        ),
        (
            "let q = sql { from u in Users; join a in Accounts on a.user_id == u.id; select id }",
            "Q003 `id`: `id` is a column of `u` and `a`: name the alias",
        ),
        (
            "let q = sql { from u in Users; where count u.id > 1; select u.name }",
            "Q006 `count u.id`: an aggregate is computed per group: use it in `select`, `having` or `order_by`",
        ),
        (
            "let q = sql { insert_into Users; values { email = \"e\" } }",
            "Q007 `values { email = \"e\" }`: the insert misses the required column `name`",
        ),
        (
            "let q = sql { from u in Nope; select u.name }",
            "Q010 `Nope`: `Nope` is not a `sql table`",
        ),
        (
            "let q = sql { from u in Users; select { n = ifnull u.name } }",
            "Q010 `ifnull`: `ifnull` is not a SQL function; known: is_null, is_not_null, is_not_distinct_from, coalesce, like, ilike, count, count_all, sum, avg, min, max, exists, is_in, in_list, row_number, rank, dense_rank, lag, lead",
        ),
    ] {
        let errors = last(query).expect_err(query);
        assert_eq!(errors, [expected], "{query}");
    }
}

#[test]
fn exists_resolves_columns_in_the_nearest_scope_and_checks_grouping_at_the_owner() {
    let code = last(
        "let q = sql {
           from u in Users
           where exists (sql { from a in Accounts; where a.user_id == u.id; select a.id })
           group_by u.id
           select { active = exists (sql {
             from a in Accounts
             where exists (sql { from b in Accounts; where b.id == a.id && b.user_id == u.id; select id })
             select a.id
           }) }
         }",
    )
    .unwrap_or_else(|errors| panic!("{errors:?}"))
    .replace("\\\"", "\"");
    for expected in [
        "SELECT EXISTS (SELECT \"a\".\"id\"",
        "WHERE EXISTS (SELECT \"b\".\"id\"",
        "(\"b\".\"id\" = \"a\".\"id\")",
        "(\"b\".\"user_id\" = \"u\".\"id\")",
        "WHERE EXISTS (SELECT \"a\".\"id\"",
        "(\"a\".\"user_id\" = \"u\".\"id\")",
    ] {
        assert!(code.contains(expected), "missing {expected} in {code}");
    }
}

#[test]
fn exists_does_not_leak_aliases_or_bypass_grouping() {
    for (query, expected) in [
        (
            "let q = sql { from u in Users; where exists (sql { from a in Accounts; where u.typo == a.user_id; select a.id }); select u.id }",
            "Q001 `u.typo`: `Users` has no column `typo`",
        ),
        (
            "let q = sql { from u in Users; where exists (sql { from a in Accounts; select a.id }); where exists (sql { from b in Accounts; where a.id == b.id; select b.id }); select u.id }",
            "Q002 `a.id`: no table `a` in this query",
        ),
        (
            "let q = sql { from u in Users; join v in Users on u.id == v.id; where exists (sql { from a in Accounts; where name == u.name; select a.id }); select u.id }",
            "Q003 `name`: `name` is a column of `u` and `v`: name the alias",
        ),
        (
            "let q = sql { from u in Users; where exists (sql { from u in Accounts; select u.id }); select u.id }",
            "Q004 `u`: the alias `u` shadows a table of the enclosing query",
        ),
        (
            "let q = sql { from u in Users; where exists (sql { from a in Accounts; join u in Users on a.user_id == u.id; select a.id }); select u.id }",
            "Q004 `u`: the alias `u` shadows a table of the enclosing query",
        ),
        (
            "let q = sql { from u in Users; group_by u.name; select { active = exists (sql { from a in Accounts; where a.user_id == u.id; select a.id }) } }",
            "Q005 `active = exists (sql { from a in Accounts; where a.user_id == u.id; select a.id })`: `u.id` is neither grouped nor aggregated: add it to `group_by` or aggregate it",
        ),
        (
            "let q = sql { from u in Users; group_by exists (sql { from a in Accounts; where a.user_id == u.id; select a.id }); select u.id }",
            "Q005 `u.id`: `u.id` is neither grouped nor aggregated: add it to `group_by` or aggregate it",
        ),
        (
            "let q = sql { from u in Users; where exists (sql { from a in Accounts; where is_in a.id (sql { from b in Accounts; where b.user_id == u.id; select b.id }); select a.id }); select u.id }",
            "Q002 `u.id`: no table `u` in this query",
        ),
    ] {
        assert_eq!(last(query).expect_err(query), [expected], "{query}");
    }
}

#[test]
fn optional_clauses_check_the_guard_and_limit_the_join_alias_to_its_condition() {
    let code = last("let q name = sql { from u in Users; join_some a in Accounts, $name on a.user_id == u.id; where_some $name, u.name == $name; select u.id }")
        .unwrap_or_else(|errors| panic!("{errors:?}"));
    assert!(code.contains("Sql.Derive.assemble"), "{code}");
    for (query, expected) in [
        (
            "let q name = sql { from u in Users; join_some a in Accounts, $name on a.user_id == u.id; select a.id }",
            "Q002 `a.id`: no table `a` in this query",
        ),
        (
            "let q = sql { from u in Users; where_some u.name, is_null u.email; select u.id }",
            "Q010 `u.name`: the guard of `where_some` must capture an Option with `$`",
        ),
        (
            "let q name = sql { from u in Users; where_some $name, u.unknown == $name; select u.id }",
            "Q001 `u.unknown`: `Users` has no column `unknown`",
        ),
    ] {
        assert_eq!(last(query).expect_err(query), [expected]);
    }
}

#[test]
fn list_membership_binds_one_array_per_column_without_scalar_casts() {
    let code = last("let q ids = sql p { from u in Users; where in_list u.id $ids && in_list u.name p.names; select u.id }")
        .unwrap_or_else(|errors| panic!("{errors:?}"));
    assert!(code.contains(" = ANY($1)"), "{code}");
    assert!(code.contains(" = ANY($2)"), "{code}");
    assert_eq!(code.matches("list = true").count(), 2, "{code}");
    assert_eq!(code.matches("Sql.Derive.member").count(), 2, "{code}");
    assert!(!code.contains("Sql.cast_"), "{code}");
    for (query, expected) in [
        (
            "let q = sql p { from u in Users; where in_list u.id p.ids && is_null p.ids; select u.id }",
            "Q010 `p.ids`: a list parameter belongs in `in_list`",
        ),
        (
            "let q = sql p { from u in Users; where in_list u.id p.ids && in_list u.name p.ids; select u.id }",
            "Q010 `p.ids`: a list parameter belongs to one column",
        ),
        (
            "let q = sql { from u in Users; where in_list u.name u.email; select u.id }",
            "Q010 `u.email`: `in_list` expects a list capture or parameter",
        ),
        (
            "let q ids = sql { from u in Users; where in_list (u.id + 1n) $ids; select u.id }",
            "Q010 `(u.id + 1n)`: `in_list` expects a column first",
        ),
    ] {
        assert_eq!(last(query).expect_err(query), [expected], "{query}");
    }
}

#[test]
fn scopes_orders_and_partial_updates_expand_and_validate() {
    let scope = last(
        "f : Option String -> Sql.Scope Pg {} { u : Users }\nlet f name = sql scope { where_some $name, u.name == $name }",
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(scope.contains("Sql.Derive.scope"), "{scope}");
    assert!(!scope.contains("scope_join"), "{scope}");

    let tagged_bare = last(
        "f : Sql.Scope Pg { tenant : String } { u : Users } -> Sql.Scope Pg { tenant : String } { u : Users }\nlet f s = sql scope { use $(s) }",
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(
        tagged_bare.contains("Sql.Derive.add_scope_tags"),
        "{tagged_bare}"
    );

    let join_scope = last(
        "let f name = sql scope (u in Users) { join_some a in Accounts, $name on a.user_id == u.id && u.name == $name }",
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(join_scope.contains("Sql.Derive.scope_join"), "{join_scope}");

    let union_drops_tags = last(
        "let q s = sql { from u in Users; use $(s); select u.id; union (sql { from u2 in Users; select u2.id }) }",
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(
        !union_drops_tags.contains("Sql.Derive.with_scope_tags"),
        "{union_drops_tags}"
    );

    let poly_scope =
        last("let f name = sql scope on row { where row.name == $name && is_null row.email }")
            .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(
        poly_scope.contains("Sql.Derive.TargetAlias"),
        "{poly_scope}"
    );
    assert!(
        poly_scope.contains("Sql.Derive.nullable_column"),
        "{poly_scope}"
    );

    let order = last("let o = sql order (u in Users) { desc u.id, asc u.name }")
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(order.contains("Sql.Derive.order_pg"), "{order}");

    let opt_upd = last(
        "let u name email = sql { update Users; set_some { name = $name }; set_patch { email = $email }; where Users.id == 1n }",
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(opt_upd.contains("Sql.Derive.query_opt"), "{opt_upd}");
    assert!(
        opt_upd.contains("Sql.Derive.assemble_optional_update"),
        "{opt_upd}"
    );

    let mixed_upd = last(
        "let u name email = sql { update Users; set { name = $name }; set_patch { email = $email }; where Users.id == 1n }",
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    assert!(mixed_upd.contains("Sql.Derive.sets"), "{mixed_upd}");
    assert!(!mixed_upd.contains("query_opt"), "{mixed_upd}");

    for (query, expected) in [
        (
            "let q = sql { from u in Users; where is_null u.name; select u.id }",
            "Q015 `u.name`: `u.name` is `NonNull` and cannot be SQL `NULL`",
        ),
        (
            "let q = sql { from u in Users; where is_not_null u.name; select u.id }",
            "Q015 `u.name`: `u.name` is `NonNull` and cannot be SQL `NULL`",
        ),
        (
            "let q f = sql { from u in Users; where_filter u.name, $f; select u.id }",
            "Q015 `u.name`: `u.name` is `NonNull`; `where_filter` requires a `Sql.Nullable` column",
        ),
        (
            "let q col = sql { from u in Users; order_by $col; select u.id }",
            "Q016 `$col`: a parameter, bare capture, or literal in `order_by` binds a constant, not a column; splice a checked `Sql.Order` with `order_by $(sort)` instead",
        ),
        (
            "let q = sql p { from u in Users; order_by p.col; select u.id }",
            "Q016 `p.col`: a parameter, bare capture, or literal in `order_by` binds a constant, not a column; splice a checked `Sql.Order` with `order_by $(sort)` instead",
        ),
        (
            "let q col = sql { from u in Users; order_by desc $col; select u.id }",
            "Q016 `desc $col`: a parameter, capture, or literal in `order_by` binds a constant, not a column; splice a checked `Sql.Order` with `order_by $(sort)` instead",
        ),
        (
            "let q p = sql { update Users; set_patch { name = $p }; where Users.id == 1n }",
            "Q015 `name = $p`: `name` is `NonNull`; `set_patch` requires a `Sql.Nullable` column (use `set_some` instead)",
        ),
        (
            "let q id = sql { update Users; set_some { id = $id }; where Users.name == \"a\" }",
            "Q008 `id = $id`: the database generates `id`: it cannot be written",
        ),
        (
            "let q n = sql { update Users; set { name = \"a\" }; set_some { name = $n }; where Users.id == 1n }",
            "Q004 `name = $n`: `name` is given twice",
        ),
    ] {
        assert_eq!(last(query).expect_err(query), [expected], "{query}");
    }
}
