//! E2E against `PostgreSQL`: starts `postgres:17-alpine` in Docker, loads
//! `tests/postgres/schema.sql`, builds a program of `tests/postgres/` for
//! each target and compares its stdout with its `.stdout` file: `app.fl`,
//! the queries, `tx.fl`, transactions and cancellation, `migrated.fl`, the
//! tables of `sql migration` declarations, and `migrate.fl`,
//! migrations on a fresh database. Ignored by
//! default: it needs Docker, the installed runtime and Go (`just
//! e2e-postgres`).

use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

use flick_core::build::go::executable;
use flick_core::build::runner_path;
use flick_core::project::config::MAIN_ENTRY;

mod common;

use common::postgres::{Container, docker, start};

/// A server with the schema loaded.
fn prepared() -> (Container, String) {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let (container, url) = start();
    let schema = fs::read_to_string(repo.join("tests/postgres/schema.sql")).expect("schema");
    let mut psql = Command::new("docker")
        .args([
            "exec",
            "-i",
            &container.0,
            "psql",
            "-h",
            "127.0.0.1",
            "-U",
            "postgres",
            "-v",
            "ON_ERROR_STOP=1",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .spawn()
        .expect("psql runs");
    psql.stdin
        .as_mut()
        .expect("stdin")
        .write_all(schema.as_bytes())
        .expect("schema written");
    drop(psql.stdin.take());
    assert!(psql.wait().expect("psql ends").success(), "schema loads");
    (container, url)
}

/// Builds `tests/postgres/<name>.fl` for `emit` and `profile` and runs it
/// against `url`, checking its stdout against `<name>.stdout`.
fn run_program_with_profile(name: &str, emit: &str, profile: &str, url: &str) -> String {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/postgres");
    let out =
        Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("postgres_{name}_{emit}_{profile}"));
    let _ = fs::remove_dir_all(&out);
    let source = dir.join(format!("{name}.fl"));
    let mut args = vec![
        "build",
        source.to_str().expect("utf-8 path"),
        "--out-dir",
        out.to_str().expect("utf-8 path"),
        "--target",
        emit,
        "--profile",
        profile,
        "--allow-tool",
        if emit == "go" { "go" } else { "node" },
    ];
    if emit == "js" {
        args.extend(["--runtime", "effect"]);
    }
    let build = common::flick(&args);
    assert!(build.status.success(), "build: {build:?}");
    let mut program = if emit == "go" {
        Command::new(out.join(executable(MAIN_ENTRY)))
    } else {
        let mut node = Command::new("node");
        node.arg(out.join(runner_path(false)));
        node
    };
    let run = program
        .env("DATABASE_URL", url)
        .output()
        .expect("the program runs");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let expected = fs::read_to_string(dir.join(format!("{name}.stdout"))).expect("expected stdout");
    assert_eq!(
        stdout,
        expected,
        "stderr: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert!(run.status.success(), "{run:?}");
    stdout.into_owned()
}

/// Builds `tests/postgres/<name>.fl` for `emit` and runs it against `url`,
/// checking its stdout against `<name>.stdout`.
fn run_program(name: &str, emit: &str, url: &str) {
    run_program_with_profile(name, emit, "debug", url);
}

fn queries(emit: &str) {
    let (container, url) = prepared();
    let output = run_program_with_profile("app", emit, "debug", &url);
    // the payload stayed data: the table is still there
    let count = docker(&[
        "exec",
        &container.0,
        "psql",
        "-U",
        "postgres",
        "-tAc",
        "select count(*) from users",
    ]);
    assert_eq!(count, "2");

    // EXPLAIN the actual one-parameter lookup with no values available
    // to the planner. Give the table enough rows to favor an index scan.
    let lookup = output
        .lines()
        .find(|line| line.starts_with("SELECT ") && line.contains(r#"WHERE ("u"."id" = $1)"#))
        .expect("lookup SQL");
    let plan = docker(&[
        "exec",
        &container.0,
        "psql",
        "-U",
        "postgres",
        "-v",
        "ON_ERROR_STOP=1",
        "-c",
        "insert into users(name) select i::text from generate_series(1,10000) i",
        "-c",
        "analyze users",
        "-c",
        &format!("EXPLAIN (GENERIC_PLAN) {lookup}"),
    ]);
    assert!(
        plan.contains("users_pkey") && plan.contains("Index Cond:"),
        "{plan}"
    );
}

fn transactions_and_cancellation(emit: &str) {
    let (container, url) = prepared();
    run_program("tx", emit, &url);
    // no cancelled query is left running on the server
    let sleeping = docker(&[
        "exec",
        &container.0,
        "psql",
        "-U",
        "postgres",
        "-tAc",
        "select count(*) from pg_stat_activity where query = 'select pg_sleep(30)'",
    ]);
    assert_eq!(sleeping, "0");
}

/// `outcomes.fl`: a transaction commits on success, rolls back on a typed
/// error or a defect, and drops its connection when interrupted.
fn transaction_outcomes(emit: &str) {
    let (_container, url) = prepared();
    run_program("outcomes", emit, &url);
}

#[test]
#[ignore = "needs Docker and the installed runtime"]
fn transaction_outcomes_against_postgres() {
    transaction_outcomes("js");
}

#[test]
#[ignore = "needs Docker and Go"]
fn transaction_outcomes_against_postgres_on_go() {
    transaction_outcomes("go");
}

/// `migrate.fl` on a fresh database: it makes its own schema.
fn migrations(emit: &str) {
    let (_container, url) = start();
    run_program("migrate", emit, &url);
}

/// `migrated.fl` on a fresh database: its tables are its `sql migration`s.
fn migrated_tables(emit: &str) {
    let (_container, url) = start();
    run_program("migrated", emit, &url);
}

#[test]
#[ignore = "needs Docker and the installed runtime"]
fn migrated_tables_against_postgres() {
    migrated_tables("js");
}

#[test]
#[ignore = "needs Docker and Go"]
fn migrated_tables_against_postgres_on_go() {
    migrated_tables("go");
}

#[test]
#[ignore = "needs Docker and the installed runtime"]
fn migrations_against_postgres() {
    migrations("js");
}

#[test]
#[ignore = "needs Docker and Go"]
fn migrations_against_postgres_on_go() {
    migrations("go");
}

#[test]
#[ignore = "needs Docker and the installed runtime"]
fn queries_against_postgres() {
    queries("js");
}

#[test]
#[ignore = "needs Docker and the installed runtime"]
fn transactions_and_cancellation_against_postgres() {
    transactions_and_cancellation("js");
}

#[test]
#[ignore = "needs Docker and Go"]
fn queries_against_postgres_on_go() {
    queries("go");
}

/// `integers.fl` on a fresh database: `integer` (required and nullable) and
/// `double precision` through `INSERT ... RETURNING`, `SELECT`, and numeric
/// aggregates, in both debug and release builds.
fn integers(emit: &str, profile: &str) {
    let (_container, url) = start();
    run_program_with_profile("integers", emit, profile, &url);
}

#[test]
#[ignore = "needs Docker and the installed runtime"]
fn integers_against_postgres() {
    integers("js", "debug");
    integers("js", "release");
}

#[test]
#[ignore = "needs Docker and Go"]
fn integers_against_postgres_on_go() {
    integers("go", "debug");
    integers("go", "release");
}

#[test]
#[ignore = "needs Docker and Go"]
fn transactions_and_cancellation_against_postgres_on_go() {
    transactions_and_cancellation("go");
}

/// `scopes.fl`: shared `Sql.Scope` across rows + total, `Sql.Scope.any`,
/// `Sql.JoinScope`, polymorphic row scope with `via` codec, dynamic
/// `Sql.Order`, `where_when`, `where_filter`, and partial `UPDATE`
/// (`set_some` / `set_patch`), with `EXPLAIN (GENERIC_PLAN)` verification.
fn scopes(emit: &str) {
    let (container, url) = prepared();
    let output = run_program_with_profile("scopes", emit, "debug", &url);
    let lookup = output
        .lines()
        .find(|line| line.starts_with("SELECT ") && line.contains(r#"WHERE ("u"."id" = $1)"#))
        .expect("scoped lookup SQL");
    assert!(
        !lookup.contains(" IN (SELECT "),
        "scoped lookup must be flat, not a self-table subquery: {lookup}"
    );
    let plan = docker(&[
        "exec",
        &container.0,
        "psql",
        "-U",
        "postgres",
        "-v",
        "ON_ERROR_STOP=1",
        "-c",
        "insert into users(name) select i::text from generate_series(1,10000) i",
        "-c",
        "analyze users",
        "-c",
        &format!("EXPLAIN (GENERIC_PLAN) {lookup}"),
    ]);
    assert!(
        plan.contains("users_pkey") && plan.contains("Index Cond:"),
        "{plan}"
    );
}

#[test]
#[ignore = "needs Docker and the installed runtime"]
fn scopes_against_postgres() {
    scopes("js");
}

#[test]
#[ignore = "needs Docker and Go"]
fn scopes_against_postgres_on_go() {
    scopes("go");
}

/// `on_conflict.fl` on a fresh database: `on_conflict` (`do_nothing`,
/// `do_update` with `excluded`, partial index `where`, `do_update where`,
/// `returning`), `where_all`, dynamic-only empty-filter `WHERE FALSE` safety,
/// `Database.{read, query, execute}`, and `Sql.unsafe_execute`.
fn on_conflict(emit: &str) {
    let (_container, url) = start();
    run_program("on_conflict", emit, &url);
}

#[test]
#[ignore = "needs Docker and the installed runtime"]
fn on_conflict_against_postgres() {
    on_conflict("js");
}

#[test]
#[ignore = "needs Docker and Go"]
fn on_conflict_against_postgres_on_go() {
    on_conflict("go");
}

/// `transaction_with.fl` on a fresh database: `Database.transaction_with`
/// (`RepeatableRead` snapshot isolation across concurrent writes for
/// rows + total + `in_list`, `read_only = true` write refusal `25006`,
/// compatible nested savepoints, incompatible nested options `25001`) and
/// proof-tagged scopes (`Sql.Scope.tag` + `Record.HasField` executor).
fn transaction_with(emit: &str) {
    let (_container, url) = start();
    run_program("transaction_with", emit, &url);
}

#[test]
#[ignore = "needs Docker and the installed runtime"]
fn transaction_with_against_postgres() {
    transaction_with("js");
}

#[test]
#[ignore = "needs Docker and Go"]
fn transaction_with_against_postgres_on_go() {
    transaction_with("go");
}

/// `analytics.fl` on a fresh database: `Sql.Fn`, `Sql.Expr`, CTEs (template
/// splice, inline, recursive), `case`, scalar subqueries, `distinct` /
/// `distinct_on`, `like` / `ilike`, aggregate `filter (where ...)`, and
/// window functions + frames.
fn analytics(emit: &str) {
    let (_container, url) = start();
    run_program("analytics", emit, &url);
}

#[test]
#[ignore = "needs Docker and the installed runtime"]
fn analytics_against_postgres() {
    analytics("js");
}

#[test]
#[ignore = "needs Docker and Go"]
fn analytics_against_postgres_on_go() {
    analytics("go");
}
