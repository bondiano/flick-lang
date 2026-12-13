//! The `sqlite` feature's connections of `Vm.Sqlite`: opening under the
//! host's file policy, statements with positional parameters, and
//! interruption through SQLite's progress handler.
//!
//! Statements run on the VM thread: a query of an embedded database takes
//! microseconds, less than a hop to another thread would. A long one stops
//! when the VM's host interruption is raised (`SIGINT`/`SIGTERM` under
//! `flick run` and Quickbins, or an embedder's flag), its timeout passes or
//! the sandbox's wall-clock budget runs out, and the VM then interrupts its
//! fiber or ends, which rolls back an open transaction.

use std::sync::atomic::Ordering;
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

use flick_core::ir::memory::HostServiceIntrinsic;
use rusqlite::hooks::{AuthAction, AuthContext, Authorization};
use rusqlite::types::Value as SqlValue;
use rusqlite::{Connection, ErrorCode, OpenFlags, params_from_iter};

use flick_vm_core::sandbox::{Capability, WallDeadline};
use flick_vm_core::{Error, Heap, Value};
use flick_vm_stdlib::hooks::VmHooks;
use flick_vm_stdlib::runtime::interrupt::host_interrupt;

use super::error_map::{expect_bool, expect_float, handle_id, ok, option_some, record_field};
use super::sqlite_values::{params_from_list, rows_value};
use flick_vm_stdlib::HostMode;
use flick_vm_stdlib::host::sqlite_error::{Reason, sqlite_err, unavailable};

pub(super) const SQLITE_HANDLE_TAG: &str = "$vm_sqlite";

/// SQLite instructions between two checks for interruption.
const PROGRESS_OPS: i32 = 1000;

/// The database a path names without touching a file.
const MEMORY: &str = ":memory:";

/// An open connection, the file its authorizer refused last and the
/// timeout of one statement.
#[derive(Debug)]
pub(crate) struct SqliteEntry {
    conn: Connection,
    denied: Arc<Mutex<Option<String>>>,
    timeout: Option<Duration>,
}

/// What a statement answers.
#[derive(Clone, Copy)]
enum Answer {
    Rows,
    Changes,
}

enum Outcome {
    Rows(Vec<String>, Vec<Vec<SqlValue>>),
    Changes(u64),
}

pub(super) fn run(
    heap: &mut Heap,
    op: HostServiceIntrinsic,
    args: &[Value],
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    use HostServiceIntrinsic as H;
    match op {
        H::SqliteOpen => open(heap, &args[0], hooks),
        H::SqliteClose => close(heap, &args[0], hooks),
        H::SqliteQuery => statement(heap, args, hooks, Answer::Rows),
        H::SqliteExecute => statement(heap, args, hooks, Answer::Changes),
        _ => Err(Error::UnsupportedPrimitive("unexpected sqlite op".into())),
    }
}

fn open(heap: &mut Heap, config: &Value, hooks: &mut dyn VmHooks) -> Result<Value, Error> {
    if hooks.host_mode() == HostMode::Deterministic {
        return unavailable(heap, "the deterministic host has no SQLite");
    }
    let path = heap.string_lossy(record_field(heap, config, "path")?)?;
    let read_only = expect_bool(record_field(heap, config, "read_only")?)?;
    let timeout = match option_some(heap, record_field(heap, config, "statement_timeout_ms")?)? {
        Some(ms) => timeout_of(expect_float(ms)?),
        None => None,
    };
    // The host grants a database file with the `fs` capability; checking it
    // first means a denied open never creates or changes a file.
    if path != MEMORY && !hooks.capabilities().contains(Capability::Fs) {
        let message = format!("opening the database file `{path}` needs the `fs` capability");
        return sqlite_err(heap, Reason::AccessDenied, 0, &message);
    }
    let access = if read_only {
        OpenFlags::SQLITE_OPEN_READ_ONLY
    } else {
        OpenFlags::SQLITE_OPEN_READ_WRITE | OpenFlags::SQLITE_OPEN_CREATE
    };
    let opened = Connection::open_with_flags(&path, access | OpenFlags::SQLITE_OPEN_NO_MUTEX)
        .and_then(|mut conn| {
            let denied = Arc::new(Mutex::new(None));
            conn.authorizer(Some(authorizer(Arc::clone(&denied))))?;
            Ok(SqliteEntry {
                conn,
                denied,
                timeout,
            })
        });
    let entry = match opened {
        Ok(entry) => entry,
        Err(err) => return failure(heap, &err, None),
    };
    let services =
        super::table_mut(hooks).ok_or(Error::UnsupportedOperation("host services unavailable"))?;
    let id = services.alloc_handle();
    services.sqlite.insert(id, entry);
    let handle = heap.construct(SQLITE_HANDLE_TAG, vec![Value::Int64(id)])?;
    ok(heap, handle)
}

/// Refuses what would open a file besides the connection's own: `ATTACH`
/// and `VACUUM INTO` (whose copy SQLite attaches first) of anything but a
/// private database, the directories of temporary and data files, and
/// loading extensions. It records the file it refused.
fn authorizer(
    denied: Arc<Mutex<Option<String>>>,
) -> impl for<'r> FnMut(AuthContext<'r>) -> Authorization + Send + 'static {
    move |ctx| {
        let refused = match ctx.action {
            // `""` is a temporary database, which a plain `VACUUM` uses too
            AuthAction::Attach { filename } if !filename.is_empty() && filename != MEMORY => {
                Some(filename.to_owned())
            }
            AuthAction::Pragma { pragma_name, .. }
                if pragma_name.eq_ignore_ascii_case("temp_store_directory")
                    || pragma_name.eq_ignore_ascii_case("data_store_directory") =>
            {
                Some(format!("PRAGMA {pragma_name}"))
            }
            AuthAction::Function { function_name }
                if function_name.eq_ignore_ascii_case("load_extension") =>
            {
                Some("load_extension".to_owned())
            }
            _ => None,
        };
        match refused {
            Some(what) => {
                *denied.lock().unwrap_or_else(PoisonError::into_inner) = Some(what);
                Authorization::Deny
            }
            None => Authorization::Allow,
        }
    }
}

fn close(heap: &mut Heap, handle: &Value, hooks: &mut dyn VmHooks) -> Result<Value, Error> {
    let id = handle_id(heap, handle, SQLITE_HANDLE_TAG)?;
    if let Some(services) = super::table_mut(hooks) {
        services.sqlite.remove(&id);
    }
    Ok(Value::Unit)
}

fn statement(
    heap: &mut Heap,
    args: &[Value],
    hooks: &mut dyn VmHooks,
    answer: Answer,
) -> Result<Value, Error> {
    let id = handle_id(heap, &args[0], SQLITE_HANDLE_TAG)?;
    let sql = heap.string_lossy(&args[1])?;
    let params = params_from_list(heap, &args[2])?;
    let budget = hooks.wall_deadline().cloned();
    let services =
        super::table_mut(hooks).ok_or(Error::UnsupportedOperation("host services unavailable"))?;
    let Some(entry) = services.sqlite.get_mut(&id) else {
        return sqlite_err(heap, Reason::Failed, 0, "the connection is closed");
    };
    let result = watch(&mut entry.conn, entry.timeout, budget, &sql)
        .and_then(|()| run_statement(&entry.conn, &sql, &params, answer));
    let refused = entry
        .denied
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .take();
    match result {
        Ok(Outcome::Rows(columns, rows)) => {
            let rows = rows_value(heap, columns, rows)?;
            ok(heap, rows)
        }
        Ok(Outcome::Changes(n)) => ok(heap, Value::Int(i32::try_from(n).unwrap_or(i32::MAX))),
        Err(err) => failure(heap, &err, refused),
    }
}

/// Arms the progress handler for one statement: it stops the statement once
/// the host interruption is raised, `timeout` passes or the sandbox's
/// `budget` runs out. Rolling back is never stopped, so an interrupted
/// transaction still undoes its writes.
fn watch(
    conn: &mut Connection,
    timeout: Option<Duration>,
    budget: Option<WallDeadline>,
    sql: &str,
) -> rusqlite::Result<()> {
    let rolls_back = sql
        .trim_start()
        .get(..8)
        .is_some_and(|word| word.eq_ignore_ascii_case("ROLLBACK"));
    let flag = host_interrupt();
    let deadline = timeout.and_then(|t| Instant::now().checked_add(t));
    if rolls_back || (flag.is_none() && deadline.is_none() && budget.is_none()) {
        return conn.progress_handler(0, None::<fn() -> bool>);
    }
    conn.progress_handler(
        PROGRESS_OPS,
        Some(move || {
            flag.as_ref().is_some_and(|f| f.load(Ordering::Relaxed))
                || deadline.is_some_and(|d| Instant::now() >= d)
                || budget.as_ref().is_some_and(WallDeadline::is_expired)
        }),
    )
}

fn run_statement(
    conn: &Connection,
    sql: &str,
    params: &[SqlValue],
    answer: Answer,
) -> rusqlite::Result<Outcome> {
    let mut stmt = conn.prepare(sql)?;
    let columns: Vec<String> = stmt.column_names().map(str::to_owned).collect();
    let before = conn.total_changes();
    let mut rows = stmt.query(params_from_iter(params))?;
    let mut out = Vec::new();
    while let Some(row) = rows.next()? {
        if let Answer::Rows = answer {
            out.push(
                (0..columns.len())
                    .map(|i| row.get::<_, SqlValue>(i))
                    .collect::<rusqlite::Result<Vec<_>>>()?,
            );
        }
    }
    Ok(match answer {
        Answer::Rows => Outcome::Rows(columns, out),
        // what changed rows, as `sqlite3_changes` counts them; `0` for a
        // statement that changed none, such as `CREATE TABLE`
        Answer::Changes if conn.total_changes() == before => Outcome::Changes(0),
        Answer::Changes => Outcome::Changes(conn.changes()),
    })
}

/// The `SqliteError` of `err`, naming the file the authorizer refused.
fn failure(
    heap: &mut Heap,
    err: &rusqlite::Error,
    refused: Option<String>,
) -> Result<Value, Error> {
    let (code, message) = match err {
        rusqlite::Error::SqliteFailure(e, message) => (
            e.extended_code,
            message.clone().unwrap_or_else(|| e.to_string()),
        ),
        other => (0, other.to_string()),
    };
    let reason = match err.sqlite_error_code() {
        Some(ErrorCode::AuthorizationForStatementDenied | ErrorCode::PermissionDenied) => {
            Reason::AccessDenied
        }
        Some(ErrorCode::OperationInterrupted) => Reason::Interrupted,
        Some(ErrorCode::DatabaseBusy | ErrorCode::DatabaseLocked) => Reason::Busy,
        Some(ErrorCode::ConstraintViolation) => Reason::Constraint,
        _ => Reason::Failed,
    };
    let message = match (reason, refused) {
        (Reason::AccessDenied, Some(what)) => {
            format!("the host does not let SQLite open `{what}`: {message}")
        }
        _ => message,
    };
    sqlite_err(heap, reason, code, &message)
}

/// The timeout of `ms` milliseconds: none for one too long to reach, and an
/// immediate one for one that is negative or not a number.
fn timeout_of(ms: f64) -> Option<Duration> {
    match Duration::try_from_secs_f64(ms / 1000.0) {
        Ok(timeout) => Some(timeout),
        Err(_) if ms > 0.0 => None,
        Err(_) => Some(Duration::ZERO),
    }
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use super::timeout_of;

    #[test]
    fn a_timeout_too_long_to_reach_is_none_and_a_negative_one_is_immediate() {
        assert_eq!(timeout_of(1500.0), Some(Duration::from_millis(1500)));
        assert_eq!(timeout_of(f64::INFINITY), None);
        assert_eq!(timeout_of(-1.0), Some(Duration::ZERO));
        assert_eq!(timeout_of(f64::NAN), Some(Duration::ZERO));
    }
}
