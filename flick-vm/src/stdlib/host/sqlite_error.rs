//! The `Vm.Sqlite.SqliteError` values the SQLite host service fails with,
//! shared by runtimes with and without the `sqlite` feature.

use flick_core::ir::Lit;

use crate::reference::{Error, Heap, Value};

/// A constructor of `Vm.Sqlite.Reason`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(
    not(all(feature = "sqlite", not(target_arch = "wasm32"))),
    expect(dead_code, reason = "only a runtime with SQLite fails with the others")
)]
pub(crate) enum Reason {
    Unavailable,
    AccessDenied,
    Interrupted,
    Busy,
    Constraint,
    Failed,
}

impl Reason {
    const fn tag(self) -> &'static str {
        match self {
            Self::Unavailable => "Vm.Sqlite.Reason.Unavailable",
            Self::AccessDenied => "Vm.Sqlite.Reason.AccessDenied",
            Self::Interrupted => "Vm.Sqlite.Reason.Interrupted",
            Self::Busy => "Vm.Sqlite.Reason.Busy",
            Self::Constraint => "Vm.Sqlite.Reason.Constraint",
            Self::Failed => "Vm.Sqlite.Reason.Failed",
        }
    }
}

/// `Err (SqliteError { reason, code, message })`.
pub(crate) fn sqlite_err(
    heap: &mut Heap,
    reason: Reason,
    code: i32,
    message: &str,
) -> Result<Value, Error> {
    let message = heap.literal(&Lit::String(message.to_owned()))?;
    let reason = heap.construct(reason.tag(), vec![])?;
    // Fields in the canonical alphabetical order of a record.
    let failure = heap.allocate_record(vec![
        ("code".into(), Value::Int(code)),
        ("message".into(), message),
        ("reason".into(), reason),
    ]);
    let error = heap.construct("Vm.Sqlite.SqliteError.SqliteError", vec![failure])?;
    heap.construct("Prelude.Result.Err", vec![error])
}

/// The failure of an open on a runtime that cannot run SQLite, saying why.
pub(crate) fn unavailable(heap: &mut Heap, why: &str) -> Result<Value, Error> {
    sqlite_err(heap, Reason::Unavailable, 0, why)
}

/// Why this build has no SQLite.
#[cfg(not(all(feature = "sqlite", not(target_arch = "wasm32"))))]
pub(crate) const NOT_BUILT: &str = "this flick-vm runtime was built without the `sqlite` feature; rebuild it with \
     `--features sqlite` to open SQLite databases";
