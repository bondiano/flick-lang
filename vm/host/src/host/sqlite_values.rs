//! `Vm.Sqlite.Value` and `Vm.Sqlite.Rows` to and from SQLite's values.

use flick_core::ir::Lit;
use rusqlite::types::Value as SqlValue;

use flick_vm_core::{Data, Error, Heap, Value};

use super::error_map::{expect_float, list_slice, vec_to_string_list};

/// The parameters of a statement from a `List Vm.Sqlite.Value`.
pub(super) fn params_from_list(heap: &Heap, list: &Value) -> Result<Vec<SqlValue>, Error> {
    list_slice(heap, list)?
        .iter()
        .map(|value| param(heap, value))
        .collect()
}

fn param(heap: &Heap, value: &Value) -> Result<SqlValue, Error> {
    let tag = heap.tag(value)?;
    Ok(match tag {
        "Vm.Sqlite.Value.Null" => SqlValue::Null,
        "Vm.Sqlite.Value.Integer" => match heap.field(value, 0)? {
            Value::Int64(n) => SqlValue::Integer(*n),
            _ => {
                return Err(Error::UnsupportedPrimitive(
                    "malformed Vm.Sqlite.Value.Integer".into(),
                ));
            }
        },
        "Vm.Sqlite.Value.Real" => SqlValue::Real(expect_float(heap.field(value, 0)?)?),
        "Vm.Sqlite.Value.Text" => SqlValue::Text(heap.string_lossy(heap.field(value, 0)?)?),
        "Vm.Sqlite.Value.Blob" => SqlValue::Blob(heap.bytes(heap.field(value, 0)?)?.to_vec()),
        other => {
            return Err(Error::UnsupportedPrimitive(format!(
                "expected a Vm.Sqlite.Value, got {other}"
            )));
        }
    })
}

/// A `Vm.Sqlite.Rows` record of the column names and the rows.
pub(super) fn rows_value(
    heap: &mut Heap,
    columns: Vec<String>,
    rows: Vec<Vec<SqlValue>>,
) -> Result<Value, Error> {
    let columns = vec_to_string_list(heap, columns)?;
    let mut built = Vec::with_capacity(rows.len());
    for row in rows {
        match row_value(heap, row) {
            Ok(list) => built.push(list),
            Err(err) => {
                heap.drop_values(built)?;
                heap.drop_values(vec![columns])?;
                return Err(err);
            }
        }
    }
    let rows = match heap.construct("$list", built) {
        Ok(rows) => rows,
        Err(err) => {
            heap.drop_values(vec![columns])?;
            return Err(err);
        }
    };
    // Fields in the canonical alphabetical order of a record.
    Ok(heap.allocate_record(vec![("columns".into(), columns), ("rows".into(), rows)]))
}

/// The list of one row's values, releasing those built when one fails.
fn row_value(heap: &mut Heap, row: Vec<SqlValue>) -> Result<Value, Error> {
    let mut cells = Vec::with_capacity(row.len());
    for cell in row {
        match value(heap, cell) {
            Ok(cell) => cells.push(cell),
            Err(err) => {
                heap.drop_values(cells)?;
                return Err(err);
            }
        }
    }
    heap.construct("$list", cells)
}

fn value(heap: &mut Heap, cell: SqlValue) -> Result<Value, Error> {
    match cell {
        SqlValue::Null => heap.construct("Vm.Sqlite.Value.Null", vec![]),
        SqlValue::Integer(n) => heap.construct("Vm.Sqlite.Value.Integer", vec![Value::Int64(n)]),
        SqlValue::Real(f) => heap.construct("Vm.Sqlite.Value.Real", vec![Value::Float(f)]),
        SqlValue::Text(text) => {
            let text = heap.literal(&Lit::String(text))?;
            heap.construct("Vm.Sqlite.Value.Text", vec![text])
        }
        SqlValue::Blob(bytes) => {
            let bytes = heap.allocate(Data::Bytes(bytes.into()));
            heap.construct("Vm.Sqlite.Value.Blob", vec![bytes])
        }
    }
}
