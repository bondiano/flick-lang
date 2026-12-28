//! Browser compiler session tests for proven loop-bound reads (#2758, #2763, #2764).

use serde_json::Value;

use super::json;
use crate::Session;

#[test]
fn binary_search_loop_bounds_diagnostics() {
    let original = include_str!("../../docs/src/playground/examples/binary-search.fl");
    let mut session = Session::new();
    assert_eq!(
        json(&session.update(original)),
        Value::Array(Vec::new()),
        "original playground binary-search checks cleanly"
    );

    let proven = original.replace(
        "    match List.get middle values with\n    | None -> break None\n    | Some value ->\n      if value == target then break (Some middle)\n      if value < target then low = middle + 1 else high = middle",
        "    let value = List.get_proven middle values\n    if value == target then break (Some middle)\n    if value < target then low = middle + 1 else high = middle",
    );
    assert_eq!(
        json(&session.update(&proven)),
        Value::Array(Vec::new()),
        "proven get_proven in binary-search checks cleanly via loop invariant inference"
    );

    // Weakening `>=` to `>` breaks the invariant and reports FLICK-T142 at the read.
    let broken = proven.replace(
        "if low >= high then break None",
        "if low > high then break None",
    );
    let errors = json(&session.update(&broken));
    let arr = errors.as_array().expect("diagnostics array");
    assert_eq!(
        arr.len(),
        1,
        "expected one T142 on weakened guard: {errors}"
    );
    assert_eq!(arr[0]["code"], "FLICK-T142", "{errors}");
    let read = "List.get_proven middle values";
    let expected_from = broken.find(read).expect("read");
    assert_eq!(
        arr[0]["from"].as_u64(),
        Some(u64::try_from(expected_from).expect("offset"))
    );
    assert_eq!(
        arr[0]["to"].as_u64(),
        Some(u64::try_from(expected_from + read.len()).expect("offset"))
    );

    // Restoring `>=` clears the diagnostic cleanly in the same live session.
    assert_eq!(
        json(&session.update(&proven)),
        Value::Array(Vec::new()),
        "restoring >= clears FLICK-T142"
    );
}
