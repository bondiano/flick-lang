//! Browser compiler session tests for proven loop-bound reads (#2758, #2764).

use serde_json::Value;

use super::json;
use crate::Session;

#[test]
fn binary_search_loop_bounds_baseline_diagnostics() {
    let original = include_str!("../../docs/src/playground/examples/binary-search.fl");
    let mut session = Session::new();
    assert_eq!(
        json(&session.update(original)),
        Value::Array(Vec::new()),
        "original playground binary-search checks cleanly"
    );

    let guarded = original.replace(
        "    match List.get middle values with\n    | None -> break None\n    | Some value ->\n      if value == target then break (Some middle)\n      if value < target then low = middle + 1 else high = middle",
        "    if middle >= 0 && middle < List.length values then {\n      let value = List.get_proven middle values\n      if value == target then break (Some middle)\n      if value < target then low = middle + 1 else high = middle\n    } else\n      break None",
    );
    assert_eq!(
        json(&session.update(&guarded)),
        Value::Array(Vec::new()),
        "explicitly guarded get_proven in binary-search checks cleanly"
    );

    let proposed = original.replace(
        "    match List.get middle values with\n    | None -> break None\n    | Some value ->\n      if value == target then break (Some middle)\n      if value < target then low = middle + 1 else high = middle",
        "    let value = List.get_proven middle values\n    if value == target then break (Some middle)\n    if value < target then low = middle + 1 else high = middle",
    );
    let errors = json(&session.update(&proposed));
    let arr = errors.as_array().expect("diagnostics array");
    assert_eq!(arr.len(), 1, "expected one baseline T142: {errors}");
    assert_eq!(arr[0]["code"], "FLICK-T142", "{errors}");
    let message = arr[0]["message"].as_str().expect("message");
    assert!(
        message.contains("`middle >= 0` and `middle < List.length values`"),
        "{message}"
    );
    let read = "List.get_proven middle values";
    let expected_from = proposed.find(read).expect("read");
    assert_eq!(
        arr[0]["from"].as_u64(),
        Some(u64::try_from(expected_from).expect("offset"))
    );
    assert_eq!(
        arr[0]["to"].as_u64(),
        Some(u64::try_from(expected_from + read.len()).expect("offset"))
    );
}
