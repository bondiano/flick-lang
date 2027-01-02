//! Browser compiler session tests for proven loop-bound reads (#2758, #2763, #2764, #2765).

use serde_json::Value;

use super::json;
use crate::Session;

#[test]
fn binary_search_loop_bounds_diagnostics() {
    let proven = include_str!("../../docs/src/playground/examples/binary-search.fl");
    assert!(
        proven.contains("values[middle]"),
        "playground binary-search example should use proof-adaptive values[middle]"
    );
    let mut session = Session::new();
    assert_eq!(
        json(&session.update(proven)),
        Value::Array(Vec::new()),
        "playground binary-search checks cleanly via loop invariant inference"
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
    let message = arr[0]["message"].as_str().expect("message");
    assert!(
        message.contains("`middle >= 0` and `middle < List.length values`"),
        "{message}"
    );
    assert!(
        message.contains("without a proof, `values[middle]` returns an `Option`"),
        "{message}"
    );
    let read = "values[middle]";
    let expected_from = broken.find(read).expect("read");
    assert_eq!(
        arr[0]["from"].as_u64(),
        Some(u64::try_from(expected_from).expect("offset"))
    );
    assert_eq!(
        arr[0]["to"].as_u64(),
        Some(u64::try_from(expected_from + read.len()).expect("offset"))
    );

    // Explicit `List.get middle values` also checks cleanly and reports T142 when weakened.
    let explicit = proven.replace("values[middle]", "List.get middle values");
    assert_eq!(
        json(&session.update(&explicit)),
        Value::Array(Vec::new()),
        "explicit List.get checks cleanly"
    );
    let explicit_broken = explicit.replace(
        "if low >= high then break None",
        "if low > high then break None",
    );
    let exp_errors = json(&session.update(&explicit_broken));
    let exp_arr = exp_errors.as_array().expect("diagnostics array");
    assert_eq!(exp_arr.len(), 1, "{exp_errors}");
    assert_eq!(exp_arr[0]["code"], "FLICK-T142", "{exp_errors}");
    assert!(
        exp_arr[0]["message"]
            .as_str()
            .expect("message")
            .contains("`List.at middle values`"),
        "{exp_errors}"
    );

    // Restoring `>=` clears the diagnostic cleanly in the same live session.
    assert_eq!(
        json(&session.update(proven)),
        Value::Array(Vec::new()),
        "restoring >= clears FLICK-T142"
    );

    // Injecting `low = -1; continue` breaks the invariant on a later iteration.
    let bad_continue = proven.replace(
        "    if value < target then low = middle + 1 else high = middle",
        "    if value == 0 then {\n      low = -1\n      continue\n    }\n    if value < target then low = middle + 1 else high = middle",
    );
    let cont_errors = json(&session.update(&bad_continue));
    let cont_arr = cont_errors.as_array().expect("diagnostics array");
    assert_eq!(cont_arr.len(), 1, "{cont_errors}");
    assert_eq!(cont_arr[0]["code"], "FLICK-T142", "{cont_errors}");

    // Reverting restores zero diagnostics in the same session.
    assert_eq!(
        json(&session.update(proven)),
        Value::Array(Vec::new()),
        "reverting bad continue clears FLICK-T142"
    );
}
