//! A backend that tells of its phases, and ones that tell nonsense.

use std::hint;

use flick_backend::Inputs;

pub fn report(inputs: &dyn Inputs, case: &str) {
    let spans = inputs.spans();
    if !spans.begin(&["outer", "inner"], &["turns"]) {
        return;
    }
    match case {
        "spans-left" => spans.leave(),
        "spans-unnamed" => spans.enter(2),
        "spans-uncounted" => spans.count(1, 1),
        "spans-twice" => {
            spans.begin(&[], &[]);
        }
        _ => {
            spans.enter(0);
            spans.count(0, 2);
            spans.enter(1);
            hint::black_box(vec![1_u8; 8 << 20]);
            spans.leave();
            spans.count(0, 3);
            spans.leave();
        }
    }
}
