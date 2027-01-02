use flick_core::types::{builtins, builtins_of};

use super::{builtin_interfaces, read};

#[test]
fn saved_interfaces_read_back_as_the_check_gives_them() {
    let saved = builtin_interfaces();
    let read = read(saved.as_bytes()).expect("this build reads what it saved");
    assert_eq!(read.len(), builtins().len());
    for (read, checked) in read.iter().zip(builtins()) {
        assert_eq!(read, checked, "`{}`", checked.module);
    }
}

/// One saved list serves the playground and the REPL, which check in
/// different modes.
#[test]
fn both_modes_have_the_same_interfaces() {
    assert_eq!(builtins_of(false), builtins_of(true));
}

#[test]
fn a_file_of_another_build_or_a_damaged_one_is_refused() {
    let saved = builtin_interfaces();
    let half = &saved[..saved.floor_char_boundary(saved.len() / 2)];
    let other_seal = saved.replacen(r#"{"seal":""#, r#"{"seal":"0"#, 1);
    let edited = saved.replacen("\"Prelude\"", "\"Prelud3\"", 1);
    for bad in ["", "null", half, &other_seal, &edited] {
        assert!(read(bad.as_bytes()).is_none());
    }
}
