use super::fmt;

/// Long multi-error or-patterns wrap before each `|` and remain idempotent.
#[test]
fn wraps_long_multi_error_or_patterns() {
    let src = "let publish slug =\n  try Ok (send slug) with\n  | Unprocessable found | Unauthorized found | Forbidden found | NotFound found | TooManyRequests found -> Err found\n";
    let formatted = fmt(src);
    assert_eq!(
        formatted,
        "let publish slug =\n  try Ok (send slug) with\n  | Unprocessable found\n    | Unauthorized found\n    | Forbidden found\n    | NotFound found\n    | TooManyRequests found ->\n    Err found\n"
    );
    assert_eq!(fmt(&formatted), formatted);
}
