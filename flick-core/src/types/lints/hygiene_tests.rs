use crate::types::lint_tests::assert_fix;

#[test]
fn two_literals_are_one() {
    assert_fix(
        "f : String\nlet f = \"Hello, \" ++ \"world\"\n",
        "FLICK-T053",
        "f : String\nlet f = \"Hello, world\"\n",
    );
}
