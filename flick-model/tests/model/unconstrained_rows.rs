//! Rows and captures of a call that nothing in the program constrains.

use flick_model::generate;

use crate::props::{core, model};

/// An unused result leaves the row and capture metas of its call unsolved,
/// `v : (a ->{r; e} b) -> a ->{r; e} b` applied to a pure callback. Nothing
/// makes them more than empty, so the initialization is pure and both
/// checkers accept it. Cases the model properties found; the choices are the
/// ones proptest printed.
#[test]
fn an_initialization_with_unconstrained_rows_is_pure() {
    let task_result: &[u32] = &[
        2145009476, 1287837200, 1746288168, 0, 0, 420121815, 180131770, 136130117, 1706625291, 0,
        0, 2126816794, 0, 2620332605, 0, 0, 0, 813515628, 3080011306, 766473247, 259036644,
        3803674234, 1654582791, 2076114405, 1276864449,
    ];
    let call_result: &[u32] = &[
        6841408, 286579900, 1956806634, 0, 0, 83902551, 3758958604, 2336637770, 3702274877,
        1133646519, 2549154834, 0, 374126591, 992320574, 0, 0, 0, 0, 0, 0, 16016, 2234384120,
        548752107, 1022958057, 2417272102, 2883082045, 2341072621, 82765480, 20842799, 3767496774,
    ];
    for c in [task_result, call_result] {
        let p = generate::program(c);
        let source = generate::source(&p);
        assert!(
            source.contains("(a ->{r; e} b) -> a ->{r; e} b"),
            "{source}"
        );
        assert_eq!(model(&p), Ok(()), "{source}");
        assert_eq!(core(&source), Vec::<String>::new(), "{source}");
    }
}
