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
        2_145_009_476,
        1_287_837_200,
        1_746_288_168,
        0,
        0,
        420_121_815,
        180_131_770,
        136_130_117,
        1_706_625_291,
        0,
        0,
        2_126_816_794,
        0,
        2_620_332_605,
        0,
        0,
        0,
        813_515_628,
        3_080_011_306,
        766_473_247,
        259_036_644,
        3_803_674_234,
        1_654_582_791,
        2_076_114_405,
        1_276_864_449,
    ];
    let call_result: &[u32] = &[
        6_841_408,
        286_579_900,
        1_956_806_634,
        0,
        0,
        83_902_551,
        3_758_958_604,
        2_336_637_770,
        3_702_274_877,
        1_133_646_519,
        2_549_154_834,
        0,
        374_126_591,
        992_320_574,
        0,
        0,
        0,
        0,
        0,
        0,
        16_016,
        2_234_384_120,
        548_752_107,
        1_022_958_057,
        2_417_272_102,
        2_883_082_045,
        2_341_072_621,
        82_765_480,
        20_842_799,
        3_767_496_774,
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
