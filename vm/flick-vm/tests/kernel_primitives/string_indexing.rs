//! Regression tests for issue #1851: O(1) string indexing, O(1) fuel accounting,
//! Unicode/surrogate parity across string intrinsics, and `utf16_cache` lifecycle.

use std::slice;

use flick_core::ir::memory::{Intrinsic, StringIntrinsic};
use flick_core::ir::{BinOp, Lit};
use flick_vm::reference::{Error, Heap, LimitKind, Value};
use flick_vm::stdlib::{CountingHooks, eval_primitive, eval_string_predicate};

use super::{drop_all, eval_bin, eval_prim, show_str};

fn option_str_show(heap: &mut Heap, opt: &Value) -> Option<String> {
    if heap.tag(opt).expect("option tag") == "Prelude.Option.Some" {
        let inner = heap.project(opt, 0).expect("option payload");
        let rendered = show_str(heap, &inner);
        heap.drop_value(inner).expect("drop option payload");
        Some(rendered)
    } else {
        assert_eq!(heap.tag(opt), Ok("Prelude.Option.None"));
        None
    }
}

fn option_int_val(heap: &Heap, opt: &Value) -> Option<i32> {
    if heap.tag(opt).expect("option tag") == "Prelude.Option.Some" {
        match *heap.field(opt, 0).expect("option int") {
            Value::Int(n) => Some(n),
            ref other => panic!("expected Int payload, got {other:?}"),
        }
    } else {
        assert_eq!(heap.tag(opt), Ok("Prelude.Option.None"));
        None
    }
}

fn list_shown(heap: &mut Heap, list: &Value) -> Vec<String> {
    let mut out = Vec::new();
    let mut i = 0;
    while let Ok(item) = heap.project(list, i) {
        out.push(show_str(heap, &item));
        heap.drop_value(item).expect("drop list item");
        i += 1;
    }
    out
}

fn slice_str(heap: &mut Heap, subject: &Value, start: i32, end: i32, fuel: &mut u64) -> Value {
    let args = [
        Value::Int(start),
        Value::Int(end),
        heap.dup(subject).expect("dup subject"),
    ];
    let out =
        eval_prim(heap, Intrinsic::String(StringIntrinsic::Slice), &args, fuel).expect("slice");
    drop_all(heap, args);
    out
}

type IndexCase<'a> = (i32, Option<&'a str>, Option<i32>, Option<i32>);

fn check_indexing_table(
    heap: &mut Heap,
    sample: &Value,
    label: &str,
    cases: &[IndexCase<'_>],
    fuel: &mut u64,
) {
    for &(idx, want_at, want_code, want_cp) in cases {
        let args = [Value::Int(idx), heap.dup(sample).expect("dup")];
        let at_val =
            eval_prim(heap, Intrinsic::String(StringIntrinsic::At), &args, fuel).expect("at");
        let char_at_val = eval_prim(
            heap,
            Intrinsic::String(StringIntrinsic::CharAt),
            &args,
            fuel,
        )
        .expect("char_at");
        let code_val = eval_prim(
            heap,
            Intrinsic::String(StringIntrinsic::CharCodeAt),
            &args,
            fuel,
        )
        .expect("char_code_at");
        let point_val = eval_prim(
            heap,
            Intrinsic::String(StringIntrinsic::CodePointAt),
            &args,
            fuel,
        )
        .expect("code_point_at");
        let want_char_at = if idx < 0 { None } else { want_at };
        assert_eq!(
            option_str_show(heap, &at_val).as_deref(),
            want_at,
            "{label} at({idx})"
        );
        assert_eq!(
            option_str_show(heap, &char_at_val).as_deref(),
            want_char_at,
            "{label} char_at({idx})"
        );
        assert_eq!(
            option_int_val(heap, &code_val),
            want_code,
            "{label} char_code_at({idx})"
        );
        assert_eq!(
            option_int_val(heap, &point_val),
            want_cp,
            "{label} code_point_at({idx})"
        );
        drop_all(heap, args);
        drop_all(heap, [at_val, char_at_val, code_val, point_val]);
    }
}

#[test]
fn at_char_at_char_code_at_code_point_at_unicode_and_bounds() {
    let mut heap = Heap::new();
    let mut fuel = 100_000;

    let ascii = heap.literal(&Lit::String("hello".into())).expect("ascii");
    let bmp = heap.literal(&Lit::String("é中".into())).expect("bmp");
    let astral = heap.literal(&Lit::String("a😀b".into())).expect("astral");
    let high = slice_str(&mut heap, &astral, 1, 2, &mut fuel);
    let low = slice_str(&mut heap, &astral, 2, 3, &mut fuel);
    let rev_pair = eval_bin(&mut heap, BinOp::Concat, &low, &high, &mut fuel).expect("concat");
    let a_lit = heap.literal(&Lit::String("a".into())).expect("a");
    let trailing_hi = eval_bin(&mut heap, BinOp::Concat, &a_lit, &high, &mut fuel).expect("concat");

    check_indexing_table(
        &mut heap,
        &ascii,
        "ascii",
        &[
            (0, Some("\"h\""), Some(104), Some(104)),
            (4, Some("\"o\""), Some(111), Some(111)),
            (-1, Some("\"o\""), None, None),
            (-5, Some("\"h\""), None, None),
            (-6, None, None, None),
            (5, None, None, None),
            (i32::MIN, None, None, None),
            (i32::MAX, None, None, None),
        ],
        &mut fuel,
    );
    check_indexing_table(
        &mut heap,
        &bmp,
        "bmp",
        &[
            (0, Some("\"é\""), Some(0x00E9), Some(0x00E9)),
            (1, Some("\"中\""), Some(0x4E2D), Some(0x4E2D)),
            (-1, Some("\"中\""), None, None),
            (-2, Some("\"é\""), None, None),
            (-3, None, None, None),
            (2, None, None, None),
        ],
        &mut fuel,
    );
    check_indexing_table(
        &mut heap,
        &astral,
        "astral",
        &[
            (0, Some("\"a\""), Some(97), Some(97)),
            (1, Some("\"\\ud83d\""), Some(0xD83D), Some(0x1F600)),
            (2, Some("\"\\ude00\""), Some(0xDE00), Some(0xDE00)),
            (3, Some("\"b\""), Some(98), Some(98)),
            (-1, Some("\"b\""), None, None),
            (-2, Some("\"\\ude00\""), None, None),
            (-3, Some("\"\\ud83d\""), None, None),
            (-4, Some("\"a\""), None, None),
            (-5, None, None, None),
            (4, None, None, None),
        ],
        &mut fuel,
    );
    check_indexing_table(
        &mut heap,
        &rev_pair,
        "reversed_surrogates",
        &[
            (0, Some("\"\\ude00\""), Some(0xDE00), Some(0xDE00)),
            (1, Some("\"\\ud83d\""), Some(0xD83D), Some(0xD83D)),
            (-1, Some("\"\\ud83d\""), None, None),
        ],
        &mut fuel,
    );
    check_indexing_table(
        &mut heap,
        &trailing_hi,
        "trailing_high",
        &[
            (0, Some("\"a\""), Some(97), Some(97)),
            (1, Some("\"\\ud83d\""), Some(0xD83D), Some(0xD83D)),
            (2, None, None, None),
        ],
        &mut fuel,
    );

    drop_all(
        &mut heap,
        [ascii, bmp, astral, high, low, rev_pair, a_lit, trailing_hi],
    );
    heap.finish().expect("zero heap leaks");
}

#[test]
fn o1_fuel_for_length_and_indexing_ascii_and_non_ascii() {
    let mut heap = Heap::new();
    let short_ascii = heap
        .literal(&Lit::String("a".repeat(10)))
        .expect("short ascii");
    let long_ascii = heap
        .literal(&Lit::String("a".repeat(50_000)))
        .expect("long ascii");
    let short_uni = heap
        .literal(&Lit::String("😀".repeat(5)))
        .expect("short uni");
    let long_uni = heap
        .literal(&Lit::String("😀".repeat(25_000)))
        .expect("long uni");

    let charge_of = |heap: &mut Heap, kind: Intrinsic, args: &[Value]| -> u64 {
        let mut fuel = 1_000_000;
        let mut hooks = CountingHooks::new(&mut fuel);
        let res = eval_primitive(heap, kind, args, &mut hooks).expect("prim ok");
        heap.drop_value(res).expect("drop res");
        hooks.fuel_charged
    };

    for (label, short_v, long_v) in [
        ("ascii", &short_ascii, &long_ascii),
        ("non-ascii", &short_uni, &long_uni),
    ] {
        let f_short_len = charge_of(&mut heap, Intrinsic::StringLength, slice::from_ref(short_v));
        let f_long_len = charge_of(&mut heap, Intrinsic::StringLength, slice::from_ref(long_v));
        assert_eq!(
            f_short_len, f_long_len,
            "{label} StringLength fuel must be O(1)"
        );
        assert!(
            f_long_len <= 5,
            "{label} StringLength fuel {f_long_len} > 5"
        );

        for op in [
            StringIntrinsic::At,
            StringIntrinsic::CharAt,
            StringIntrinsic::CharCodeAt,
            StringIntrinsic::CodePointAt,
        ] {
            let short_args = [Value::Int(4), heap.dup(short_v).expect("dup")];
            let long_args = [Value::Int(24_998), heap.dup(long_v).expect("dup")];
            let f_short = charge_of(&mut heap, Intrinsic::String(op), &short_args);
            let f_long = charge_of(&mut heap, Intrinsic::String(op), &long_args);
            drop_all(&mut heap, short_args);
            drop_all(&mut heap, long_args);
            assert_eq!(
                f_short, f_long,
                "{label} {op:?} fuel must be identical for 10 vs 50k"
            );
            assert!(f_long <= 5, "{label} {op:?} fuel {f_long} > 5");
        }

        // Bounded slices and suffix checks must charge O(slice/suffix len), never O(50_000).
        let take_args = [Value::Int(3), heap.dup(long_v).expect("dup")];
        let f_take_l = charge_of(
            &mut heap,
            Intrinsic::String(StringIntrinsic::TakeLeft),
            &take_args,
        );
        let f_take_r = charge_of(
            &mut heap,
            Intrinsic::String(StringIntrinsic::TakeRight),
            &take_args,
        );
        drop_all(&mut heap, take_args);
        assert!(
            f_take_l <= 10 && f_take_r <= 10,
            "{label} take fuel: {f_take_l}/{f_take_r}"
        );

        let slice_args = [
            Value::Int(10),
            Value::Int(13),
            heap.dup(long_v).expect("dup"),
        ];
        let f_slice = charge_of(
            &mut heap,
            Intrinsic::String(StringIntrinsic::Slice),
            &slice_args,
        );
        let f_sub = charge_of(
            &mut heap,
            Intrinsic::String(StringIntrinsic::Substring),
            &slice_args,
        );
        drop_all(&mut heap, slice_args);
        assert!(
            f_slice <= 10 && f_sub <= 10,
            "{label} slice fuel: {f_slice}/{f_sub}"
        );

        let suf = heap.literal(&Lit::String("aa".into())).expect("suf");
        let end_args = [suf, heap.dup(long_v).expect("dup")];
        let f_end = charge_of(
            &mut heap,
            Intrinsic::String(StringIntrinsic::EndsWith),
            &end_args,
        );
        drop_all(&mut heap, end_args);
        assert!(f_end <= 10, "{label} ends_with fuel {f_end} > 10");
    }

    drop_all(&mut heap, [short_ascii, long_ascii, short_uni, long_uni]);
    heap.finish().expect("zero heap leaks");
}

#[test]
fn surrogate_and_lone_surrogate_search_and_split_parity() {
    let mut heap = Heap::new();
    let mut fuel = 100_000;

    let earth = heap.literal(&Lit::String("a🌍b".into())).expect("earth");
    let high = slice_str(&mut heap, &earth, 1, 2, &mut fuel);
    let low = slice_str(&mut heap, &earth, 2, 3, &mut fuel);
    let globe = heap.literal(&Lit::String("🌍".into())).expect("globe");

    // StartsWith / EndsWith / Includes on valid UTF-8 and lone surrogates
    assert_eq!(
        eval_string_predicate(&heap, Intrinsic::StringStartsWith, &high, &globe),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        eval_string_predicate(&heap, Intrinsic::StringStartsWith, &low, &globe),
        Ok(Value::Bool(false))
    );
    assert_eq!(
        eval_string_predicate(&heap, Intrinsic::StringIncludes, &low, &earth),
        Ok(Value::Bool(true))
    );

    let ew_lo = [heap.dup(&low).expect("dup"), heap.dup(&globe).expect("dup")];
    let ew_hi = [
        heap.dup(&high).expect("dup"),
        heap.dup(&globe).expect("dup"),
    ];
    assert_eq!(
        eval_prim(
            &mut heap,
            Intrinsic::String(StringIntrinsic::EndsWith),
            &ew_lo,
            &mut fuel
        ),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        eval_prim(
            &mut heap,
            Intrinsic::String(StringIntrinsic::EndsWith),
            &ew_hi,
            &mut fuel
        ),
        Ok(Value::Bool(false))
    );
    drop_all(&mut heap, ew_lo);
    drop_all(&mut heap, ew_hi);

    // IndexOf / LastIndexOf for lone surrogates inside valid UTF-8 string
    let earth2 = eval_bin(&mut heap, BinOp::Concat, &earth, &earth, &mut fuel).expect("concat");
    let idx_args = [
        heap.dup(&low).expect("dup"),
        heap.dup(&earth2).expect("dup"),
    ];
    let first_idx = eval_prim(
        &mut heap,
        Intrinsic::String(StringIntrinsic::IndexOf),
        &idx_args,
        &mut fuel,
    )
    .expect("index_of");
    let last_idx = eval_prim(
        &mut heap,
        Intrinsic::String(StringIntrinsic::LastIndexOf),
        &idx_args,
        &mut fuel,
    )
    .expect("last_index_of");
    assert_eq!(option_int_val(&heap, &first_idx), Some(2));
    assert_eq!(option_int_val(&heap, &last_idx), Some(6));
    drop_all(&mut heap, idx_args);
    drop_all(&mut heap, [first_idx, last_idx, earth2]);

    // Split by lone surrogate splits supplementary scalar cleanly
    let split_args = [
        heap.dup(&high).expect("dup"),
        heap.dup(&earth).expect("dup"),
    ];
    let split_res = eval_prim(
        &mut heap,
        Intrinsic::String(StringIntrinsic::Split),
        &split_args,
        &mut fuel,
    )
    .expect("split");
    assert_eq!(
        list_shown(&mut heap, &split_res),
        vec!["\"a\"", "\"\\udf0db\""]
    );
    drop_all(&mut heap, split_args);
    drop_all(&mut heap, [earth, high, low, globe, split_res]);
    heap.finish().expect("zero heap leaks");
}

#[test]
fn surrogate_and_lone_surrogate_lines_and_chars_parity() {
    let mut heap = Heap::new();
    let mut fuel = 100_000;

    let earth = heap.literal(&Lit::String("a🌍b".into())).expect("earth");
    let high = slice_str(&mut heap, &earth, 1, 2, &mut fuel);
    let low = slice_str(&mut heap, &earth, 2, 3, &mut fuel);
    // Lines & LinesWithSeparators preserve lone surrogates inside `Data::Utf16`
    let crlf = heap.literal(&Lit::String("\r\n".into())).expect("crlf");
    let nl_ok = heap.literal(&Lit::String("\nok".into())).expect("nl_ok");
    let part1 = eval_bin(&mut heap, BinOp::Concat, &high, &crlf, &mut fuel).expect("concat");
    let part2 = eval_bin(&mut heap, BinOp::Concat, &low, &nl_ok, &mut fuel).expect("concat");
    let multi = eval_bin(&mut heap, BinOp::Concat, &part1, &part2, &mut fuel).expect("concat");

    let lines_plain = eval_prim(
        &mut heap,
        Intrinsic::String(StringIntrinsic::Lines),
        slice::from_ref(&multi),
        &mut fuel,
    )
    .expect("lines");
    let lines_sep = eval_prim(
        &mut heap,
        Intrinsic::String(StringIntrinsic::LinesWithSeparators),
        slice::from_ref(&multi),
        &mut fuel,
    )
    .expect("lines_with_separators");
    assert_eq!(
        list_shown(&mut heap, &lines_plain),
        vec!["\"\\ud83c\"", "\"\\udf0d\"", "\"ok\""]
    );
    assert_eq!(
        list_shown(&mut heap, &lines_sep),
        vec!["\"\\ud83c\\r\\n\"", "\"\\udf0d\\n\"", "\"ok\""]
    );

    // Chars preserves lone surrogates and keeps valid surrogate pairs together
    let mixed = eval_bin(&mut heap, BinOp::Concat, &high, &earth, &mut fuel).expect("concat");
    let chars_res = eval_prim(
        &mut heap,
        Intrinsic::String(StringIntrinsic::Chars),
        slice::from_ref(&mixed),
        &mut fuel,
    )
    .expect("chars");
    assert_eq!(
        list_shown(&mut heap, &chars_res),
        vec!["\"\\ud83c\"", "\"a\"", "\"🌍\"", "\"b\""]
    );

    drop_all(
        &mut heap,
        [
            earth,
            high,
            low,
            crlf,
            nl_ok,
            part1,
            part2,
            multi,
            lines_plain,
            lines_sep,
            mixed,
            chars_res,
        ],
    );
    heap.finish().expect("zero heap leaks");
}

#[test]
fn utf16_cache_eviction_and_sandbox_byte_limit_determinism() {
    let mut heap = Heap::new();
    let mut fuel = 100_000;

    // 1. Indexing a non-ASCII string leaves `live_bytes()` unchanged; dropping & slot reuse
    //    evicts the cached UTF-16 table so a recycled slot never sees stale code units.
    let first = heap.literal(&Lit::String("😀é".into())).expect("first");
    let live_before = heap.live_bytes();
    let args1 = [Value::Int(0), heap.dup(&first).expect("dup")];
    let code1 = eval_prim(
        &mut heap,
        Intrinsic::String(StringIntrinsic::CharCodeAt),
        &args1,
        &mut fuel,
    )
    .expect("char_code_at");
    assert_eq!(option_int_val(&heap, &code1), Some(0xD83D));
    drop_all(&mut heap, args1);
    heap.drop_value(code1).expect("drop code1");
    assert_eq!(
        heap.live_bytes(),
        live_before,
        "utf16_cache must not perturb live_bytes"
    );

    heap.drop_value(first).expect("drop first");
    let recycled = heap.literal(&Lit::String("中z".into())).expect("recycled");
    let args2 = [Value::Int(0), heap.dup(&recycled).expect("dup")];
    let code2 = eval_prim(
        &mut heap,
        Intrinsic::String(StringIntrinsic::CharCodeAt),
        &args2,
        &mut fuel,
    )
    .expect("char_code_at");
    assert_eq!(option_int_val(&heap, &code2), Some(0x4E2D));
    drop_all(&mut heap, args2);
    drop_all(&mut heap, [code2, recycled]);
    heap.finish().expect("zero leaks after slot reuse");

    // 2. Sandbox `byte_limit` prevents non-ASCII cache DoS while transparently evicting
    //    stale cache entries across multiple non-ASCII strings.
    let s1 = heap.literal(&Lit::String("😀".repeat(200))).expect("s1"); // 800 B UTF-8, 800 B UTF-16
    let s2 = heap.literal(&Lit::String("é".repeat(400))).expect("s2"); // 800 B UTF-8, 800 B UTF-16
    let base_live = heap.live_bytes();
    // Budget fits `live_bytes + one cached string (800 B)` + small Option cell, not both caches at once.
    heap.set_byte_limit(Some(base_live + 1_024));
    let mut hooks_fuel = 10_000;
    for (sample, expected) in [(&s1, 0xD83D), (&s2, 0x00E9), (&s1, 0xD83D)] {
        let args = [Value::Int(0), heap.dup(sample).expect("dup")];
        let res = eval_prim(
            &mut heap,
            Intrinsic::String(StringIntrinsic::CharCodeAt),
            &args,
            &mut hooks_fuel,
        )
        .expect("transparent cache eviction keeps both indexable");
        assert_eq!(option_int_val(&heap, &res), Some(expected));
        drop_all(&mut heap, args);
        heap.drop_value(res).expect("drop res");
    }

    // Tight limit smaller than `live_bytes + single UTF-16 cache` rejects cleanly with HeapMemory.
    heap.set_byte_limit(Some(base_live + 100));
    let huge = heap
        .literal(&Lit::String("a".repeat(20) + "😀"))
        .expect("small");
    let live_after = heap.live_bytes();
    heap.set_byte_limit(Some(live_after + 10)); // 22 UTF-16 units = 44 B > 10 B headroom
    let mut f = 10_000;
    let err = eval_prim(
        &mut heap,
        Intrinsic::StringLength,
        slice::from_ref(&huge),
        &mut f,
    );
    assert_eq!(err, Err(Error::LimitExceeded(LimitKind::HeapMemory)));

    heap.set_byte_limit(None);
    drop_all(&mut heap, [s1, s2, huge]);
    heap.finish()
        .expect("zero leaks after sandbox byte_limit check");
}
