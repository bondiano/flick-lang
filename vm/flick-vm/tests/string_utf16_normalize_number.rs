//! Regression tests for issue #1224:
//! - `String.normalize` (NFC, NFD, NFKC, NFKD) preserving lone UTF-16 surrogates
//!   segment-by-segment alongside valid Unicode sequences,
//! - `String.to_number` and `Float.parse` returning `None` (never crashing) on
//!   UTF-16 lone-surrogate strings,
//! - `String.to_number`, `Float.parse`, and `String.trim*` using the exact
//!   ECMAScript whitespace set (rejecting U+0085 while accepting U+FEFF, U+00A0,
//!   etc.), across both Reference and the Engine.

use std::io;
use std::path::{Path, PathBuf};
use std::slice;

use flick_core::diagnostics::Severity;
use flick_core::ir::Lit;
use flick_core::ir::memory::{FloatIntrinsic, Intrinsic, Name, Program, StringIntrinsic};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine;
use flick_vm::reference::{self, Heap, Value};
use flick_vm::stdlib::{FuelCounter, eval_primitive, parse_float, parse_number};

struct MemHost<'a>(&'a str);

impl project::Host for MemHost<'_> {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/Main.fl") {
            Ok(self.0.as_bytes().to_vec())
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }
}

fn lower_source(src: &str, entry: &Name) -> Program {
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(
        &MemHost(src),
        &mut sources,
        None,
        &[PathBuf::from("/Main.fl")],
    );
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "compile failed: {diags:?}"
    );
    let modules: Vec<_> = comp
        .modules
        .iter()
        .map(|m| (*m.ir).clone())
        .chain(build::builtin_modules().iter().cloned())
        .collect();
    let decls: Vec<_> = comp
        .modules
        .iter()
        .map(|m| m.declarations.as_ref())
        .chain(build::builtin_declarations().iter().map(AsRef::as_ref))
        .collect();
    perceus::lower_roots_with_declarations(modules.iter(), decls, &[entry]).expect("perceus lower")
}

fn run_both_tiers_string(src: &str) -> String {
    let entry = Name::new("App.Main", "main");
    let program = lower_source(src, &entry);

    let mut heap0 = Heap::new();
    let exec0 = reference::execute_main_program(&mut heap0, &program, &entry, 2_000_000)
        .expect("reference execute");
    let out0 = heap0
        .string(&exec0.value)
        .expect("reference string")
        .to_owned();
    heap0
        .drop_value(exec0.value)
        .expect("drop reference result");
    heap0.finish().expect("reference leaked");

    let mut heap1 = Heap::new();
    let exec1 = engine::execute_main_program(&mut heap1, &program, &entry, 2_000_000)
        .expect("engine prepare")
        .expect("engine execute");
    let out1 = heap1
        .string(&exec1.value)
        .expect("engine string")
        .to_owned();
    heap1.drop_value(exec1.value).expect("drop engine result");
    heap1.finish().expect("engine zero leaks");

    assert_eq!(out0, out1, "reference and engine must agree");
    out1
}

#[test]
fn issue_1224_normalize_lone_surrogates_and_mixed_all_forms_reference_and_engine() {
    let src = r#"
module App.Main exposing (main)

import String

codes_of : String -> String
let codes_of s =
  let n = String.length s
  go : Int -> String -> String
  let rec go i acc =
    if i >= n then acc
    else
      let c = match String.char_code_at i s with
        | Some u -> show u
        | None -> "none"
      let next = if i == 0 then c else acc ++ "," ++ c
      go (i + 1) next
  go 0 ""

main : Unit -> String
let main () =
  let high = String.take_left 1 "😀"
  let low = String.slice 1 2 "😀"
  let mixed = "e\u{0301}" ++ high ++ "e\u{0301}"
  let compat = "ﬁ" ++ high ++ "e\u{0301}"
  let hi_all =
    codes_of (String.normalize String.NFC high)
    ++ "|" ++ codes_of (String.normalize String.NFD high)
    ++ "|" ++ codes_of (String.normalize String.NFKC high)
    ++ "|" ++ codes_of (String.normalize String.NFKD high)
  let lo_all =
    codes_of (String.normalize String.NFC low)
    ++ "|" ++ codes_of (String.normalize String.NFD low)
    ++ "|" ++ codes_of (String.normalize String.NFKC low)
    ++ "|" ++ codes_of (String.normalize String.NFKD low)
  let mix_all =
    codes_of (String.normalize String.NFC mixed)
    ++ "|" ++ codes_of (String.normalize String.NFD mixed)
    ++ "|" ++ codes_of (String.normalize String.NFKC mixed)
    ++ "|" ++ codes_of (String.normalize String.NFKD mixed)
  let compat_all =
    codes_of (String.normalize String.NFKC compat)
    ++ "|" ++ codes_of (String.normalize String.NFKD compat)
  let controls =
    codes_of (String.normalize String.NFC "😀")
    ++ "|" ++ codes_of (String.normalize String.NFC "e\u{0301}")
    ++ "|" ++ String.normalize String.NFC "plain ASCII"
  hi_all ++ ";" ++ lo_all ++ ";" ++ mix_all ++ ";" ++ compat_all ++ ";" ++ controls
"#;
    // 0xD83D = 55357, 0xDE00 = 56832, 'e' = 101, U+0301 = 769, 'é' = 233, 'f' = 102, 'i' = 105
    let want = "55357|55357|55357|55357;\
        56832|56832|56832|56832;\
        233,55357,233|101,769,55357,101,769|233,55357,233|101,769,55357,101,769;\
        102,105,55357,233|102,105,55357,101,769;\
        55357,56832|233|plain ASCII";
    assert_eq!(run_both_tiers_string(src), want);
}

#[test]
fn issue_1224_to_number_and_trim_utf16_and_js_whitespace_reference_and_engine() {
    let src = r#"
module App.Main exposing (main)

import String
import Float

show_opt_num : Option Float -> String
let show_opt_num o =
  match o with
  | None -> "None"
  | Some x -> "Some " ++ show x

main : Unit -> String
let main () =
  let high = String.take_left 1 "😀"
  let low = String.slice 1 2 "😀"
  let a = show_opt_num (String.to_number high)
  let b = show_opt_num (String.to_number low)
  let c = show_opt_num (String.to_number ("42" ++ high))
  let d = show_opt_num (String.to_number "\u{0085}42")
  let e = show_opt_num (String.to_number "42\u{0085}")
  let f = show_opt_num (String.to_number "\u{FEFF}\u{00A0} 42 ")
  let g = show_opt_num (String.to_number "\t\n\u{000B}\u{000C}\r \u{1680}\u{2000}\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}0x2a")
  let h = show_opt_num (String.to_number "   ")
  let i = show_opt_num (String.to_number "not-a-number")
  let j = show_opt_num (Float.parse high)
  let k = show_opt_num (Float.parse "\u{0085}42")
  let trimmed_nel = show (String.length (String.trim "\u{0085}a\u{0085}"))
  let trimmed_sur = match String.char_code_at 0 (String.trim (" " ++ high ++ "\u{FEFF}")) with
    | Some u -> show u
    | None -> "none"
  a ++ "|" ++ b ++ "|" ++ c ++ "|" ++ d ++ "|" ++ e ++ "|" ++ f ++ "|" ++ g
    ++ "|" ++ h ++ "|" ++ i ++ "|" ++ j ++ "|" ++ k ++ "|" ++ trimmed_nel ++ "|" ++ trimmed_sur
"#;
    assert_eq!(
        run_both_tiers_string(src),
        "None|None|None|None|None|Some 42|Some 42|None|None|None|None|3|55357"
    );
}

#[test]
fn issue_1224_direct_primitives_and_public_parsers() {
    // Public Rust parser helpers enforce exact ECMA-262 whitespace.
    assert_eq!(parse_number("\u{0085}42"), None);
    assert_eq!(parse_number("42\u{0085}"), None);
    assert_eq!(parse_float("\u{0085}42"), None);
    assert_eq!(parse_number("\u{FEFF}\u{00A0} 42 "), Some(42.0));
    assert_eq!(parse_float("\u{FEFF}\u{00A0} 42 "), Some(42.0));
    assert_eq!(parse_number("0x10"), Some(16.0));
    assert_eq!(parse_number("  "), None);
    assert!(parse_number(" NaN ").is_some_and(f64::is_nan));
    assert_eq!(parse_number("\u{0085}NaN"), None);

    // Direct VM primitive boundary checks with zero heap leaks.
    let mut heap = Heap::new();
    let mut fuel = 100_000;
    let emoji = heap.literal(&Lit::String("😀".into())).expect("emoji");
    let take_args = [Value::Int(1), emoji];
    let high = eval_primitive(
        &mut heap,
        Intrinsic::String(StringIntrinsic::TakeLeft),
        &take_args,
        &mut FuelCounter(&mut fuel),
    )
    .expect("take_left");
    for v in take_args {
        heap.drop_value(v).expect("drop take_args");
    }

    for op in [FloatIntrinsic::StringToNumber, FloatIntrinsic::Parse] {
        let opt = eval_primitive(
            &mut heap,
            Intrinsic::Float(op),
            slice::from_ref(&high),
            &mut FuelCounter(&mut fuel),
        )
        .expect("utf16 to_number/parse must not error");
        assert_eq!(heap.tag(&opt).expect("opt tag"), "Prelude.Option.None");
        heap.drop_value(opt).expect("drop opt");
    }

    // Reversed surrogate pair stays intact across NFC/NFD/NFKC/NFKD.
    let nfc_tag = heap
        .construct("String.NormalForm.NFC", vec![])
        .expect("NFC tag");
    let norm_args = [nfc_tag, high];
    let norm = eval_primitive(
        &mut heap,
        Intrinsic::String(StringIntrinsic::Normalize),
        &norm_args,
        &mut FuelCounter(&mut fuel),
    )
    .expect("normalize");
    for v in norm_args {
        heap.drop_value(v).expect("drop norm_args");
    }
    let code_args = [Value::Int(0), norm];
    let code_opt = eval_primitive(
        &mut heap,
        Intrinsic::String(StringIntrinsic::CharCodeAt),
        &code_args,
        &mut FuelCounter(&mut fuel),
    )
    .expect("char_code_at");
    assert_eq!(
        *heap.field(&code_opt, 0).expect("Some code"),
        Value::Int(0xD83D)
    );
    for v in code_args {
        heap.drop_value(v).expect("drop code_args");
    }
    heap.drop_value(code_opt).expect("drop code_opt");
    heap.finish().expect("zero leaks");
}

#[test]
fn issue_1224_int_and_bigint_parse_on_utf16_and_nel() {
    let src = r#"
module App.Main exposing (main)

import Int
import BigInt
import String

show_opt_int : Option Int -> String
let show_opt_int opt =
  match opt with
  | Some n -> "Some " ++ show n
  | None -> "None"

show_opt_big : Option BigInt -> String
let show_opt_big opt =
  match opt with
  | Some n -> "Some " ++ show n
  | None -> "None"

main : String
let main =
  let high = String.take_left 1 "😀"
  let low = String.slice 1 2 "😀"
  let a = show_opt_int (Int.parse high)
  let b = show_opt_int (Int.parse low)
  let c = show_opt_int (Int.parse ("4" ++ high))
  let d = show_opt_int (Int.parse "\u{0085}42")
  let e = show_opt_int (Int.parse "\u{FEFF}\u{00A0} 42 ")
  let f = show_opt_big (BigInt.parse high)
  let g = show_opt_big (BigInt.parse "\u{0085}42")
  let h = show_opt_big (BigInt.parse "\u{FEFF}\u{00A0} 42 ")
  let i = show_opt_big (BigInt.from_string high)
  let j = show_opt_big (BigInt.from_string ("0x" ++ high))
  let k = show_opt_big (BigInt.from_string "\u{0085}42")
  let l = show_opt_big (BigInt.from_string "\u{FEFF}\u{00A0} 0x2a ")
  a ++ "|" ++ b ++ "|" ++ c ++ "|" ++ d ++ "|" ++ e ++ "|" ++ f ++ "|"
    ++ g ++ "|" ++ h ++ "|" ++ i ++ "|" ++ j ++ "|" ++ k ++ "|" ++ l
"#;
    assert_eq!(
        run_both_tiers_string(src),
        "None|None|None|None|Some 42|None|None|Some 42n|None|None|None|Some 42n"
    );
}
