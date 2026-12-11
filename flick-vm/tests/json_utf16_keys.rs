//! Regression tests for issue #1217: preserving distinct lone-surrogate UTF-16
//! keys through `Json.parse`, VM object representation, `Record`/`Schema`
//! operations, structural equality, `Json.stringify`, and `Formatter.format_json`
//! across both Reference and the Engine.

use std::io;
use std::path::{Path, PathBuf};
use std::slice;

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Intrinsic, JsonIntrinsic, Name, Program, RecordIntrinsic};
use flick_core::ir::{BinOp, Lit};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine;
use flick_vm::reference::{self, Heap, Value};
use flick_vm::stdlib::{FuelCounter, eval_binary, eval_primitive};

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

fn parse_ok(heap: &mut Heap, text: &str, fuel: &mut u64) -> Value {
    let input = heap.literal(&Lit::String(text.into())).expect("lit");
    let res = eval_primitive(
        heap,
        Intrinsic::Json(JsonIntrinsic::Parse),
        slice::from_ref(&input),
        &mut FuelCounter(fuel),
    )
    .expect("json parse");
    heap.drop_value(input).expect("drop input");
    assert_eq!(
        heap.tag(&res).expect("result tag"),
        "Prelude.Result.Ok",
        "expected Ok for {text}"
    );
    let payload = heap.project(&res, 0).expect("Ok payload");
    heap.drop_value(res).expect("drop result");
    payload
}

fn format_json_val(heap: &mut Heap, indent: i32, val: &Value, fuel: &mut u64) -> String {
    let dup = heap.dup(val).expect("dup");
    let args = [Value::Int(indent), dup];
    let out = eval_primitive(
        heap,
        Intrinsic::Json(JsonIntrinsic::FormatJson),
        &args,
        &mut FuelCounter(fuel),
    )
    .expect("format_json");
    for arg in args {
        heap.drop_value(arg).expect("drop arg");
    }
    let s = heap.string(&out).expect("json string").to_owned();
    heap.drop_value(out).expect("drop out");
    s
}

fn stringify_val(heap: &mut Heap, val: &Value, fuel: &mut u64) -> String {
    let out = eval_primitive(
        heap,
        Intrinsic::Json(JsonIntrinsic::Stringify),
        slice::from_ref(val),
        &mut FuelCounter(fuel),
    )
    .expect("stringify");
    let s = heap.string(&out).expect("json string").to_owned();
    heap.drop_value(out).expect("drop out");
    s
}

#[test]
fn issue_1217_distinct_lone_surrogate_keys_reference_and_engine() {
    let src = r#"
module App.Main exposing (main)

import Formatter
import Json

main : Unit -> String
let main () =
  match Json.parse "{\"\\ud800\":1,\"\\ud801\":2}" with
  | Ok j -> Formatter.format_json 0 j
  | Err _ -> "parse failed"
"#;
    assert_eq!(run_both_tiers_string(src), r#"{"\ud800":1,"\ud801":2}"#);
}

#[test]
fn issue_1217_indented_duplicate_surrogate_pair_and_fffd_reference_and_engine() {
    let src = r#"
module App.Main exposing (main)

import Formatter
import Json
import String

format_case : Int -> String -> String
let format_case indent raw =
  match Json.parse raw with
  | Ok j -> Formatter.format_json indent j
  | Err _ -> "ERR"

main : Unit -> String
let main () =
  let a = format_case 2 "{\"\\ud800\":1,\"\\ud801\":2}"
  let b = format_case 0 "{\"\\ud800\":1,\"\\ud800\":2}"
  let c = format_case 0 "{\"\\ud800\":1,\"a\":2,\"\\ud800\":3}"
  let d = format_case 0 "{\"\\ud83d\\ude00\":1,\"\\ufffd\":2,\"\\ud800\":3}"
  let e = format_case 0 "{\"\\ud800\":1,\"2\":2,\"0\":3,\"\\ud801\":4}"
  let hi = String.slice 0 1 "😀"
  let lo = String.slice 1 2 "😀"
  let f = format_case 0 ("{\"" ++ hi ++ "\":1,\"" ++ lo ++ "\":2}")
  a ++ "|" ++ b ++ "|" ++ c ++ "|" ++ d ++ "|" ++ e ++ "|" ++ f
"#;
    let want = "{\n  \"\\ud800\": 1,\n  \"\\ud801\": 2\n}\
        |{\"\\ud800\":2}\
        |{\"\\ud800\":3,\"a\":2}\
        |{\"😀\":1,\"\u{FFFD}\":2,\"\\ud800\":3}\
        |{\"0\":3,\"2\":2,\"\\ud800\":1,\"\\ud801\":4}\
        |{\"\\ud83d\":1,\"\\ude00\":2}";
    assert_eq!(run_both_tiers_string(src), want);
}

#[test]
fn issue_1217_schema_record_and_record_ops_preserve_lone_surrogate_keys() {
    let src = r#"
module App.Main exposing (main)

import Codec
import Formatter
import Json
import Record
import Schema
import String
import List

main : Unit -> String
let main () =
  let hi = String.slice 0 1 "😀"
  let lo = String.slice 1 2 "😀"
  let raw = "{\"\\ud83d\":10,\"\\ude00\":20,\"plain\":30}"
  match Json.parse raw with
  | Err _ -> "parse err"
  | Ok j ->
    match Codec.decode_result (Codec.entries (Codec.json Schema.int)) j with
    | Err _ -> "decode err"
    | Ok pairs ->
      let dict = Record.from_entries pairs
      let sz = show (Record.size dict)
      let has_hi = show (Record.has hi dict)
      let get_hi = show (Record.get_key hi dict)
      let get_lo = show (Record.get_key lo dict)
      let get_plain = show (Record.get_key "plain" dict)
      let keys_n = show (List.length (Record.keys dict))
      let entries_n = show (List.length (Record.to_entries dict))
      let pruned = Record.remove_key hi (Record.remove_key lo dict)
      let pruned_json = Formatter.format_json 0 (Codec.value_to_unknown pruned)
      sz ++ "|" ++ has_hi ++ "|" ++ get_hi ++ "|" ++ get_lo ++ "|" ++ get_plain
        ++ "|" ++ keys_n ++ "|" ++ entries_n ++ "|" ++ pruned_json
"#;
    assert_eq!(
        run_both_tiers_string(src),
        "3|true|Some 10|Some 20|Some 30|3|3|{\"plain\":30}"
    );
}

#[test]
fn issue_1217_primitives_stringify_format_and_equality() {
    let mut heap = Heap::new();
    let mut fuel = 100_000;

    let a = parse_ok(&mut heap, r#"{"\ud800":1,"\ud801":2}"#, &mut fuel);
    let b = parse_ok(&mut heap, r#"{"\ud801":2,"\ud800":1}"#, &mut fuel);
    let c = parse_ok(&mut heap, r#"{"\ud800":1,"\ud802":2}"#, &mut fuel);
    let d = parse_ok(&mut heap, r#"{"\ud800":1,"\ud800":2}"#, &mut fuel);
    let plain = parse_ok(&mut heap, r#"{"\ud83d\ude00":1,"k":2}"#, &mut fuel);

    assert_eq!(
        format_json_val(&mut heap, 0, &a, &mut fuel),
        r#"{"\ud800":1,"\ud801":2}"#
    );
    assert_eq!(
        stringify_val(&mut heap, &a, &mut fuel),
        r#"{"\ud800":1,"\ud801":2}"#
    );
    assert_eq!(stringify_val(&mut heap, &d, &mut fuel), r#"{"\ud800":2}"#);
    assert_eq!(
        stringify_val(&mut heap, &plain, &mut fuel),
        "{\"😀\":1,\"k\":2}"
    );

    // Order-independent equality for UTF-16 keyed objects, matching Data::Record.
    assert_eq!(
        eval_binary(&mut heap, BinOp::Eq, &a, &b, &mut FuelCounter(&mut fuel)),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        eval_binary(&mut heap, BinOp::Eq, &a, &c, &mut FuelCounter(&mut fuel)),
        Ok(Value::Bool(false))
    );
    assert_eq!(
        eval_binary(
            &mut heap,
            BinOp::Eq,
            &a,
            &plain,
            &mut FuelCounter(&mut fuel)
        ),
        Ok(Value::Bool(false))
    );

    // Record.size reports 2 distinct keys for `a` and 1 for duplicate `d`.
    let sz_a = eval_primitive(
        &mut heap,
        Intrinsic::Record(RecordIntrinsic::Size),
        slice::from_ref(&a),
        &mut FuelCounter(&mut fuel),
    )
    .expect("Record.size a");
    let sz_d = eval_primitive(
        &mut heap,
        Intrinsic::Record(RecordIntrinsic::Size),
        slice::from_ref(&d),
        &mut FuelCounter(&mut fuel),
    )
    .expect("Record.size d");
    assert_eq!(sz_a, Value::Int(2));
    assert_eq!(sz_d, Value::Int(1));

    // Nested objects, reversed surrogate pair, and mixed lone + valid pair.
    let nested = parse_ok(
        &mut heap,
        r#"{"\ud800":{"\udc00\ud800":[1,"\ud802"],"\ud800\ud83d\ude00":2}}"#,
        &mut fuel,
    );
    assert_eq!(
        format_json_val(&mut heap, 0, &nested, &mut fuel),
        "{\"\\ud800\":{\"\\udc00\\ud800\":[1,\"\\ud802\"],\"\\ud800😀\":2}}"
    );

    // Malformed JSON after parsing a lone-surrogate key leaves zero heap leaks.
    let bad_input = heap
        .literal(&Lit::String(r#"{"\ud800":[1,2],"\ud801":bad}"#.into()))
        .expect("bad lit");
    let bad_res = eval_primitive(
        &mut heap,
        Intrinsic::Json(JsonIntrinsic::Parse),
        slice::from_ref(&bad_input),
        &mut FuelCounter(&mut fuel),
    )
    .expect("bad parse returns Err Result");
    assert_eq!(heap.tag(&bad_res).expect("err tag"), "Prelude.Result.Err");

    for v in [a, b, c, d, plain, nested, bad_input, bad_res] {
        heap.drop_value(v).expect("drop");
    }
    heap.finish().expect("zero leaks");
}
