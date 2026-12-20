use super::check_all;
use crate::diagnostics::codes;

#[test]
fn default_instances_cover_builtins_tuples_records_and_deriving() {
    let src = r#"module Probe exposing (..)

type alias Config = {
  host : String
  port : Int
  tls : Bool
  tag? : String
}

type Marker = Marker
  deriving Default

type Box a = Box a
  deriving Default

type Pair = Pair Int String
  deriving Default

opaque type alias UserId = Int
  deriving Default

opaque type alias Wrapped = Config
  deriving Default

type error MyErr = MyErr String
  deriving Default

all_primitives : (Unit, Bool, Int, Float, BigInt, Int8, Int16, Int64, UInt8, UInt16, UInt32, UInt64, Float32, String, List Int, Option String)
let all_primitives = default

pair_tuple : (Int, String)
let pair_tuple = default

nested_tuple : (Bool, (Option Int, List String))
let nested_tuple = default

default_config : Config
let default_config = default

custom_config : Config
let custom_config = { ...default; host = "localhost"; port = 8080 }

qualified_config : Config
let qualified_config = { ...Prelude.default; host = "example.com" }

type alias WithCallback = { host : String; port : Int; on_ready : Int -> Int }

with_callback : WithCallback
let with_callback = { ...default; on_ready = (+ 1) }

type alias Nested = { user : { name : String; age : Int }; active : Bool }

nested_default_update : Nested
let nested_default_update = { ...default; user.name = "Ada" }

d_marker : Marker
let d_marker = default

d_box : Box Int
let d_box = default

d_pair : Pair
let d_pair = default

d_uid : UserId
let d_uid = default

d_wrapped : Wrapped
let d_wrapped = default

d_err : MyErr
let d_err = default
"#;
    let (diags, _) = check_all(&[("Probe", src)]);
    assert!(diags.is_empty(), "{diags:?}");
}

#[test]
fn deriving_default_and_structural_default_reject_invalid_forms() {
    // Multi-constructor ADT rejected with FLICK-C013.
    let multi = r"module Probe exposing (..)
type Color = Red | Blue
  deriving Default
";
    let (diags, _) = check_all(&[("Probe", multi)]);
    assert!(
        diags
            .iter()
            .any(|d| d.code == codes::C013 && d.message.contains("2 constructors")),
        "{diags:?}"
    );

    // Field without Default rejected with FLICK-C013.
    let missing_field = r"module Probe exposing (..)
type FnBox = FnBox (Int -> Int)
  deriving Default
";
    let (diags, _) = check_all(&[("Probe", missing_field)]);
    assert!(diags.iter().any(|d| d.code == codes::C013), "{diags:?}");

    // Manual instance Default on tuple or record rejected with FLICK-C012.
    for manual in [
        "module Probe exposing (..)\ninstance Default (Int, Int) =\n  let default = (1, 2)\n",
        "module Probe exposing (..)\ninstance Default { x : Int } =\n  let default = { x = 1 }\n",
    ] {
        let (diags, _) = check_all(&[("Probe", manual)]);
        assert!(
            diags.iter().any(|d| d.code == codes::C012),
            "{manual}: {diags:?}"
        );
    }

    // Mutable record has no structural Default (FLICK-C001).
    let mutable = r"module Probe exposing (..)
type alias Counter = { mut n : Int }
bad : Counter
let bad = default
";
    let (diags, _) = check_all(&[("Probe", mutable)]);
    assert!(
        diags
            .iter()
            .any(|d| d.code == codes::C001 && d.message.contains("mutable")),
        "{diags:?}"
    );
}

#[test]
fn optional_record_fields_and_derived_default_work_across_modules() {
    let provider = r"module A exposing (Filter, Settings(..), apply_filter)

type alias Filter = {
  slug? : String
  limit : Int
}

type Settings = Settings { retries : Int; tag? : String }
  deriving Default

apply_filter : Filter -> Int
let apply_filter f = f.limit
";
    let consumer = r"module B exposing (..)

import A exposing (Filter, Settings(..), apply_filter)

direct : Filter
let direct = { limit = 10 }

passed : Int
let passed = apply_filter { limit = 25 }

settings : Settings
let settings = default
";
    let (diags, _) = check_all(&[("A", provider), ("B", consumer)]);
    assert!(diags.is_empty(), "{diags:?}");
}
