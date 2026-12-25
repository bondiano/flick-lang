mod eval_order;
mod loops_and_effects;
mod synthetic_binders;
mod synthetic_exprs;

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{
    Expr, ExprKind, FileId, Item, ItemKind, Lit, Module, Program, Span, TypeRef, validate,
};

use super::{
    CanonicalBody, DecodeLimits, Sign, canonical_body, decode_canonical, encode_canonical,
};
use crate::ir::lang_items;
use crate::ir::tests::lower_text;
use crate::types;

fn base_origins(module: &str) -> BTreeMap<String, String> {
    BTreeMap::from([
        ("Prelude".to_owned(), "std".to_owned()),
        ("List".to_owned(), "std".to_owned()),
        ("Effect".to_owned(), "std".to_owned()),
        ("Scope".to_owned(), "std".to_owned()),
        ("Arena".to_owned(), "std".to_owned()),
        (
            module.to_owned(),
            format!("workspace:{}", module.to_lowercase()),
        ),
    ])
}

fn assert_cbor_round_trip(body: &CanonicalBody) {
    let decoded = decode_canonical(body.bytes(), DecodeLimits::DEFAULT)
        .expect("canonical body bytes must decode under strict D04 CBOR");
    assert_eq!(
        encode_canonical(&decoded),
        body.bytes(),
        "canonical body bytes must round-trip byte-for-byte"
    );
}

fn validate_lowered(module: &Module) {
    let mut files = BTreeSet::new();
    let mut cloned = module.clone();
    cloned.each_span_mut(&mut |span| {
        files.insert(span.file);
    });
    let program = Program {
        ir_version: flick_ir::VERSION.to_owned(),
        compiler: String::new(),
        files: Vec::new(),
        modules: vec![cloned],
        lang: lang_items(),
    };
    let builtin = |m: &str| types::builtins().iter().any(|b| b.module == m);
    let problems = validate(&program, &builtin, &files);
    assert!(
        problems.is_empty(),
        "lowered IR must validate: {problems:?}"
    );
}

fn project_values(module_name: &str, source: &str) -> BTreeMap<String, CanonicalBody> {
    let module = lower_text(module_name, source).expect("checked Flick test source");
    validate_lowered(&module);
    let origins = base_origins(module_name);
    let mut out = BTreeMap::new();
    for item in &module.items {
        if let ItemKind::Value { name, .. } = &item.kind {
            let body = canonical_body(item, &origins)
                .unwrap_or_else(|| panic!("expected canonical body for `{name}`"));
            assert_cbor_round_trip(&body);
            out.insert(name.clone(), body);
        }
    }
    out
}

fn assert_same_body(bodies: &BTreeMap<String, CanonicalBody>, a: &str, b: &str) {
    assert_eq!(
        bodies[a].bytes(),
        bodies[b].bytes(),
        "`{a}` and `{b}` should produce identical canonical bytes"
    );
    assert_eq!(
        bodies[a].hash(),
        bodies[b].hash(),
        "`{a}` and `{b}` should produce identical BodyHash"
    );
}

fn assert_distinct_body(bodies: &BTreeMap<String, CanonicalBody>, a: &str, b: &str) {
    assert_ne!(
        bodies[a].bytes(),
        bodies[b].bytes(),
        "`{a}` and `{b}` must produce distinct canonical bytes"
    );
    assert_ne!(
        bodies[a].hash(),
        bodies[b].hash(),
        "`{a}` and `{b}` must produce distinct BodyHash"
    );
}

fn span0() -> Span {
    Span::new(FileId::new(0), 0, 0)
}

fn mk_expr(kind: ExprKind) -> Expr {
    Expr::new(kind, span0())
}

fn mk_value(name: &str, type_params: Vec<String>, ty: Option<TypeRef>, body: Expr) -> Item {
    Item {
        kind: ItemKind::Value {
            name: name.to_owned(),
            type_params,
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty,
            inline: None,
            optimize: None,
            body,
        },
        span: span0(),
    }
}

fn mk_lit_int(n: i32) -> Expr {
    mk_expr(ExprKind::Lit(Lit::Int(n)))
}

#[test]
fn alpha_renaming_nested_lambdas_shadowed_lets_and_local_rec_funs() {
    let source = "\
module Alpha exposing (..)

lam_a : Int -> Int -> Int -> Int
let lam_a x = fun x -> fun y ->
  let z = x + y
  z + y

lam_b : Int -> Int -> Int -> Int
let lam_b outer = fun inner -> fun delta ->
  let sum = inner + delta
  sum + delta

let_a : Int -> Int
let let_a x =
  let x = x + 1
  let x = x * 2
  x

let_b : Int -> Int
let let_b seed =
  let step1 = seed + 1
  let step2 = step1 * 2
  step2

rec_a : Int -> Int
let rec_a n =
  fact : Int -> Int
  let rec fact k = if k <= 1 then 1 else k * fact (k - 1)
  fact n

rec_b : Int -> Int
let rec_b limit =
  go : Int -> Int
  let rec go m = if m <= 1 then 1 else m * go (m - 1)
  go limit

helper_a : Int -> Int
let helper_a x =
  let inc v = v * 2 + 1
  inc x

helper_b : Int -> Int
let helper_b input =
  let bump w = w * 2 + 1
  bump input
";
    let bodies = project_values("Alpha", source);
    assert_same_body(&bodies, "lam_a", "lam_b");
    assert_same_body(&bodies, "let_a", "let_b");
    assert_same_body(&bodies, "rec_a", "rec_b");
    assert_same_body(&bodies, "helper_a", "helper_b");
}

#[test]
fn alpha_renaming_patterns_constructors_records_tuples_and_or_patterns() {
    let source = "\
module Patterns exposing (..)

type Side =
  | Left Int
  | Right Int

con_a : Side -> Int
let con_a s =
  match s with
  | Left x -> x + 1
  | Right y -> y - 1

con_b : Side -> Int
let con_b value =
  match value with
  | Left left_val -> left_val + 1
  | Right right_val -> right_val - 1

or_single_a : Side -> Int
let or_single_a s =
  match s with
  | Left x | Right x -> x * 2

or_single_b : Side -> Int
let or_single_b input =
  match input with
  | Left n | Right n -> n * 2

or_permuted_a : (Side, Side) -> Int
let or_permuted_a pair =
  match pair with
  | (Left x, Right y) | (Right y, Left x) -> x - y
  | _ -> 0

or_permuted_b : (Side, Side) -> Int
let or_permuted_b both =
  match both with
  | (Left p, Right q) | (Right q, Left p) -> p - q
  | _ -> 0

or_swapped_semantics : (Side, Side) -> Int
let or_swapped_semantics pair =
  match pair with
  | (Left x, Right y) | (Right x, Left y) -> x - y
  | _ -> 0

record_shorthand : { a : Int; b : Int } -> Int
let record_shorthand { a; b } = a - b

record_renamed : { a : Int; b : Int } -> Int
let record_renamed { a = first; b = second } = first - second

tuple_a : (Int, (Int, Int)) -> Int
let tuple_a (x, (y, z)) = x + y - z

tuple_b : (Int, (Int, Int)) -> Int
let tuple_b (p, (q, r)) = p + q - r
";
    let bodies = project_values("Patterns", source);
    assert_same_body(&bodies, "con_a", "con_b");
    assert_same_body(&bodies, "or_single_a", "or_single_b");
    assert_same_body(&bodies, "or_permuted_a", "or_permuted_b");
    assert_distinct_body(&bodies, "or_permuted_a", "or_swapped_semantics");
    assert_same_body(&bodies, "record_shorthand", "record_renamed");
    assert_same_body(&bodies, "tuple_a", "tuple_b");
}

#[test]
fn alpha_renaming_open_records_forall_exists_and_bigint_literals() {
    let source = "\
module PolyAndBigInt exposing (..)

type module Counter =
  zero : Int

type alias PackedA = exists K : Counter. Unit
type alias PackedB = exists M : Counter. Unit

open_a : { x : Int | r } -> Int
let open_a row = row.x

open_b : { x : Int | rest } -> Int
let open_b record = record.x

forall_a : (forall a. a -> a) -> (Int, String)
let forall_a f = (f 1, f \"ok\")

forall_b : (forall t. t -> t) -> (Int, String)
let forall_b poly = (poly 1, poly \"ok\")

exists_a : PackedA -> PackedA
let exists_a p = p

exists_b : PackedB -> PackedB
let exists_b wrapped = wrapped

big_dec : BigInt
let big_dec = 255n

big_hex : BigInt
let big_hex = 0xffn

big_zero : BigInt
let big_zero = 0n

big_hex_zero : BigInt
let big_hex_zero = 0x0n

big_pos_large : BigInt
let big_pos_large = 340282366920938463463374607431768211456n

big_neg_large : BigInt
let big_neg_large = -340282366920938463463374607431768211456n
";
    let bodies = project_values("PolyAndBigInt", source);
    assert_same_body(&bodies, "open_a", "open_b");
    assert_same_body(&bodies, "forall_a", "forall_b");
    assert_same_body(&bodies, "exists_a", "exists_b");
    assert_same_body(&bodies, "big_dec", "big_hex");
    assert_same_body(&bodies, "big_zero", "big_hex_zero");
    assert_distinct_body(&bodies, "big_pos_large", "big_neg_large");

    let origins = base_origins("PolyAndBigInt");
    let lit_zero = canonical_body(
        &mk_value(
            "z0",
            Vec::new(),
            None,
            mk_expr(ExprKind::Lit(Lit::BigInt("0".to_owned()))),
        ),
        &origins,
    )
    .expect("0n");
    let lit_neg_zero = canonical_body(
        &mk_value(
            "z1",
            Vec::new(),
            None,
            mk_expr(ExprKind::Lit(Lit::BigInt("-0".to_owned()))),
        ),
        &origins,
    )
    .expect("-0n");
    assert_cbor_round_trip(&lit_zero);
    assert_eq!(lit_zero.bytes(), lit_neg_zero.bytes());

    let decoded = decode_canonical(bodies["big_pos_large"].bytes(), DecodeLimits::DEFAULT)
        .expect("valid CBOR");
    let frame = decoded.as_array().expect("frame");
    let payload = frame[2].as_array().expect("body payload");
    let expr = payload[2].as_array().expect("expr");
    let lit_node = expr[1].as_array().expect("Lit node");
    let bigint = lit_node[1].decode_bigint().expect("canonical BigInt node");
    assert_eq!(bigint.sign(), Sign::NonNegative);
    let mut expected_mag = vec![0_u8; 17];
    expected_mag[0] = 1;
    assert_eq!(bigint.magnitude_be(), expected_mag.as_slice());

    let neg_lit = canonical_body(
        &mk_value(
            "neg_big",
            Vec::new(),
            None,
            mk_expr(ExprKind::Lit(Lit::BigInt(
                "-340282366920938463463374607431768211456".to_owned(),
            ))),
        ),
        &origins,
    )
    .expect("negative BigInt literal");
    assert_cbor_round_trip(&neg_lit);
    let neg_decoded = decode_canonical(neg_lit.bytes(), DecodeLimits::DEFAULT).expect("valid CBOR");
    let neg_bigint = neg_decoded.as_array().expect("frame")[2]
        .as_array()
        .expect("body payload")[2]
        .as_array()
        .expect("expr")[1]
        .as_array()
        .expect("Lit node")[1]
        .decode_bigint()
        .expect("canonical negative BigInt node");
    assert_eq!(neg_bigint.sign(), Sign::Negative);
    assert_eq!(neg_bigint.magnitude_be(), expected_mag.as_slice());
}
