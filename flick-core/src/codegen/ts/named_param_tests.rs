use super::Projection;
use super::tests::checked;
use crate::iface::Namespace;

#[test]
fn dts_projection_uses_sanitized_named_parameters() {
    let (iface, lookup) = checked(
        "\
module App.Shapes exposing (..)

contains : (needle : String) -> (haystack : String) -> Bool
let contains a b = a == b

reserved : (default : Int) -> (delete : String) -> (unit : Unit) -> Int
let reserved n _ () = n

poly : (mapper : (item : a) -> b) -> (value : a) -> b
let poly f x = f x
",
    );
    let package = |_: &str| None;
    let proj = Projection::new("App.Shapes", &lookup, &package);

    let ts = |name: &str| {
        let scheme = iface
            .find(Namespace::Value, name)
            .and_then(|e| e.scheme.as_ref())
            .expect(name);
        proj.value(scheme).expect(name)
    };
    assert_eq!(
        ts("contains"),
        "(needle: string) => (haystack: string) => boolean"
    );
    assert_eq!(
        ts("reserved"),
        "(default$: number) => (delete$: string) => (unit?: undefined) => number"
    );
    assert_eq!(
        ts("poly"),
        "<A, B>(mapper: (item: A) => B) => (value: A) => B"
    );
}

#[test]
fn promise_facade_sanitizes_and_deduplicates_named_parameters() {
    let (iface, lookup) = checked(
        "\
module App.Shapes exposing (..)

run : (options : Int) -> (options : String) -> (default : Bool) ->{IO} Unit
let run _ _ _ = ()
",
    );
    let package = |_: &str| None;
    let proj = Projection::new("App.Shapes", &lookup, &package);
    let scheme = iface
        .find(Namespace::Value, "run")
        .and_then(|e| e.scheme.as_ref())
        .expect("run");
    let (arity, ty) = proj.facade(scheme, 3).expect("facade");
    assert_eq!(arity, 3);
    assert!(
        ty.starts_with(
            "(options1: number, options2: string, default$: boolean, options?: { readonly signal?: AbortSignal }) => Promise<"
        ),
        "unexpected facade signature: {ty}"
    );
}
