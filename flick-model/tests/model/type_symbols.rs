//! The type-level functions of `Symbol` in the model: each closed call
//! reduces to what flick-core computes for it, by the case table both read
//! and by UTF-16 positions, and a position inside a surrogate pair gives
//! no value, so the call waits.

use std::rc::Rc;

use flick_model::run;
use flick_model::syntax::Path;
use flick_model::type_let::{Fun, reduce};
use flick_model::types::Type;

const SOURCE: &str = r#"module App.Text exposing (Text(..), Nats(..), Parts(..), Position(..), upper, lower, capital, code, sliced, parts, units, trimmed, length, padded, found)

type Text (s : Symbol) = Text

type Nats (n : Nat) = Nats

type Parts (ps : List Symbol) = Parts

type Position (p : Option Nat) = Position

upper : Text (Symbol.Upper "straße") -> Unit
let upper _ = ()

lower : Text (Symbol.Lower "ΟΔΟΣ") -> Unit
let lower _ = ()

capital : Text (Symbol.Capitalize "ёлка") -> Unit
let capital _ = ()

code : Nats (Symbol.CodePoint '🙂') -> Unit
let code _ = ()

sliced : Text (Symbol.Slice 1 3 "a🙂b") -> Unit
let sliced _ = ()

parts : Parts (Symbol.Split "," "a,,b") -> Unit
let parts _ = ()

units : Parts (Symbol.Split "" "ab") -> Unit
let units _ = ()

trimmed : Text (Symbol.Trim "\u{3000} x ") -> Unit
let trimmed _ = ()

length : Nats (Symbol.Length "a🙂") -> Unit
let length _ = ()

padded : Text (Symbol.PadStart 5 "ab" "x") -> Unit
let padded _ = ()

found : Position (Symbol.IndexOf "b" "🙂b") -> Unit
let found _ = ()
"#;

fn call(module: &str, fun: &str, args: Vec<Type>) -> Type {
    Type::Stuck(Fun::Named(Path::new(module, fun)), Rc::from(args))
}

fn symbol(s: &str) -> Type {
    Type::con("$index", &format!("{s:?}"))
}

fn number(n: i128) -> Type {
    Type::con("$index", &n.to_string())
}

#[test]
fn the_model_computes_symbols_as_flick_core_does() {
    let module = "App.Text";
    let modules = run::compile_source(SOURCE).expect("flick-core accepts the source");
    let decls = run::decls(&modules);
    let computed = |name: &str| match &decls.values[&Path::new(module, name)].body {
        Type::Fun(p, _, _) => match &**p {
            Type::App(_, index) => (**index).clone(),
            other => panic!("`{name}` takes no index: {other}"),
        },
        other => panic!("`{name}` is no function: {other}"),
    };
    let char = |c: char| Type::con("$index", &format!("{c:?}"));
    let cases = [
        ("upper", "Upper", vec![symbol("straße")]),
        ("lower", "Lower", vec![symbol("ΟΔΟΣ")]),
        ("capital", "Capitalize", vec![symbol("ёлка")]),
        ("code", "CodePoint", vec![char('🙂')]),
        (
            "sliced",
            "Slice",
            vec![number(1), number(3), symbol("a🙂b")],
        ),
        ("parts", "Split", vec![symbol(","), symbol("a,,b")]),
        ("units", "Split", vec![symbol(""), symbol("ab")]),
        ("trimmed", "Trim", vec![symbol("\u{3000} x ")]),
        ("length", "Length", vec![symbol("a🙂")]),
        (
            "padded",
            "PadStart",
            vec![number(5), symbol("ab"), symbol("x")],
        ),
        ("found", "IndexOf", vec![symbol("b"), symbol("🙂b")]),
    ];
    for (name, fun, args) in cases {
        let reduced = reduce(&decls, &call("Symbol", fun, args));
        assert_eq!(reduced, computed(name), "`Symbol.{fun}` in the model");
    }
    assert_eq!(computed("upper"), symbol("STRASSE"));
    assert_eq!(computed("lower"), symbol("οδος"));
    assert_eq!(computed("sliced"), symbol("🙂"));
    // a cut inside a surrogate pair gives no value, and the call waits
    for (fun, args) in [
        ("Slice", vec![number(0), number(1), symbol("🙂")]),
        ("Split", vec![symbol(""), symbol("a🙂")]),
    ] {
        let waits = call("Symbol", fun, args);
        assert_eq!(reduce(&decls, &waits), waits, "`Symbol.{fun}` waits");
    }
}
