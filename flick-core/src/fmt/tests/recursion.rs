use super::fmt;

#[test]
fn keeps_forall_on_inferred_self_mutual_and_local_recursion() {
    let source = "module App.Example exposing (..)

module Child exposing (..) =
  left : forall a. a -> Int
  let left x = right [x]

  right : forall a. a -> Int
  let right x = left x

depth : forall a. a -> Int
let depth x = depth [x]

ping : forall a. a -> Int
let ping x = pong [x]

pong : forall a. a -> Int
let pong x = ping x

outer : Int -> Int
let outer n =
  go : forall a. a -> Int
  let go x = go [x]
  go n

plain : forall a. a -> a
let plain x = x
";
    let out = fmt(source);
    for name in ["depth", "ping", "pong", "go", "left", "right"] {
        assert!(out.contains(&format!("{name} : forall a.")), "{out}");
    }
    assert!(out.contains("plain : a -> a"), "{out}");
    assert_eq!(fmt(&out), out);
}
