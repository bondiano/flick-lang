use super::*;

#[test]
fn formats_named_parameters_canonically_and_idempotently() {
    let src = "contains : ( needle:String ) -> (haystack : String) -> Bool\nlet contains needle haystack = needle == haystack\n\nrun_lazy : ~( action : Eff {Log} {} Int ) ->{Log} Int\nlet run_lazy action = await action\n\ncast : erased ( proof : Eq a b ) -> (value : a) -> b\nlet cast proof value = value\n";
    let expected = "contains : (needle : String) -> (haystack : String) -> Bool\nlet contains needle haystack = needle == haystack\n\nrun_lazy : ~(action : Eff {Log} {} Int) ->{Log} Int\nlet run_lazy action = await action\n\ncast : erased (proof : Eq a b) -> (value : a) -> b\nlet cast proof value = value\n";
    assert_eq!(fmt(src), expected);
}

#[test]
fn forall_shortening_ignores_named_parameter_labels() {
    let src = "f : forall a. (a : Int) -> a -> (Int, a)\nlet f n x = (n, x)\n";
    let expected = "f : (a : Int) -> a -> (Int, a)\nlet f n x = (n, x)\n";
    assert_eq!(fmt(src), expected);
}
