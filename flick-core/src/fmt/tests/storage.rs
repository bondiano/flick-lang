//! Local regions and record slot modes.

use super::fmt;

#[test]
fn formats_plain_mutable_and_atomic_record_slots_in_source_order() {
    assert_eq!(
        fmt("type alias T={mut   value:Int;atomic   hits:Int;atomic:Bool}\n"),
        "type alias T = { mut value : Int; atomic hits : Int; atomic : Bool }\n",
    );
}

#[test]
fn formats_local_state_blocks_and_preserves_each_arrow() {
    let source = "increment:Local heap Counter->{mut   heap}Unit\n\
                  build:Unit->Int\n\
                  run:Unit->{IO}Unit\n\
                  let build ()=mut outer {let n=1;mut inner {n}}\n";
    assert_eq!(
        fmt(source),
        "increment : Local heap Counter ->{mut heap} Unit\n\
         build : Unit -> Int\n\
         run : Unit ->{IO} Unit\n\
         let build () = mut outer {\n  let n = 1\n  mut inner { n }\n}\n"
    );
}

#[test]
fn formats_local_state_beside_other_services_and_errors() {
    let source = "f:A->{mut   s;Full}B\n\
                  g:A->{Console,mut s|r;Full}B\n\
                  h:Eff {mut s,Async} {Full} B\n";
    assert_eq!(
        fmt(source),
        "f : A ->{mut s; Full} B\n\
         g : A ->{Console, mut s | r; Full} B\n\
         h : Eff {mut s, Async} {Full} B\n"
    );
}
