use crate::fmt::format;
use crate::source::FileId;

#[test]
fn formats_export_attributes_before_signature_and_let_idempotently() {
    let messy = "\
module Demo exposing (add, sub)

@export   \"addNumbers\"
add : Int -> Int -> Int
let add a b = a + b

sub : Int -> Int -> Int
@export  \"subNumbers\"
let sub a b = a - b
";
    let expected = "\
module Demo exposing (add, sub)

@export \"addNumbers\"
add : Int -> Int -> Int
let add a b = a + b

sub : Int -> Int -> Int
@export \"subNumbers\"
let sub a b = a - b
";
    let once = format(messy, FileId::new(0)).expect("format once");
    assert_eq!(once, expected);
    let twice = format(&once, FileId::new(0)).expect("format twice");
    assert_eq!(twice, once);
}

#[test]
fn formats_optimize_modes_idempotently() {
    let src = "@optimize ( speed )\nf : Int -> Int\n@inline never\nlet f x = x\n\n@optimize  size\nlet g x = f x\n";
    let once = format(src, FileId::new(0)).expect("format");
    assert_eq!(
        once,
        "@optimize(speed)\nf : Int -> Int\n@inline never\nlet f x = x\n\n@optimize size\nlet g x = f x\n"
    );
    assert_eq!(format(&once, FileId::new(0)).expect("format again"), once);
}

#[test]
fn formats_record_field_and_namespaced_attributes_idempotently() {
    let messy = "\
module Demo exposing (User(..), Profile)

@meta.prefix   \"usr\"
type alias Profile = { @rename \"user_id\" userName : String; @skip @default -1 retries : Int }

@meta.prefix   \"usr\"
type User = User { @rename \"user_id\" userName : String; @skip @default -1 retries : Int }
";
    let expected = "\
module Demo exposing (User(..), Profile)

@meta.prefix \"usr\"
type alias Profile = {
  @rename \"user_id\"
  userName : String
  @skip
  @default -1
  retries : Int
}

@meta.prefix \"usr\"
type User =
  | User {
    @rename \"user_id\"
    userName : String
    @skip
    @default -1
    retries : Int
  }
";
    let once = format(messy, FileId::new(0)).expect("format once");
    assert_eq!(once, expected);
    let twice = format(&once, FileId::new(0)).expect("format twice");
    assert_eq!(twice, once);

    // Comments above and between stacked attributes stay attached cleanly.
    let commented = "\
module Demo exposing (Item)

type alias Item = {
  /// Field doc
  @rename \"item_id\" // wire name
  // fallback
  @default 0
  id : Int
}
";
    let fmt_commented = format(commented, FileId::new(0)).expect("format commented");
    assert_eq!(fmt_commented, commented);
}

#[test]
fn formats_grouped_imports_idempotently() {
    let single = "\
module Demo exposing (x)

import Conduit.Server.{ Accounts,   Articles as Art exposing (Article) }

x : Int
let x = 1
";
    let expected_single = "\
module Demo exposing (x)

import Conduit.Server.{Accounts, Articles as Art exposing (Article)}

x : Int
let x = 1
";
    let once = format(single, FileId::new(0)).expect("format single");
    assert_eq!(once, expected_single);
    assert_eq!(format(&once, FileId::new(0)).expect("twice"), once);

    let trailing = "\
module Demo exposing (x)

import Conduit.Server.{Accounts, Articles,}

x : Int
let x = 1
";
    let expected_multi = "\
module Demo exposing (x)

import Conduit.Server.{
  Accounts,
  Articles,
}

x : Int
let x = 1
";
    let once = format(trailing, FileId::new(0)).expect("format multi");
    assert_eq!(once, expected_multi);
    assert_eq!(format(&once, FileId::new(0)).expect("twice"), once);
}

#[test]
fn formats_capability_claims_with_one_space_after_each_comma() {
    let messy = "\
module Demo exposing (Table)

@reviewed   \"pkg@1.2.0 sha256:9f86d081884c7d659a2feaa0c55ad015a3bf4f1b2b0b822cd15d6c15b0f00a08\"
@capability Send when Send k,Send v
@capability   Share when Share k ,  Share v
type Table k v
";
    let expected = "\
module Demo exposing (Table)

@reviewed \"pkg@1.2.0 sha256:9f86d081884c7d659a2feaa0c55ad015a3bf4f1b2b0b822cd15d6c15b0f00a08\"
@capability Send when Send k, Send v
@capability Share when Share k, Share v
type Table k v
";
    let once = format(messy, FileId::new(0)).expect("format once");
    assert_eq!(once, expected);
    let twice = format(&once, FileId::new(0)).expect("format twice");
    assert_eq!(twice, once);
}
