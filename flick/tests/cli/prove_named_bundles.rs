//! `proof name where lawful C T from d` certifies the dictionary the value
//! `d` holds: each law is read at the fields its definition builds, through
//! another module, a builder and an alias. The certificate follows an edit
//! of that definition, so a changed method or superclass is checked again.

use std::fs;
use std::path::Path;

use crate::common;

use common::{flick_in, project};

const LIB: &str = concat!(
    "schema-version = 1\n\n[project]\nkind = \"lib\"\n\n",
    crate::official_packages!()
);

const KEYS: &str = "module App.Keys exposing (..)

class KeyEq a =
  key_eq : a -> a -> Bool
  law reflexive (x : a) where holds (key_eq x x)

class KeyEq a => KeyHash a =
  key_hash : a -> Bool
  law respects (x : a) (y : a) (same : holds (key_eq x y))
  where equal (key_hash x) (key_hash y)

all_equal : Bool -> Bool -> Bool
let all_equal _ _ = true

constant_hash : Bool -> Bool
let constant_hash _ = false

equality : KeyEq.Dict Bool
let equality = KeyEq.dictionary { key_eq = all_equal }

never : KeyEq.Dict Bool
let never = KeyEq.dictionary { key_eq = fun _ _ -> false }

mk : KeyEq.Dict Bool -> (Bool -> Bool) -> KeyHash.Dict Bool
let mk e h = KeyHash.dictionary { KeyEq = e; key_hash = h }

good : KeyHash.Dict Bool
let good = mk equality constant_hash

hashing : KeyHash.Dict Bool
let hashing = good
";

const LAWS: &str = "module App.KeyLaws exposing (..)

import App.Keys exposing (..)

proof all_reflexive (x : Bool)
where holds (all_equal x x) = refl

proof constant_respects
  (x : Bool) (y : Bool) (same : holds (all_equal x y))
where equal (constant_hash x) (constant_hash y) = refl

proof good_laws where lawful KeyHash Bool from good = {
  KeyEq = { reflexive = all_reflexive }
  respects = constant_respects
}

proof hashing_laws where lawful KeyHash Bool from App.Keys.hashing = {
  KeyEq = { reflexive = all_reflexive }
  respects = constant_respects
}
";

/// `flick prove` in `dir`: its exit code and what it says.
fn prove(dir: &Path) -> (Option<i32>, String) {
    let proved = flick_in(dir, &["prove"]);
    (
        proved.status.code(),
        String::from_utf8_lossy(&proved.stderr).into_owned(),
    )
}

#[test]
fn a_named_dictionary_of_another_module_is_certified_and_rechecked() {
    let dir = project(
        "named_bundle",
        &[
            ("flick.toml", LIB),
            ("src/App/Keys.fl", KEYS),
            ("proofs/App/KeyLaws.fl", LAWS),
        ],
    );
    let (code, stderr) = prove(&dir);
    assert_eq!(code, Some(0), "{stderr}");
    assert!(!stderr.contains("FLICK-"), "{stderr}");

    // the same builder and class head with another hash: the certificate
    // of the constant hash proves nothing of `identity`
    let keys = dir.join("src/App/Keys.fl");
    let by_identity = KEYS.replace(
        "let good = mk equality constant_hash",
        "let good = mk equality identity",
    );
    assert_ne!(by_identity, KEYS);
    fs::write(&keys, by_identity).expect("change the method");
    let (code, stderr) = prove(&dir);
    assert_eq!(code, Some(1), "{stderr}");
    // both the value and its alias are read again
    assert_eq!(stderr.matches("FLICK-T081").count(), 2, "{stderr}");
    assert!(
        stderr.contains("does not close the goal `Std.Base.identity x = Std.Base.identity y`"),
        "{stderr}"
    );

    // the superclass that never holds fails reflexivity, though the hash is
    // the constant one
    let never = KEYS.replace(
        "let good = mk equality constant_hash",
        "let good = mk never constant_hash",
    );
    fs::write(&keys, never).expect("change the superclass");
    let (code, stderr) = prove(&dir);
    assert_eq!(code, Some(1), "{stderr}");
    assert!(
        stderr.contains("does not close the goal `false = true`"),
        "{stderr}"
    );

    fs::write(&keys, KEYS).expect("restore the dictionary");
    let (code, stderr) = prove(&dir);
    assert_eq!(code, Some(0), "{stderr}");
}

const VIA_DOMAIN: &str = "module App.Counts exposing (..)

import Monoids exposing (Last(..))

unboxed type FlagOr = FlagOr Bool

instance Semigroup FlagOr =
  let combine a b =
    match a with
    | FlagOr true -> FlagOr true
    | FlagOr false -> b

instance Monoid FlagOr =
  let empty = FlagOr false

unboxed type RequestCount = RequestCount Bool
  deriving Semigroup, Monoid via FlagOr

unboxed type LatestStatus = LatestStatus (Option String)
  deriving Semigroup, Monoid via (Last String)

request_semigroup : Semigroup.Dict RequestCount
let request_semigroup = Semigroup.dictionary { combine = combine }

request_monoid : Monoid.Dict RequestCount
let request_monoid = Monoid.dictionary { Semigroup = request_semigroup; empty = empty }
";

const VIA_LAWS: &str = "module App.CountLaws exposing (..)

import App.Counts exposing (..)

proof count_assoc (x : RequestCount) (y : RequestCount) (z : RequestCount)
where equal (combine (combine x y) z) (combine x (combine y z)) =
  match x with
  | RequestCount xb ->
    match xb with
    | true -> refl
    | false ->
      match y with
      | RequestCount yb ->
        match yb with
        | true -> refl
        | false ->
          match z with
          | RequestCount _ -> refl

proof count_left (x : RequestCount)
where equal (combine empty x) x =
  match x with
  | RequestCount xb ->
    match xb with
    | true -> refl
    | false -> refl

proof count_right (x : RequestCount)
where equal (combine x empty) x =
  match x with
  | RequestCount xb ->
    match xb with
    | true -> refl
    | false -> refl

proof request_count_monoid where lawful Monoid RequestCount = {
  Semigroup = { associativity = count_assoc }
  left_identity = count_left
  right_identity = count_right
}

proof named_request_count_monoid where lawful Monoid RequestCount from request_monoid = {
  Semigroup = { associativity = count_assoc }
  left_identity = count_left
  right_identity = count_right
}

proof latest_assoc (x : LatestStatus) (y : LatestStatus) (z : LatestStatus)
where equal (combine (combine x y) z) (combine x (combine y z)) =
  match z with
  | LatestStatus zo ->
    match zo with
    | Some _ -> refl
    | None ->
      match y with
      | LatestStatus yo ->
        match yo with
        | Some _ -> refl
        | None ->
          match x with
          | LatestStatus _ -> refl

proof latest_left (x : LatestStatus)
where equal (combine empty x) x =
  match x with
  | LatestStatus xo ->
    match xo with
    | Some _ -> refl
    | None -> refl

proof latest_right (x : LatestStatus)
where equal (combine x empty) x =
  match x with
  | LatestStatus xo ->
    match xo with
    | Some _ -> refl
    | None -> refl

proof latest_status_monoid where lawful Monoid LatestStatus = {
  Semigroup = { associativity = latest_assoc }
  left_identity = latest_left
  right_identity = latest_right
}
";

#[test]
fn deriving_via_monoid_and_superclass_are_certified_by_law_bundles() {
    let dir = project(
        "deriving_via_bundle",
        &[
            ("flick.toml", LIB),
            ("src/App/Counts.fl", VIA_DOMAIN),
            ("proofs/App/CountLaws.fl", VIA_LAWS),
        ],
    );
    let (code, stderr) = prove(&dir);
    assert_eq!(code, Some(0), "{stderr}");
    assert!(!stderr.contains("FLICK-"), "{stderr}");

    // Changing the strategy's `empty` to a non-identity invalidates the derived
    // `Monoid RequestCount` law certificate (both instance and named bundle).
    let counts = dir.join("src/App/Counts.fl");
    let broken = VIA_DOMAIN.replace("let empty = FlagOr false", "let empty = FlagOr true");
    assert_ne!(broken, VIA_DOMAIN);
    fs::write(&counts, broken).expect("break strategy");
    let (code, stderr) = prove(&dir);
    assert_eq!(code, Some(1), "{stderr}");
    assert!(
        stderr.contains("FLICK-T080") && stderr.contains("`count_left` is false"),
        "{stderr}"
    );
}
