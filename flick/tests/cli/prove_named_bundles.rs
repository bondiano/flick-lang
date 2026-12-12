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
