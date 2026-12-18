//! A quantified constraint a GADT constructor holds survives its `.iface`
//! and serves the modules that build and match the constructor elsewhere.

use std::collections::BTreeMap;

use super::quantified_compat_tests::check_and_lower;
use super::*;
use crate::types::Type;

const PRODUCER: &str = "\
module Compat.Held exposing (EqBox(..), same)

/// Two containers compared with the equality their element type has.
type EqBox (f : Type -> Type) =
  | (forall a. Eq a => Eq (f a)) => EqBox (f Int) (f Int) : EqBox f

same : EqBox f -> Bool
let same b =
  match b with
  | EqBox x y -> x == y
";

const CONSUMER: &str = "\
module Compat.HeldUse exposing (lists, options, unpacked)
import Compat.Held exposing (EqBox(..), same)

lists : Bool
let lists = same (EqBox [1, 2] [1, 2])

options : Bool
let options = same (EqBox (Some 1) None)

unpacked : EqBox f -> Bool
let unpacked b =
  match b with
  | EqBox x y -> [x] == [y]
";

#[test]
fn a_held_quantified_constraint_round_trips_and_serves_other_modules() {
    let (producer, _) = check_and_lower("Compat.Held", PRODUCER, &BTreeMap::new());
    let wire = write(&producer).expect("serialize Compat.Held .iface");
    let decoded = read(wire.as_bytes(), "Compat.Held").expect("decode Compat.Held .iface");
    assert_eq!(decoded, producer);

    let scheme = decoded
        .find(Namespace::Constructor, "EqBox")
        .and_then(|e| e.scheme.as_ref())
        .expect("EqBox scheme");
    let Type::Forall { constraints, .. } = scheme else {
        panic!("{scheme:?}")
    };
    assert!(
        matches!(&constraints[..], [Type::Forall { vars, constraints, .. }]
            if vars.len() == 1 && constraints.len() == 1),
        "{constraints:?}"
    );

    let imports = BTreeMap::from([("Compat.Held".to_owned(), decoded)]);
    let (_, lowered) = check_and_lower("Compat.HeldUse", CONSUMER, &imports);
    assert_eq!(lowered.items.len(), 3);
}
